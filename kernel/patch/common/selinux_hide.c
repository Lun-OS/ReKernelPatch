/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Built-in selinux_hide feature, 
 * 
 *
 * The kernel is driven by the post-fs-data before/after events reported via
 * 
 * keys off: "post-fs-data"/"before" installs the hooks (and honors the
 * /data/adb/ap/selinux_hide control file), "after" is the finalize point.
 *
 * Supported only on kernels >= 4.19; below that even a forced enable is a
 * no-op (see selinux_hide_control / selinux_hide_enable).
 *
 * On every supported kernel (>= 4.19) the context/access/setprocattr hooks
 * answer against a KernelSU-style deep copy of the policy taken at post-fs-data
 * "before" while the live policy is still untouched, so a root app sees the
 * pre-modification policy.  Apps (uid >= 10000) also see a fake
 * /sys/fs/selinux/status (enforcing=1, clean seqno), hiding permissive /
 * disabled SELinux and policy reloads.
 */

#include <selinux_hide.h>
#include <selinux_sepolicy.h>
#include <selinux_decision.h>

#include <ktypes.h>
#include <common.h>
#include <log.h>
#include <ksyms.h>
#include <kallsyms.h>
#include <hook.h>
#include <predata.h>
#include <kputils.h>
#include <pgtable.h>
#include <baselib.h>
#include <linux/fs.h>
#include <linux/err.h>
#include <linux/kernel.h>
#include <linux/slab.h>
#include <linux/vmalloc.h>
#include <linux/sched.h>
#include <linux/cred.h>
#include <linux/string.h>
#include <asm/current.h>
#include <asm/cmpxchg.h>
#include <uapi/asm-generic/errno.h>
#include <security/selinux/include/security.h>
#include <security/selinux/include/avc.h>
#include <kbtf.h>
#include <selinux_hide.h>
/* ---- feature constants ---- */
#ifdef ANDROID
extern int android_is_safe_mode;
#endif

#define KP_SELINUX_HIDE_FILE "/data/adb/ap/selinux_hide"
#define KP_SELINUX_HIDE_STRICT_FILE "/data/adb/ap/selinux_hide_strict"

#define KP_O_RDONLY 0
#define KP_GFP_KERNEL 0xcc0u /* __GFP_RECLAIM | __GFP_IO | __GFP_FS */

/* SELinux class / permission constants, matching
 * security/selinux/include/classmap.h (class numbers are 1-based indices). */
#define KP_SECCLASS_SECURITY 1
#define KP_SECCLASS_PROCESS 2
#define KP_SECINITSID_SECURITY 2 /* initial SIDs: kernel=1, security=2 */
#define KP_SECURITY__COMPUTE_AV (1U << 0)
#define KP_SECURITY__CHECK_CONTEXT (1U << 3)
#define KP_PROCESS__SETCURRENT (1U << 24)
#define SEL_WRITE_OP_CONTEXT 5
#define SEL_WRITE_OP_ACCESS 6
/* struct selinux_kernel_status (20 bytes) */
#define KP_SELINUX_KERNEL_STATUS_VERSION 1
#define KP_SELINUX_STATUS_SIZE 20

/* ---- state ---- */

static bool selinux_hide_enabled;
static bool selinux_hide_approved; /* /data/adb/ap/selinux_hide seen at "before" */

typedef ssize_t (*sel_write_op_fn)(struct file *file, char *buf, size_t size);
typedef ssize_t (*sel_read_status_fn)(struct file *, char __user *, size_t, loff_t *);
typedef ssize_t (*sel_load_write_fn)(struct file *, const char __user *, size_t, loff_t *);
typedef unsigned long (*copy_from_user_fn)(void *to, const void __user *from, unsigned long n);
typedef void (*msleep_fn)(unsigned int msecs);
typedef void (*msleep_fn)(unsigned int msecs);
typedef long (*schedule_timeout_interruptible_fn)(long timeout);

static unsigned long sel_write_context_addr;
static unsigned long sel_write_access_addr;
static unsigned long sel_read_handle_status_addr;

static unsigned long p_status_page_fn;
static unsigned long p_page_address;
static void *p_selinux_state;

static sel_write_op_fn orig_context_write;
static sel_write_op_fn orig_access_write;
static sel_read_status_fn orig_sel_read_handle_status;
static sel_load_write_fn orig_sel_write_load;
static copy_from_user_fn kp_copy_from_user;
static msleep_fn kp_msleep;

/* Frozen struct selinux_kernel_status bytes (security.h:366-375, packed 20). */
static unsigned char g_status_bytes[KP_SELINUX_STATUS_SIZE];
static bool g_status_ready;

/* Boot gates (load absorption, /policy read) stay installed for the lifetime
 * of the kernel and are not part of the feature's unhook list. */
#define KP_MAX_BOOT_FP_HOOKS 4
static uintptr_t g_boot_fp_slot[KP_MAX_BOOT_FP_HOOKS];
static int g_boot_fp_cnt;
static bool g_load_gate_installed;
static bool g_policy_gate_installed;

typedef long (*nofault_read_fn)(void *dst, const void *src, unsigned long n);
static nofault_read_fn kp_nofault_read;

/* Fault-tolerant kernel reads: every address here was validated as a kernel
 * pointer first, but a stale one must not become an Oops. Without the nofault
 * primitive the callers treat the read as failed instead of dereferencing. */
static int se_kread(void *dst, const void *src, unsigned long n)
{
    if (!kp_nofault_read) return -1;
    return (int)kp_nofault_read(dst, src, n);
}

static void se_wr64(void *p, u64 v)
{
    *(volatile u64 *)p = v;
}

#define KP_MAX_POLICY_BLOB (16u << 20)

/* ---- helpers ---- */

static void put_u32_le(unsigned char *dst, u32 value)
{
    dst[0] = (unsigned char)(value & 0xff);
    dst[1] = (unsigned char)((value >> 8) & 0xff);
    dst[2] = (unsigned char)((value >> 16) & 0xff);
    dst[3] = (unsigned char)((value >> 24) & 0xff);
}

/* Read a fixed number of bytes from a selinuxfs node through kernel_read().
 * These nodes only implement .read; kernel_read() still accepts that through
 * 5.15, but __kernel_read() rejects it from 6.1 (fs/read_write.c:422). */
static int kp_read_bytes_node(const char *path, void *buf, unsigned long len)
{
    struct file *filp;
    loff_t pos = 0;
    long n;

    if (!kfunc(filp_open) || !kfunc(kernel_read) || !kfunc(filp_close)) return -1;
    filp = kfunc(filp_open)(path, KP_O_RDONLY, 0);
    if (IS_ERR(filp)) return -2;
    n = kfunc(kernel_read)(filp, buf, len, &pos);
    kfunc(filp_close)(filp, 0);
    return n == (long)len ? 0 : -3;
}

/* Write the frozen 20 bytes into the kernel's own status page. read() and
 * mmap() both resolve to that page, so a freeze applied here keeps the two
 * paths identical without touching struct file or vm_area_struct.
 *
 * selinux_kernel_status_page() allocates state->status_page once and never
 * frees it (status.c), so the resolved VA is cached.  Without the cache every
 * read takes status_lock and calls page_address twice; with it the read path
 * is one memcpy.  The memcpy itself has to stay: a policy reload bumps
 * policyload in that page through paths this module does not intercept. */
static void *g_status_va;

static int kp_status_page_resolve(void)
{
    void *page, *va;

    if (!p_status_page_fn || !p_page_address) return -1;

    if (kver >= VERSION(6, 6, 0)) {
        page = ((void *(*)(void))p_status_page_fn)();
    } else {
        if (!p_selinux_state) return -2;
        page = ((void *(*)(void *))p_status_page_fn)(p_selinux_state);
    }
    if (!page) return -3;

    va = ((void *(*)(const void *))p_page_address)(page);
    if (!va) return -4;

    WRITE_ONCE(g_status_va, va);
    return 0;
}

static int kp_status_page_freeze(void)
{
    void *va = READ_ONCE(g_status_va);
    int rc;

    if (!va) {
        rc = kp_status_page_resolve();
        if (rc) return rc;
        va = READ_ONCE(g_status_va);
        if (!va) return -4;
    }

    lib_memcpy(va, g_status_bytes, KP_SELINUX_STATUS_SIZE);
    return 0;
}

/* Freeze the 20-byte struct selinux_kernel_status by taking the live page
 * verbatim: version/sequence/enforcing/policyload/deny_unknown stay mutually
 * consistent, which a synthesised tuple cannot guarantee. When the page cannot
 * be reached the node stays stock instead of being half frozen. */
static int kp_status_freeze(void)
{
    u32 v[5];
    int rc;

    rc = kp_read_bytes_node("/sys/fs/selinux/status", g_status_bytes, KP_SELINUX_STATUS_SIZE);
    if (rc) {
        /* 6.1+ __kernel_read() rejects .read-only nodes: keep the node live. */
        logkfw("selinux_hide: status freeze off (snapshot rc=%d)\n", rc);
        return rc;
    }

    lib_memcpy(v, g_status_bytes, sizeof(v));
    if (v[0] != KP_SELINUX_KERNEL_STATUS_VERSION || (v[1] & 1u) ||
        v[2] > 1u || v[3] < 1u || v[4] > 1u) {
        logkfw("selinux_hide: status snapshot rejected v=%u seq=%u enf=%u load=%u deny=%u\n",
               v[0], v[1], v[2], v[3], v[4]);
        return -4;
    }

    rc = kp_status_page_freeze();
    if (rc) {
        logkfw("selinux_hide: status page unreachable rc=%d, freeze skipped\n", rc);
        return rc;
    }

    g_status_ready = true;
    logkfi("selinux_hide: status frozen from live page seq=%u load=%u\n", v[1], v[3]);
    return 0;
}

/* ---- app-facing selinuxfs query surface ----
 *
 * selinuxfs exposes the context-resolving transaction nodes context/access/
 * create/relabel/user/member (world-readable and world-writable at the VFS
 * level: S_IRUGO|S_IWUGO) and validatetrans (world-writable).  Which of them an
 * app-side caller can actually use is decided by the permission each handler
 * checks *before* it parses the payload:
 *
 *   context  (check_context)   -- hooked below, answered from the snapshot
 *   access   (compute_av)      -- hooked below, answered from the snapshot
 *   create   (compute_create)  -- no hook needed: AOSP grants none of these to
 *   relabel  (compute_relabel)    an app-side domain.  app_zygote is the only
 *   user     (compute_user)       app-uid domain with SELinux query rights and
 *   member   (compute_member)     selinux_check_access() gives it exactly
 *   validatetrans (validate_trans) compute_av + check_context, while plain app
 *                                 domains are denied both outright
 *                                 (private/app.te: "SELinux is not an API for
 *                                 apps to use").  The kernel checks the
 *                                 permission before parsing, so every app-side
 *                                 call to those five is rejected with EACCES
 *                                 before any policy lookup -- there is nothing
 *                                 to intercept there.
 *
 * setprocattr ("current") and the status page are hooked further down. */

/* current_uid() is an out-of-line call in utils.c.  The two hot gates below
 * read the same two offsets inline: identical loads, no call/return. */
static __always_inline uid_t kp_uid(void)
{
    struct cred *cred = *(struct cred **)((uintptr_t)current + task_struct_offset.cred_offset);

    return *(uid_t *)((uintptr_t)cred + cred_offset.uid_offset);
}

static __attribute__((__noinline__)) ssize_t kp_write_context_priv(struct file *file, char *buf, size_t size);
static __attribute__((__noinline__)) ssize_t kp_write_access_priv(struct file *file, char *buf, size_t size);

/* Privileged (uid < 10000) queries are answered from the copy; app queries
 * keep the stock handler and its factory EACCES semantics.
 *
 * write_op[] is called indirectly from selinux_transaction_write() for every
 * /context write, so the table slot is the entire interception point: no entry
 * patch, no relocated prologue, no trampoline hop.  What is left on the app
 * path is the uid test, so the parse/render half (768 bytes of scratch) lives
 * in a noinline helper and this frame stays empty. */
static ssize_t my_write_context(struct file *file, char *buf, size_t size)
{
    if (likely(kp_uid() >= 10000))
        return orig_context_write(file, buf, size);

    return kp_write_context_priv(file, buf, size);
}

static __attribute__((__noinline__)) ssize_t kp_write_context_priv(struct file *file, char *buf, size_t size)
{
    char kbuf[512];
    char out[256];
    u8 cbuf[KP_SE_CTX_BUF];
    int n, r;

    /* Kept out of the fast path on purpose: it is an out-of-line call, and a
     * call is what would force a frame (and the argument spills that come with
     * it) back into my_write_context(). */
    if (!selinux_sepolicy_backup_ready()) return orig_context_write(file, buf, size);

    if (!size || size >= sizeof(kbuf)) return -EINVAL;

    /* @buf is the selinuxfs transaction page, a kernel address: strncpy_from_user
     * answers -EFAULT for it, so this node keeps the stock answer. Rendering it
     * here would need MLS preservation (the copy's renderer drops the s0:cN
     * segment, which breaks libselinux parsing). */
    n = (int)compat_strncpy_from_user(kbuf, buf, sizeof(kbuf) - 1);
    if (n < 0) return orig_context_write(file, buf, size);
    kbuf[n] = 0;

    {
        char *p = kbuf;

        while (*p && *p != ' ' && *p != '\n' && *p != '\t' && *p != '\r') p++;
        *p = 0;
    }
    if (!kbuf[0]) return -EINVAL;

    /* A context the copy cannot resolve stays unresolved: falling back to live
     * would answer for manager-injected types the factory policy never had. */
    if (selinux_sepolicy_parse_ctx(kbuf, cbuf)) return -EINVAL;
    if (selinux_sepolicy_ctx_to_str(cbuf, out, sizeof(out)))
        return orig_context_write(file, buf, size);

    r = (int)strlen(out);
    lib_memcpy(buf, out, (size_t)r);
    return r;
}

static ssize_t my_write_access(struct file *file, char *buf, size_t size)
{
    if (likely(kp_uid() >= 10000))
        return orig_access_write(file, buf, size);

    return kp_write_access_priv(file, buf, size);
}

static __attribute__((__noinline__)) ssize_t kp_write_access_priv(struct file *file, char *buf, size_t size)
{
    char scon[256], tcon[256], cls_str[256];
    u8 sctx[KP_SE_CTX_BUF], tctx[KP_SE_CTX_BUF];
    u32 av5[5];
    u32 cls = 0;
    u16 tclass = 0;
    const char *p;
    bool is_num;

    if (!selinux_sepolicy_backup_ready()) return orig_access_write(file, buf, size);

    /* The copy can only answer when its AV engine resolved; otherwise hand the
     * check back to the kernel instead of returning a false deny (init and
     * system_server self-check through this node). */
    if (!selinux_sepolicy_av_ready()) return orig_access_write(file, buf, size);

    if (!size || size >= 512) return -EINVAL;
    {
        char kbuf[512];

        lib_memcpy(kbuf, buf, size);
        kbuf[size] = 0;
        if (sscanf(kbuf, "%255s %255s %255s", scon, tcon, cls_str) != 3) return -EINVAL;
    }

    /* tclass accepts the userspace numeric ABI and the module's class-name
     * form; names resolve against the copy, never the live policy. */
    is_num = cls_str[0] != 0;
    for (p = cls_str; *p; p++) {
        if (*p < '0' || *p > '9') {
            is_num = false;
            break;
        }
    }
    if (is_num) {
        for (p = cls_str; *p; p++) cls = cls * 10u + (u32)(*p - '0');
        if (cls == 0 || cls > 0xffffu) return -EINVAL;
        tclass = (u16)cls;
    } else if (selinux_sepolicy_class_of(cls_str, &tclass)) {
        return -EINVAL;
    }

    if (selinux_sepolicy_parse_ctx(scon, sctx) || selinux_sepolicy_parse_ctx(tcon, tctx)) return -EINVAL;

    if (selinux_sepolicy_compute_av(sctx, tctx, tclass, av5)) {
        /* An unresolved copy evaluation falls back to the stock handler;
         * replying with a guessed deny here is what stalls init. */
        return orig_access_write(file, buf, size);
    }

    {
        char out[96];
        int n;

        /* selinux_transaction_write() hands the reply page back as @buf and
         * sets the transaction length from our return value, so the answer is
         * written here directly instead of running the stock handler first. */
        n = snprintf(out, sizeof(out), "%x %x %x %x %u %x", av5[0], 0xffffffffu, av5[1], av5[2],
                     (unsigned int)av5[3], av5[4]);
        if (n <= 0 || n >= (int)sizeof(out)) return -EINVAL;
        lib_memcpy(buf, out, (size_t)n);
        return n;
    }
}

/* ---- /sys/fs/selinux/status ---- */

/* Only the .read node is replaced: uid >= 10000 gets the frozen 20 bytes,
 * everyone else the live page, so libselinux status_open() keeps working. */
static ssize_t my_sel_read_handle_status(struct file *filp, char __user *buffer, size_t count, loff_t *ppos)
{
    loff_t pos;

    if (g_status_ready && kp_uid() >= 10000) {
        kp_status_page_freeze();
        pos = ppos ? *ppos : 0;
        if (pos < 0) return -EINVAL;
        if (!count || pos >= (loff_t)KP_SELINUX_STATUS_SIZE) return 0;
        if (count > KP_SELINUX_STATUS_SIZE - (size_t)pos) count = KP_SELINUX_STATUS_SIZE - (size_t)pos;
        if (compat_copy_to_user(buffer, g_status_bytes + pos, count) != (int)count) return -EFAULT;
        if (ppos) *ppos = pos + (loff_t)count;
        return (ssize_t)count;
    }
    return orig_sel_read_handle_status(filp, buffer, count, ppos);
}

static bool kp_is_kernel_text(unsigned long addr)
{
    static unsigned long text_start, text_end;
    static bool resolved;

    if (!addr) return false;
    if (!resolved) {
        resolved = true;
        if (kallsyms_lookup_name) {
            text_start = kallsyms_lookup_name("_text");
            text_end = kallsyms_lookup_name("_etext");
        }
    }
    if (text_start && text_end) return addr >= text_start && addr < text_end;
    return !is_bad_address((void *)addr);
}

/* ---- hook install / uninstall ---- */

static int kp_install_hook(unsigned long func, void *replace, void **backup, const char *name)
{
    if (!func) return -ENOENT;
    hook_err_t err = hook((void *)func, replace, backup);
    if (err != HOOK_NO_ERR) {
        logkfw("selinux_hide: hook %s @ %llx error: %d\n", name, func, err);
        return err;
    }
    logkfi("selinux_hide: hooked %s @ %llx\n", name, func);
    return 0;
}

static int kp_install_fp_slot(uintptr_t slot, void *replace, void **backup, const char *name)
{
    if (!slot) return -ENOENT;
    fp_hook(slot, replace, backup);
    logkfi("selinux_hide: fp-hooked (data) %s @ slot %llx -> %llx\n", name, (unsigned long)slot,
           (unsigned long)replace);
    return 0;
}

static bool kp_slot_is_handler(uintptr_t slot)
{
    if (!slot || is_bad_address((void *)slot)) return false;
    return kp_is_kernel_text(*(unsigned long *)slot);
}

/* The table index comes from enum sel_inos, which has been stable for a very
 * long time but is still an assumption.  When the handler symbol is known, the
 * slot is checked against it: a mismatch means the index does not name what we
 * think it does, and installing there would silently unhook the real node. */
static uintptr_t kp_found_write_op_slot(unsigned long write_op, unsigned long index, unsigned long expected,
                                       const char *name)
{
    sel_write_op_fn *w = (sel_write_op_fn *)write_op;
    if (!write_op || is_bad_address((void *)write_op) || !index) return 0;
    if (is_bad_address(&w[index]) || !kp_slot_is_handler((uintptr_t)&w[index])) return 0;
    if (expected && (unsigned long)w[index] != expected) {
        logkfw("selinux_hide: %s: write_op[%lu] holds %lx, not %lx; index assumption rejected\n", name, index,
               (unsigned long)w[index], expected);
        return 0;
    }
    /* This is the preferred interception point now, so the line is informational
     * rather than a warning: the slot was validated as a kernel-text handler
     * above, and kp_install_boot_fp_slot() reads it back after writing. */
    logkfi("selinux_hide: %s: write_op[%lu] handler slot %llx\n", name, index, (unsigned long)&w[index]);
    return (uintptr_t)&w[index];
}

static uintptr_t kp_find_fops_slot(unsigned long ops, unsigned long index, const char *name)
{
    unsigned long *p = (unsigned long *)ops;
    if (!ops || is_bad_address((void *)ops) || !index) return 0;
    if (is_bad_address(&p[index]) || !kp_slot_is_handler((uintptr_t)&p[index])) return 0;
    logkfw("selinux_hide: %s: fops[%lu] is an unverified handler slot\n", name, index);
    return (uintptr_t)&p[index];
}

#define KP_FOPS_SCAN 24

static long kp_fops_find_handler(unsigned long ops, unsigned long handler)
{
    int i;

    if (!ops || is_bad_address((void *)ops) || !handler) return -1;
    for (i = 0; i < KP_FOPS_SCAN; i++) {
        if (((unsigned long *)ops)[i] == handler) return i;
    }
    return -1;
}

static unsigned long kp_fops_read_index(long llseek)
{
    return llseek >= 0 ? (unsigned long)llseek + 1 : 0;
}

static int kp_install_boot_fp_slot(uintptr_t slot, void *replace, void **backup, const char *name)
{
    if (!slot) return -ENOENT;
    fp_hook(slot, replace, backup);
    if (*(volatile uintptr_t *)slot != (uintptr_t)replace) {
        logkfw("selinux_hide: boot fp-hook %s write not applied (slot %llx)\n", name, (unsigned long)slot);
        return -EIO;
    }
    if (g_boot_fp_cnt < KP_MAX_BOOT_FP_HOOKS) g_boot_fp_slot[g_boot_fp_cnt++] = slot;
    logkfi("selinux_hide: boot fp-hook %s @ %llx -> %llx\n", name, (unsigned long)slot,
           (unsigned long)replace);
    return 0;
}

/* ---- /load absorption: live is never written, and the copy is updated before
 * the write returns so the next read-modify-write sees this batch ---- */

/* Serialises the absorbs: two writers must not rebuild the copy at once. */
static u32 g_load_busy;

static int kp_cas32(u32 *p, u32 oldv, u32 newv)
{
    return cmpxchg(p, oldv, newv) == oldv;
}

static ssize_t my_sel_write_load(struct file *file, const char __user *buf, size_t count, loff_t *ppos)
{
    void *blob;
    int rc;

    if (!orig_sel_write_load) return -ENOSYS;
    if (current_uid() >= 10000) return orig_sel_write_load(file, buf, count, ppos);
    if (ppos && *ppos) return -EINVAL;
    if (!count) return -EINVAL;
    if (count > KP_MAX_POLICY_BLOB) return -E2BIG;

    /* No copy means no place to absorb into: the kernel owns this load. The
     * boot load comes through here, and it is the first moment the live policy
     * can be parsed, so resolve the decision-plane sids from it. While the
     * snapshot runs the load is queued instead: handing it to the kernel would
     * reload live and free the tables the snapshot is reading. */
    if (!selinux_sepolicy_backup_ready() || !kp_copy_from_user) {
        ssize_t ret;

        if (selinux_sepolicy_backup_ready() == false && selinux_sepolicy_snapshot_busy() && kp_copy_from_user) {
            void *tmp = kp_vmalloc(count);

            if (tmp) {
                if (!kp_copy_from_user(tmp, buf, count) && !selinux_sepolicy_defer_blob(tmp, count)) {
                    kp_vfree(tmp);
                    logkfw("selinux_hide: /load deferred during snapshot\n");
                    return (ssize_t)count;
                }
                kp_vfree(tmp);
            }
        }

        ret = orig_sel_write_load(file, buf, count, ppos);
        if (ret > 0) {
            selinux_decision_on_policy_loaded();
            /* Nodes computed under the previous policy must not answer for
             * this one. */
            selinux_decision_flush_avc();
        }
        return ret;
    }

    blob = kp_vmalloc(count);
    if (!blob) return -ENOMEM;
    if (kp_copy_from_user(blob, buf, count)) {
        kp_vfree(blob);
        return -EFAULT;
    }

    /* Synchronous absorb: the write must not return before the copy holds the
     * blob, otherwise the next read-modify-write starts from a stale mirror and
     * drops this batch. */
    while (!kp_cas32(&g_load_busy, 0, 1)) kp_msleep(2);
    rc = selinux_sepolicy_absorb_blob(blob, count);
    g_load_busy = 0;
    kp_vfree(blob);
    if (!rc) selinux_decision_flush_avc();
    return rc ? rc : (ssize_t)count;
}

static int selinux_hide_install_load_gate(void)
{
    unsigned long handler, ops;
    long idx;
    uintptr_t slot;
    void *backup = NULL;

    if (g_load_gate_installed) return 0;
    handler = lookup_name_with_suffix("sel_write_load");
    ops = lookup_name_with_suffix("sel_load_ops");
    if (!handler) {
        logkfw("sel_write_load unresolved\n");
        return -ENOENT;
    }
    if (!ops) {
        hook_err_t err = hook((void *)handler, (void *)my_sel_write_load, (void **)&backup);
        if (err != HOOK_NO_ERR) return -ENOENT;
        orig_sel_write_load = (sel_load_write_fn)backup;
        g_load_gate_installed = true;
        logkfi("selinux_hide: /load gate installed (inline hook)\n");
        return 0;
    }
    idx = kp_fops_find_handler(ops, handler);
    if (idx < 0) {
        hook_err_t err = hook((void *)handler, (void *)my_sel_write_load, (void **)&backup);
        if (err != HOOK_NO_ERR) {
            logkfw("sel_load_ops write slot missing and inline hook failed: %d\n", err);
            return -ENOENT;
        }
        orig_sel_write_load = (sel_load_write_fn)backup;
        g_load_gate_installed = true;
        logkfi("selinux_hide: /load gate installed (inline hook)\n");
        return 0;
    }
    slot = kp_find_fops_slot(ops, (unsigned long)idx, "sel_write_load");
    if (!slot) return -ENOENT;
    if (kp_install_boot_fp_slot(slot, (void *)my_sel_write_load, &backup, "sel_write_load")) return -EIO;
    orig_sel_write_load = (sel_load_write_fn)backup;
    if (!orig_sel_write_load) {
        logkfw("sel_write_load backup missing\n");
        return -ENOENT;
    }
    g_load_gate_installed = true;
    logkfi("selinux_hide: /load gate installed (slot %ld)\n", idx);
    return 0;
}

/* ---- /policy read gate ----
 *
 * A privileged read must see the copy's serialization (a manager reads the
 * current policy back, appends rules and writes it to /load again). The
 * kernel hands the reader its own snapshot block allocated at open time, so
 * the block is swapped here: the reader then copies a stable kernel buffer and
 * never races a mirror rebuild.
 */

static unsigned long g_rp_bak_open;
static int g_rp_pd_off = -1;
static int g_rp_finode_off = -1;
static int g_rp_isize_off = -1;
static int g_rp_off_ready;
static u32 g_rp_busy;

/* Find an 8-aligned slot in [obj, obj+span) pointing at a block whose first
 * word equals @magic (the serialized length: unique system-wide). */
static long kp_scan_ptr_slot(unsigned long obj, u32 span, u64 magic)
{
    u32 off;

    for (off = 0; off + 8u <= span; off += 8u) {
        u64 p = 0;

        if (se_kread(&p, (void *)(obj + off), 8)) break;
        if (!(p && (p >> 48) == 0xffffull && p != 0xffffffffffffffffull)) continue;
        {
            u64 head = 0;

            if (se_kread(&head, (void *)(unsigned long)p, 8)) continue;
            if (head == magic) return (long)off;
        }
    }
    return -1;
}

/* i_size is the only 8-byte slot inside the inode holding the snapshot
 * length; require exactly one hit. */
static long kp_scan_val_slot(unsigned long obj, u32 span, u64 magic)
{
    u32 off;
    long hit = -1;
    int n = 0;

    for (off = 0; off + 8u <= span; off += 8u) {
        u64 v = 0;

        if (se_kread(&v, (void *)(obj + off), 8)) break;
        if (v == magic) {
            if (n == 0) hit = (long)off;
            n++;
        }
    }
    return n == 1 ? hit : -1;
}

static long my_sel_open_policy(void *inode, void *filp)
{
    long rc;
    u64 plm = 0;
    const void *mirror;
    u32 mlen = 0;
    void *nd;
    u64 odata = 0, olen = 0;
    u32 bin_len;

    rc = ((long (*)(void *, void *))g_rp_bak_open)(inode, filp);
    if (rc) return rc; /* non-privileged: the stock avc check already refused */

    if (current_uid() >= 10000 || !selinux_sepolicy_backup_ready()) return rc;
    bin_len = selinux_sepolicy_bin_len();
    if (bin_len < 65536u || bin_len > KP_MAX_POLICY_BLOB) return rc;

    mirror = selinux_sepolicy_mirror(&mlen);
    if (!mirror || mlen < 65536u || mlen > KP_MAX_POLICY_BLOB) return rc;

    if (!g_rp_off_ready) {
        long o;

        o = kp_scan_ptr_slot((unsigned long)filp, 512u, (u64)bin_len);
        if (o < 0) {
            logkfw("selinux_hide: policy snapshot block not found, keeping stock\n");
            return rc;
        }
        g_rp_pd_off = (int)o;

        {
            u32 off;
            int fin = -1, iso = -1;

            for (off = 0; off + 8u <= 512u; off += 8u) {
                u64 p = 0;
                long io;

                if (off == (u32)g_rp_pd_off) continue;
                if (se_kread(&p, (void *)((unsigned long)filp + off), 8)) break;
                if (!(p && (p >> 48) == 0xffffull)) continue;
                io = kp_scan_val_slot((unsigned long)p, 2048u, (u64)bin_len);
                if (io >= 0) {
                    fin = (int)off;
                    iso = (int)io;
                    break;
                }
            }
            if (fin >= 0 && iso >= 0) {
                g_rp_finode_off = fin;
                g_rp_isize_off = iso;
            }
        }
        g_rp_off_ready = 1;
    }

    if (se_kread(&plm, (void *)((unsigned long)filp + (u64)g_rp_pd_off), 8)) return rc;
    if (se_kread(&odata, (void *)(unsigned long)(plm + 8u), 8) ||
        se_kread(&olen, (void *)(unsigned long)plm, 8) || olen != (u64)bin_len) {
        logkfw("selinux_hide: policy snapshot mismatch olen=%llu expect=%u\n", olen, bin_len);
        return rc;
    }

    /* Copying ~1.8MB: hold the rebuild slot so a mirror swap cannot free the
     * source under the memcpy. Busy means a load is absorbing; keep stock. */
    if (cmpxchg(&g_rp_busy, 0u, 1u) != 0) return rc;

    nd = kp_vmalloc_user(mlen);
    if (!nd) {
        g_rp_busy = 0;
        return rc;
    }
    lib_memcpy(nd, mirror, mlen);
    g_rp_busy = 0;

    kp_vfree((void *)(unsigned long)odata);
    se_wr64((void *)(unsigned long)(plm + 8u), (u64)(unsigned long)nd);
    se_wr64((void *)(unsigned long)plm, (u64)mlen);

    if (g_rp_isize_off >= 0 && g_rp_finode_off >= 0) {
        u64 ino = 0;

        if (!se_kread(&ino, (void *)((unsigned long)filp + (u64)g_rp_finode_off), 8) &&
            ino && (ino >> 48) == 0xffffull)
            se_wr64((void *)(unsigned long)(ino + (u64)g_rp_isize_off), (u64)mlen);
    }

    logkfi("selinux_hide: /policy served from mirror len=%u\n", mlen);
    return rc;
}

static int selinux_hide_install_policy_gate(void)
{
    unsigned long handler, ops, off;
    void *bak = 0;
    u64 chk = 0;

    if (g_policy_gate_installed) return 0;

    handler = lookup_name_with_suffix("sel_open_policy");
    ops = lookup_name_with_suffix("sel_policy_ops");
    if (!handler) {
        logkfw("sel_open_policy unresolved\n");
        return -ENOENT;
    }

    if (ops) {
        for (off = 0; off + 8u <= 128u; off += 8u) {
            u64 v = 0;

            if (se_kread(&v, (void *)(ops + off), 8)) break;
            if (v == (u64)handler) break;
        }
        if (off + 8u <= 128u) {
            uintptr_t slot = (uintptr_t)(ops + off);

            fp_hook(slot, (void *)my_sel_open_policy, &bak);
            if (!se_kread(&chk, (void *)slot, 8) && chk == (u64)(unsigned long)my_sel_open_policy) {
                g_rp_bak_open = (unsigned long)bak;
                g_policy_gate_installed = true;
                logkfi("selinux_hide: /policy open gate installed (slot %lu)\n", off);
                return 0;
            }
            logkfw("selinux_hide: /policy open slot write not applied\n");
        }
    }

    if (hook((void *)handler, (void *)my_sel_open_policy, &bak) != HOOK_NO_ERR || !bak) {
        logkfw("selinux_hide: /policy open gate unavailable\n");
        return -ENOENT;
    }
    g_rp_bak_open = (unsigned long)bak;
    g_policy_gate_installed = true;
    logkfi("selinux_hide: /policy open gate installed (inline hook)\n");
    return 0;
}

static int selinux_hide_install_query_gates(void);
static int selinux_hide_install_bprm_switch(void);

int selinux_hide_boot_init(void)
{
    int rc = 0;

    if (!selinux_hide_is_supported()) return -EOPNOTSUPP;
    selinux_hide_init();
    rc |= selinux_hide_install_load_gate();
    /* Privileged exec switch must exist before post-fs-data starts the
     * ecosystem daemons; a failure is logged and leaves stock behavior. */
    selinux_hide_install_bprm_switch();
    rc |= selinux_hide_install_policy_gate();
    rc |= selinux_hide_install_query_gates();
    return rc;
}

/* Context/access gates are core: they answer privileged queries from the copy
 * for the lifetime of the kernel, like the /load and /policy gates.
 *
 * The write_op[] slot is preferred over an inline hook.  selinux_transaction_write()
 * already calls through that table, so swapping the entry costs the same
 * indirect branch the kernel took before: no entry rewrite, no relocated
 * prologue, no trampoline, and nothing for a reader of .text to notice.  The
 * inline hook stays as the fallback for kernels whose table is not resolvable. */
static int selinux_hide_install_query_gates(void)
{
    unsigned long write_op = lookup_name_with_suffix("write_op");
    uintptr_t slot;
    int have_context = 0;
    int have_access = 0;

    slot = kp_found_write_op_slot(write_op, SEL_WRITE_OP_CONTEXT, sel_write_context_addr,
                                  "sel_write_context");
    if (slot && !kp_install_boot_fp_slot(slot, (void *)my_write_context, (void **)&orig_context_write,
                                         "sel_write_context") &&
        orig_context_write) {
        have_context = 1;
    } else if (sel_write_context_addr) {
        if (hook((void *)sel_write_context_addr, (void *)my_write_context, (void **)&orig_context_write) ==
                HOOK_NO_ERR &&
            orig_context_write) {
            have_context = 1;
            logkfw("selinux_hide: sel_write_context fell back to inline hook @ %llx\n",
                   sel_write_context_addr);
        }
    }

    slot = kp_found_write_op_slot(write_op, SEL_WRITE_OP_ACCESS, sel_write_access_addr,
                                  "sel_write_access");
    if (slot && !kp_install_boot_fp_slot(slot, (void *)my_write_access, (void **)&orig_access_write,
                                         "sel_write_access") &&
        orig_access_write) {
        have_access = 1;
    } else if (sel_write_access_addr) {
        if (hook((void *)sel_write_access_addr, (void *)my_write_access, (void **)&orig_access_write) ==
                HOOK_NO_ERR &&
            orig_access_write) {
            have_access = 1;
            logkfw("selinux_hide: sel_write_access fell back to inline hook @ %llx\n",
                   sel_write_access_addr);
        }
    }

    if (!have_context || !have_access)
        logkfw("selinux_hide: query gates incomplete (context=%d access=%d)\n", have_context, have_access);
    return have_context && have_access ? 0 : -ENOENT;
}

static int selinux_hide_install_hooks(void)
{
    unsigned long status_ops;
    long llseek_idx;
    unsigned long read_idx;
    uintptr_t slot;
    int rc = -ENOENT;

    /* The freeze only hides a policy reload from uid >= 10000; when the live
     * values cannot be read it stays off instead of serving guessed bytes. */
    if (kp_status_freeze()) return 0;

    status_ops = lookup_name_with_suffix("sel_handle_status_ops");
    llseek_idx = kp_fops_find_handler(status_ops, lookup_name_with_suffix("generic_file_llseek"));
    read_idx = kp_fops_read_index(llseek_idx);

    if (sel_read_handle_status_addr) {
        rc = kp_install_hook(sel_read_handle_status_addr, (void *)my_sel_read_handle_status,
                             (void **)&orig_sel_read_handle_status, "sel_read_handle_status");
    } else {
        if (!read_idx)
            logkfw("selinux_hide: status read slot: no generic_file_llseek anchor\n");
        slot = read_idx ? kp_find_fops_slot(status_ops, read_idx, "sel_read_handle_status") : 0;
        if (slot)
            rc = kp_install_fp_slot(slot, (void *)my_sel_read_handle_status,
                                    (void **)&orig_sel_read_handle_status, "sel_read_handle_status");
    }
    if (rc) {
        logkfw("selinux_hide: status read hook not installed rc=%d\n", rc);
        return rc;
    }
    logkfi("selinux_hide: status read hooked\n");
    return 0;
}

/* ---- exec-time component domain switch: a uid 0 exec of a /data/adb image
 * is retargeted to the cached su sid.  One flag read plus one uid read per
 * exec; the path compare and sid write only run for the matching execs. ---- */

#define KP_BPRM_INSNS  32u
#define KP_BPRM_WINDOW 80u

typedef int (*kp_bprm_creds_fn)(void *bprm);

static kp_bprm_creds_fn orig_bprm_creds;
static u32 g_bprm_cred_off;
static u32 g_bprm_name_off;
static u32 g_bprm_insn[KP_BPRM_INSNS];
static u8 g_bprm_derive_tries;
static u8 g_bprm_warn_n;
static bool g_bprm_derive_dead;
static bool g_bprm_switch_on;

static int kp_se_ptr_ok(u64 v)
{
    return v && (v >> 48) == 0xffffull && v != 0xffffffffffffffffull;
}

/* "/data/adb/" prefix of the kernel string held by the bprm slot at @off.
 * Bounded slot range: a struct linux_binprm is ~0x1a0 bytes, 0x400 is a safe
 * ceiling and the scan below validates every candidate before caching it.
 * apd is excluded: it drives the ecosystem's own policy path and switching it
 * would cut that path. */
static int kp_bprm_adb_path(void *bprm, u32 off)
{
    u64 s = 0;
    char buf[16];

    if (off + 8u > 0x400u) return 0;
    if (se_kread(&s, (void *)((u8 *)bprm + off), 8) || !kp_se_ptr_ok(s)) return 0;
    if (se_kread(buf, (void *)s, sizeof(buf))) return 0;
    if (buf[0] != '/' || buf[1] != 'd' || buf[2] != 'a' || buf[3] != 't' || buf[4] != 'a' ||
        buf[5] != '/' || buf[6] != 'a' || buf[7] != 'd' || buf[8] != 'b' || buf[9] != '/')
        return 0;
    if (buf[10] == 'a' && buf[11] == 'p' && buf[12] == 'd' && buf[13] == '\0') return 0;
    return 1;
}

/* A credential is a heap object whose first word is a plausible usage count;
 * same validation the module uses for bprm->cred candidates. */
static int kp_bprm_is_cred(void *bprm, u32 off)
{
    u64 p = 0;
    u32 usage = 0;

    if (off >= 0x3f8u) return 0;
    if (se_kread(&p, (void *)((u8 *)bprm + off), 8) || !kp_se_ptr_ok(p)) return 0;
    if (se_kread(&usage, (void *)p, 4)) return 0;
    return usage > 0 && usage <= 0x10000u;
}

/* linux_binprm keeps file and cred adjacent (binfmts.h, 4.19..6.18), so the
 * prologue of the hook target reads the pair either with one LDP from x0 or
 * with two LDRs eight bytes apart.  Resolved once from the instruction
 * snapshot taken before the hook rewrote the entry; a failure falls back to
 * the struct-order rule in kp_bprm_switch_to_component. */
static u32 kp_bprm_cred_offset(void *bprm)
{
    u32 cand[8];
    u32 i, j, n = 0, hits = 0, only = 0;

    for (i = 0; i < KP_BPRM_INSNS; i++) {
        u32 v = g_bprm_insn[i];
        u32 imm;

        if ((v & 0xFFC00000u) != 0xA9400000u) continue; /* LDP 64-bit */
        if (((v >> 5) & 0x1fu) != 0u) continue;         /* Rn == x0 (bprm) */
        imm = ((v >> 15) & 0x7fu) * 8u;
        if (!imm || imm >= 0x3f8u) continue;
        if (kp_bprm_is_cred(bprm, imm + 8u)) return imm + 8u;
    }

    for (i = 0; i < KP_BPRM_INSNS && n < 8u; i++) {
        u32 v = g_bprm_insn[i];
        u32 imm;

        if ((v & 0xFFC00000u) != 0xF9400000u) continue; /* LDR 64-bit */
        if (((v >> 5) & 0x1fu) != 0u) continue;
        imm = ((v >> 10) & 0xfffu) * 8u;
        if (!imm || imm >= 0x400u) continue;
        if (!kp_bprm_is_cred(bprm, imm)) continue;
        cand[n++] = imm;
    }

    for (i = 0; i + 1u < n; i++) {
        for (j = i + 1u; j < n; j++) {
            if (cand[j] == cand[i] + 8u) return cand[j];
            if (cand[i] == cand[j] + 8u) return cand[i];
        }
    }

    for (i = 0; i < n; i++) {
        hits++;
        only = cand[i];
    }
    return hits == 1u ? only : 0;
}

/* Filename slot: bounded window past cred when the cred offset is known, full
 * struct scan while it is not.  Called on uid 0 execs until one hit is cached. */
static u32 kp_bprm_name_offset(void *bprm)
{
    u32 start = g_bprm_cred_off ? g_bprm_cred_off + 8u : 0x20u;
    u32 end = g_bprm_cred_off ? g_bprm_cred_off + KP_BPRM_WINDOW : 0x400u;
    u32 off;

    if (end > 0x400u) end = 0x400u;
    for (off = start; off + 8u <= end; off += 8u) {
        if (kp_bprm_adb_path(bprm, off)) return off;
    }
    return 0;
}

static void kp_bprm_switch_to_component(void *bprm)
{
    u64 cred = 0;
    u32 sid = selinux_decision_su_sid();
    int rc;

    if (sid == SECSID_NULL || !kfunc(set_security_override)) return;

    if (!g_bprm_cred_off && !g_bprm_derive_dead) {
        g_bprm_cred_off = kp_bprm_cred_offset(bprm);
        if (g_bprm_cred_off) {
            logkfi("selinux_hide: bprm cred_off=%u\n", g_bprm_cred_off);
        } else if (++g_bprm_derive_tries >= 3u) {
            g_bprm_derive_dead = true;
            logkfw("selinux_hide: bprm prologue derive failed, using struct order\n");
        }
    }

    if (!g_bprm_name_off) {
        g_bprm_name_off = kp_bprm_name_offset(bprm);
        if (!g_bprm_name_off) return;
        if (!g_bprm_cred_off) {
            /* binfmts.h keeps cred 24 bytes ahead of filename; validated as a
             * live cred before it is cached. */
            if (!kp_bprm_is_cred(bprm, g_bprm_name_off - 24u)) {
                g_bprm_name_off = 0;
                return;
            }
            g_bprm_cred_off = g_bprm_name_off - 24u;
        }
        logkfi("selinux_hide: bprm name_off=%u cred_off=%u\n", g_bprm_name_off, g_bprm_cred_off);
    }

    if (!kp_bprm_adb_path(bprm, g_bprm_name_off)) return;
    if (se_kread(&cred, (void *)((u8 *)bprm + g_bprm_cred_off), 8) || !kp_se_ptr_ok(cred)) return;

    rc = kfunc(set_security_override)((struct cred *)cred, sid);
    if (rc && g_bprm_warn_n < 4u) {
        g_bprm_warn_n++;
        logkfw("selinux_hide: component exec switch rc=%d\n", rc);
    }
    if (!rc && g_bprm_warn_n < 8u) {
        g_bprm_warn_n++;
        logkfi("selinux_hide: exec -> su sid=%u\n", sid);
    }
}

static int my_bprm_creds(void *bprm)
{
    int rc;

    if (!orig_bprm_creds) return -ENOSYS;
    rc = orig_bprm_creds(bprm);
    if (rc || !READ_ONCE(g_bprm_switch_on)) return rc;

    /* Hot path: every exec pays this uid read and nothing else. */
    if (likely(current_uid() != 0)) return rc;

    kp_bprm_switch_to_component(bprm);
    return rc;
}

static int selinux_hide_install_bprm_switch(void)
{
    unsigned long handler;
    void *backup = NULL;

    if (g_bprm_switch_on) return 0;

    /* 4.19 keeps the bprm_set_creds entry, 5.9+ renamed it crefs_for_exec. */
    handler = lookup_name_with_suffix("selinux_bprm_creds_for_exec");
    if (!handler) handler = lookup_name_with_suffix("selinux_bprm_set_creds");
    if (!handler) {
        logkfw("selinux_hide: bprm hook target unresolved\n");
        return -ENOENT;
    }
    if (!kfunc(set_security_override)) {
        logkfw("selinux_hide: bprm switch off, set_security_override missing\n");
        return -ENOENT;
    }

    /* Snapshot before the hook rewrites the entry: the cred offset derivation
     * reads this prologue. */
    if (se_kread(g_bprm_insn, (void *)handler, sizeof(g_bprm_insn)))
        logkfw("selinux_hide: bprm prologue unreadable, fallback to struct order\n");

    if (hook((void *)handler, (void *)my_bprm_creds, &backup) != HOOK_NO_ERR || !backup) {
        logkfw("selinux_hide: bprm hook failed\n");
        return -ENOENT;
    }
    orig_bprm_creds = (kp_bprm_creds_fn)backup;
    WRITE_ONCE(g_bprm_switch_on, true);
    logkfi("selinux_hide: exec domain switch installed @ %llx\n", handler);
    return 0;
}

/* ---- feature API ---- */

int selinux_hide_enable(void)
{
    int rc;
    #ifdef ANDROID
        if (unlikely(android_is_safe_mode)) return -EPERM;
    #endif
    if (!selinux_hide_is_supported()) {
        logkfw("selinux_hide: kernel < 4.19, feature not supported\n");
        return -EOPNOTSUPP;
    }
    if (selinux_hide_enabled) return 0;

    if (!selinux_sepolicy_backup_ready()) {
        log_boot("selinux_hide: no backup sepolicy available, please save feature and reboot to retry\n");
        return -EAGAIN;
    }

    rc = selinux_hide_install_hooks();
    if (rc) return rc;

    selinux_hide_enabled = true;
    logkfi("selinux_hide: enabled\n");
    return 0;
}

int selinux_hide_disable(void)
{
    /* The gates and the status freeze live for the lifetime of the kernel:
     * there is no teardown path to return to stock hooks. */
    logkfw("selinux_hide: runtime disable is not supported\n");
    return 0;
}

int selinux_hide_is_enabled(void)
{
    return selinux_hide_enabled;
}

long selinux_hide_control(int state)
{
    if (!selinux_hide_is_supported()) return -EOPNOTSUPP;

    /* States 2..4 used to toggle the query log, which is gone. They answer
     * "unsupported" instead of falling through to enable/disable. */
    if (state >= 2) return -EOPNOTSUPP;
    if (state == -2) return 0; /* query log level: always off */

    if (state < 0) return selinux_hide_enabled ? 1 : 0; /* query: on / off */
    if (state) return selinux_hide_enable();
    return selinux_hide_disable();
}

int selinux_hide_post_fs_data(const char *args)
{
    /* "before" resolves ss/ symbols and snapshots the clean boot policy (the
     * live policy is still untouched here); a bare "post-fs-data" event (no
     * args) from older managers is treated the same.  Hooks are installed at
     * "after", once apd/Magisk have finished their policy reloads. */
    if (lib_strcmp(args, "before") == 0 || args[0] == '\0') {
        log_boot("selinux_hide: post-fs-data before\n");

        struct file *filp = filp_open(KP_SELINUX_HIDE_FILE, KP_O_RDONLY, 0);
        if (!IS_ERR(filp)) {
            filp_close(filp, 0);
            log_boot("selinux_hide: %s exists\n", KP_SELINUX_HIDE_FILE);

            /* Resolve ss/ symbols FIRST: the snapshot below needs the resolved
             * kp_policydb_read/kp_policydb_load_isids. */
            selinux_hide_init();

            /* The live policy is still the untouched boot policy here: deep-copy
             * it so the context/access/setprocattr hooks answer against the clean
             * policy even after apd/Magisk reloads it. */
            int src = selinux_sepolicy_snapshot();
            log_boot("selinux_sepolicy: snapshot rc=%d\n", src);

            if (selinux_sepolicy_snapshot_dirty()) {
                struct file *sf = filp_open(KP_SELINUX_HIDE_STRICT_FILE, KP_O_RDONLY, 0);
                bool strict = !IS_ERR(sf);
                if (strict) {
                    filp_close(sf, 0);
                    logkfw("selinux_hide: %s is present and the snapshot already carries a manager "
                           "domain, refusing to enable\n",
                           KP_SELINUX_HIDE_STRICT_FILE);
                    return 0;
                }
            }

            selinux_hide_approved = true;
            log_boot("selinux_hide: load gate armed (copy ready=%d)\n",
                     selinux_sepolicy_backup_ready());
        }
    } else if (lib_strcmp(args, "after") == 0) {
        log_boot("selinux_hide: post-fs-data after\n");
        if (selinux_hide_approved) {
            int rc = selinux_hide_enable();
            log_boot("selinux_hide: enable rc: %d\n", rc);
        }
    }
    return 0;
}
unsigned long lookup_name_with_suffix(const char *base)
{
    
    /* LLVM LTO mangles static functions to <name>.<n> / <name>.llvm.<hash> /
     * <name>$... .  One kallsyms_on_each_symbol walk covers every form, so there
     * is no need to probe <base>.<0..255> first (kallsyms_on_each_symbol is
     * KernelPatch core infra, always resolved before the builtin features run). */
    unsigned long addr = kallsyms_lookup_name_by_suffix(base);
    if (addr) return addr;
    return 0;
}

int selinux_hide_init(void)
{
    log_boot("selinux_hide: kernel %x, supported: %d\n", kver, selinux_hide_is_supported());

    if (!selinux_hide_is_supported()) return -EOPNOTSUPP;

    selinux_sepolicy_init();

    sel_write_context_addr = lookup_name_with_suffix("sel_write_context");
    sel_write_access_addr = lookup_name_with_suffix("sel_write_access");
    sel_read_handle_status_addr = lookup_name_with_suffix("sel_read_handle_status");
    p_status_page_fn = lookup_name_with_suffix("selinux_kernel_status_page");
    p_page_address = lookup_name_with_suffix("page_address");
    p_selinux_state = (void *)lookup_name_with_suffix("selinux_state");
    if (!p_status_page_fn || !p_page_address)
        logkfw("selinux_hide: status page helpers unresolved (fn=%lx pa=%lx)\n",
               p_status_page_fn, p_page_address);

    kp_nofault_read = (nofault_read_fn)lookup_name_with_suffix("copy_from_kernel_nofault");
    if (!kp_nofault_read) kp_nofault_read = (nofault_read_fn)lookup_name_with_suffix("probe_kernel_read");
    kp_copy_from_user = (copy_from_user_fn)lookup_name_with_suffix("copy_from_user");
    if (!kp_copy_from_user) kp_copy_from_user = (copy_from_user_fn)lookup_name_with_suffix("_copy_from_user");
    if (!kp_copy_from_user)
        kp_copy_from_user = (copy_from_user_fn)lookup_name_with_suffix("__arch_copy_from_user");
    if (!kp_copy_from_user) logkfw("selinux_hide: copy_from_user unresolved\n");

    kp_msleep = (msleep_fn)lookup_name_with_suffix("msleep_interruptible");
    if (!kp_msleep) kp_msleep = (msleep_fn)lookup_name_with_suffix("msleep");
    if (!kp_msleep) logkfw("selinux_hide: no sleep helper resolved\n");

    return 0;
}
