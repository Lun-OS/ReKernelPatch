/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Copyright (C) 2026 bmax121. All Rights Reserved.
 */

#include <selinux_decision.h>
#include <accctl.h>
#include <selinux_hide.h>
#include <selinux_sepolicy.h>

#include <common.h>
#include <log.h>
#include <ksyms.h>
#include <symbol.h>
#include <hook.h>
#include <predata.h>
#include <ktypes.h>
#include <kp_spinlock.h>
#include <linux/cred.h>
#include <linux/spinlock.h>
#include <linux/sched.h>
#include <linux/compiler.h>
#include <linux/string.h>
#include <asm/current.h>
#include <security/selinux/include/security.h>
#include <security/selinux/include/avc_ss.h>
#include <uapi/asm-generic/errno.h>

#define KP_SU_CONTEXT "u:r:su:s0"

/* secclass_map is a static kernel array of security_class_mapping entries:
 * 8-byte name plus 33 permission pointers (4.19/6.1 avc_ss.h, same layout). */
#define KP_SCM_MAX 96u
#define KP_SCM_SIZE ((u32)sizeof(struct security_class_mapping))
#define KP_PERM_MAX 32u

typedef int (*avc_denied_fn)(void *a0, void *a1, void *a2, void *a3, void *a4, void *a5, void *a6, void *a7,
                            void *a8);
typedef int (*secctx_to_secid_fn)(const char *secdata, u32 seclen, u32 *secid);

/* ---- state ---- */

static avc_denied_fn avc_denied_backup;
static secctx_to_secid_fn secctx_to_secid_backup;

static u32 g_su_sid = SECSID_NULL;
static u32 g_comp_sid = SECSID_NULL;
static struct cred *g_su_cred;
static spinlock_t g_su_cred_lock;

/* Inbound rules: a denial whose target is the su domain is triaged against the
 * same class/permission set KernelSU grants, so system services can still
 * reach the su process they used to talk to. */
static unsigned long g_scm_addr;
static u16 g_ksvc_cls;
static u16 g_ksu_c_binder, g_ksu_c_fd, g_ksu_c_fifo, g_ksu_c_uss;
static u16 g_ksu_c_proc, g_ksu_c_dir, g_ksu_c_file, g_ksu_c_memfd;
static u32 g_ksu_m_binder, g_ksu_m_fd, g_ksu_m_fifo, g_ksu_m_uss, g_ksu_m_memfd;
static u32 g_ksu_p_sigchld, g_ksu_p_getpgid, g_ksu_p_sigkill, g_ksu_p_getattr;
static u32 g_ksu_p_search, g_ksu_p_dir_read, g_ksu_p_file_open, g_ksu_p_file_read;
static u32 g_ksu_sid_init, g_ksu_sid_sm, g_ksu_sid_logd, g_ksu_sid_hws, g_ksu_sid_ss;
static bool g_ksu_ready;

static bool g_decision_degraded;
/* ABI shape evidence: a state-form first argument is a kernel pointer, a
 * plain-form one a zero-extended u32 ssid. The counters stop at the sample cap
 * so the steady-state denial path stays read-only. */
#define KP_SHAPE_SAMPLES 4096u
static u32 g_state_hits;
static u32 g_plain_hits;
static bool g_shape_decided;
static u32 g_secctx_alias_n;

/* Counted from the passthrough path so that the evidence exists before the
 * self-test runs, but only until the count is decided: after that the cost is
 * one flag read instead of three counter accesses per denial. */
static __always_inline void kp_shape_note(void *a0)
{
    if (likely(READ_ONCE(g_shape_decided))) return;
    if (((u64)(uintptr_t)a0) >= 0xffff000000000000ull)
        g_state_hits++;
    else
        g_plain_hits++;
    if (g_state_hits + g_plain_hits >= KP_SHAPE_SAMPLES) WRITE_ONCE(g_shape_decided, true);
}

/* Live decision-plane self-test (module se_decision.c:1884-1939). binder is
 * 57 in the hook/classmap order, not the policy order. */
#define KP_BINDER_HOOK_CLASS 57u
typedef int (*avc_has_perm_plain_fn)(u32 ssid, u32 tsid, u16 tclass, u32 requested, void *auditdata);
typedef int (*avc_has_perm_state_fn)(void *state, u32 ssid, u32 tsid, u16 tclass, u32 requested, void *auditdata);
static avc_has_perm_plain_fn kp_avc_has_perm_plain;
static avc_has_perm_state_fn kp_avc_has_perm_state;
static unsigned long kp_selinux_state_addr;

u32 selinux_decision_su_sid(void)
{
    return READ_ONCE(g_su_sid);
}

/* 1 when the triage is installed and its live self-test passed. */
int selinux_decision_ready(void)
{
    return !g_decision_degraded && READ_ONCE(g_su_sid) != SECSID_NULL;
}

/* 1: state-form avc_denied, 0: plain form, -1: no call seen yet. */
int selinux_decision_avc_shape(void)
{
    if (!g_state_hits && !g_plain_hits) return -1;
    return g_state_hits > g_plain_hits;
}

/* ---- secclass_map helpers ---- */

static bool kp_kptr_ok(const void *p)
{
    return p && !is_bad_address((void *)p);
}

static u16 kp_class_of(const char *name)
{
    u32 i;

    if (!g_scm_addr) return 0;
    for (i = 0; i < KP_SCM_MAX; i++) {
        struct security_class_mapping *map = (void *)(g_scm_addr + i * KP_SCM_SIZE);
        if (!kp_kptr_ok(map->name)) break;
        if (!strcmp(map->name, name)) return (u16)(i + 1);
    }
    return 0;
}

static u32 kp_perm_bit(u16 cls, const char *perm)
{
    struct security_class_mapping *map;
    u32 i;

    if (!g_scm_addr || !cls || cls > KP_SCM_MAX) return 0;
    map = (void *)(g_scm_addr + (u32)(cls - 1) * KP_SCM_SIZE);
    for (i = 0; i < KP_PERM_MAX; i++) {
        if (!kp_kptr_ok(map->perms[i])) break;
        if (!strcmp(map->perms[i], perm)) return 1u << i;
    }
    return 0;
}

static bool kp_scm_init(void)
{
    unsigned long addr = lookup_name_with_suffix("secclass_map");
    struct security_class_mapping *map;

    if (!addr || is_bad_address((void *)addr)) return false;
    map = (void *)addr;
    if (!kp_kptr_ok(map[0].name) || strcmp(map[0].name, "security")) return false;
    if (!kp_kptr_ok(map[1].name) || strcmp(map[1].name, "process")) return false;
    g_scm_addr = addr;
    return true;
}

static void kp_ksu_init(void)
{
    g_ksu_ready = false;

    if (!g_scm_addr && !kp_scm_init()) {
        logkfw("secclass_map unresolved, inbound rules off\n");
        return;
    }

    g_ksvc_cls = kp_class_of("kernel_service");
    g_ksu_c_binder = kp_class_of("binder");
    g_ksu_c_fd = kp_class_of("fd");
    g_ksu_c_fifo = kp_class_of("fifo_file");
    g_ksu_c_uss = kp_class_of("unix_stream_socket");
    g_ksu_c_proc = kp_class_of("process");
    g_ksu_c_dir = kp_class_of("dir");
    g_ksu_c_file = kp_class_of("file");
    g_ksu_c_memfd = kp_class_of("memfd_file");

    if (!g_ksu_c_binder || !g_ksu_c_fd || !g_ksu_c_fifo || !g_ksu_c_uss || !g_ksu_c_proc || !g_ksu_c_dir ||
        !g_ksu_c_file) {
        logkfw("inbound class map incomplete (binder=%u fd=%u fifo=%u uss=%u proc=%u dir=%u file=%u)\n",
               g_ksu_c_binder, g_ksu_c_fd, g_ksu_c_fifo, g_ksu_c_uss, g_ksu_c_proc, g_ksu_c_dir, g_ksu_c_file);
        return;
    }

    g_ksu_m_binder = 0xffffffff;
    g_ksu_m_fd = kp_perm_bit(g_ksu_c_fd, "use");
    g_ksu_m_fifo = kp_perm_bit(g_ksu_c_fifo, "write") | kp_perm_bit(g_ksu_c_fifo, "read") |
                   kp_perm_bit(g_ksu_c_fifo, "open") | kp_perm_bit(g_ksu_c_fifo, "getattr");
    g_ksu_m_uss = kp_perm_bit(g_ksu_c_uss, "read") | kp_perm_bit(g_ksu_c_uss, "write") |
                  kp_perm_bit(g_ksu_c_uss, "connectto") | kp_perm_bit(g_ksu_c_uss, "getopt") |
                  kp_perm_bit(g_ksu_c_uss, "getattr");
    g_ksu_p_sigchld = kp_perm_bit(g_ksu_c_proc, "sigchld");
    g_ksu_p_getpgid = kp_perm_bit(g_ksu_c_proc, "getpgid");
    g_ksu_p_sigkill = kp_perm_bit(g_ksu_c_proc, "sigkill");
    g_ksu_p_getattr = kp_perm_bit(g_ksu_c_proc, "getattr");
    g_ksu_p_search = kp_perm_bit(g_ksu_c_dir, "search");
    g_ksu_p_dir_read = kp_perm_bit(g_ksu_c_dir, "read");
    g_ksu_p_file_open = kp_perm_bit(g_ksu_c_file, "open");
    g_ksu_p_file_read = kp_perm_bit(g_ksu_c_file, "read");
    if (g_ksu_c_memfd) {
        g_ksu_m_memfd = kp_perm_bit(g_ksu_c_memfd, "execute") | kp_perm_bit(g_ksu_c_memfd, "getattr") |
                        kp_perm_bit(g_ksu_c_memfd, "map") | kp_perm_bit(g_ksu_c_memfd, "read") |
                        kp_perm_bit(g_ksu_c_memfd, "write");
    }

    g_ksu_ready = true;
    logkfi("inbound classes binder=%u fd=%u fifo=%u uss=%u proc=%u dir=%u file=%u memfd=%u ksvc=%u\n",
           g_ksu_c_binder, g_ksu_c_fd, g_ksu_c_fifo, g_ksu_c_uss, g_ksu_c_proc, g_ksu_c_dir, g_ksu_c_file,
           g_ksu_c_memfd, g_ksvc_cls);
}

static u32 kp_sid_of(const char *ctx)
{
    u32 sid = SECSID_NULL;

    if (!secctx_to_secid_backup) return SECSID_NULL;
    secctx_to_secid_backup(ctx, strlen(ctx), &sid);
    return sid;
}

static void kp_ksu_recal_sids(void)
{
    g_ksu_sid_init = kp_sid_of("u:r:init:s0");
    g_ksu_sid_sm = kp_sid_of("u:r:servicemanager:s0");
    g_ksu_sid_logd = kp_sid_of("u:r:logd:s0");
    g_ksu_sid_hws = kp_sid_of("u:r:hwservicemanager:s0");
    g_ksu_sid_ss = kp_sid_of("u:r:system_server:s0");
    logkfi("inbound sids init=%u sm=%u logd=%u hws=%u ss=%u\n", g_ksu_sid_init, g_ksu_sid_sm, g_ksu_sid_logd,
           g_ksu_sid_hws, g_ksu_sid_ss);
}

/* Permission mask an inbound request may use. 0xffffffff = all classes for an
 * init source; 0 = no rule, the original denial stays. */
static u32 kp_ksu_rule_mask(u32 ssid, u16 tclass)
{
    u32 mask = 0;

    if (!g_ksu_ready) return 0;
    if (g_ksu_sid_init && ssid == g_ksu_sid_init) return 0xffffffff;

    if (tclass == g_ksu_c_binder) return g_ksu_m_binder;
    if (tclass == g_ksu_c_fd) return g_ksu_m_fd;
    if (tclass == g_ksu_c_fifo) return g_ksu_m_fifo;
    if (tclass == g_ksu_c_uss) return g_ksu_m_uss;
    if (g_ksu_c_memfd && tclass == g_ksu_c_memfd) return g_ksu_m_memfd;
    if (tclass == g_ksu_c_proc) {
        mask = g_ksu_p_sigchld;
        if (g_ksu_sid_ss && ssid == g_ksu_sid_ss) mask |= g_ksu_p_getpgid | g_ksu_p_sigkill;
        if ((g_ksu_sid_sm && ssid == g_ksu_sid_sm) || (g_ksu_sid_hws && ssid == g_ksu_sid_hws))
            mask |= g_ksu_p_getattr;
        return mask;
    }
    if (tclass == g_ksu_c_dir) {
        if (g_ksu_sid_sm && ssid == g_ksu_sid_sm) mask |= g_ksu_p_search | g_ksu_p_dir_read;
        if ((g_ksu_sid_logd && ssid == g_ksu_sid_logd) || (g_ksu_sid_hws && ssid == g_ksu_sid_hws))
            mask |= g_ksu_p_search;
        return mask;
    }
    if (tclass == g_ksu_c_file) {
        if (g_ksu_sid_sm && ssid == g_ksu_sid_sm) mask |= g_ksu_p_file_open | g_ksu_p_file_read;
        if (g_ksu_sid_logd && ssid == g_ksu_sid_logd) mask |= g_ksu_p_file_read | g_ksu_p_file_open;
        if (g_ksu_sid_hws && ssid == g_ksu_sid_hws) mask |= g_ksu_p_file_read | g_ksu_p_file_open;
        return mask;
    }
    return 0;
}

/* ---- task-level triage ----
 *
 * The credential switch (su commit / exec gate) already made the trusted tasks
 * carry the su sid.  Honour that at the deny point instead of keeping a
 * per-task flag: two loads and one compare, no table lookup, no policy write.
 * The offset of cred->security is located once from a cred whose sid we just
 * wrote (the kernel has no BTF here, so cred_offset.security_offset is -1).
 */

static u32 g_cred_sec_add;
static unsigned long p_blob_sizes;

/* The sid lookup is three dependent loads (task -> cred -> blob -> sid), and
 * that chain is the floor: nothing can be cached between calls without a
 * seqlock that costs more than the load it saves.  What is avoidable is the
 * metadata around it.  The three offsets are resolved once, so they are packed
 * into a single word -- one load yields a consistent (task offset, security
 * offset, blob addend) triple, which also closes the window where a reader
 * could pair a freshly published offset with a stale addend on a weakly
 * ordered core.  Publishing them as separate words would need a barrier. */
static u64 g_cred_sid_path;

#define KP_CRED_PATH(cred_off, sec_off, add) \
    (((u64)((u32)(cred_off) & 0xffffu) << 48) | ((u64)((u32)(sec_off) & 0xffffu) << 32) | (u64)(u32)(add))
#define KP_CRED_PATH_CRED(p) ((u32)((p) >> 48))
#define KP_CRED_PATH_SEC(p)  ((u32)(((p) >> 32) & 0xffffu))
#define KP_CRED_PATH_ADD(p)  ((u32)(p))

static u32 kp_locate_cred_sec(void *cred, u32 sid)
{
    u32 off;

    if (!cred || !sid || sid < 2u) return 0;

    /* 5.1+ shares one LSM blob per cred: selinux_cred() = security + lbs_cred
     * (6.1 objsec.h:151-154). 4.19 has no blob sizes and keeps a dedicated
     * pointer, found by scanning below. */
    if (p_blob_sizes && cred_offset.security_offset > 0) {
        u8 *base = *(u8 **)((uintptr_t)cred + cred_offset.security_offset);
        u32 lbs = *(u32 *)p_blob_sizes;

        if (base && ((u32 *)(base + lbs))[1] == sid) {
            g_cred_sec_add = lbs;
            return (u32)cred_offset.security_offset;
        }
    }

    for (off = 0; off + 8u <= 0x100u; off += 8u) {
        void *p = *(void **)((uintptr_t)cred + off);

        if (!kp_kptr_ok(p)) continue;
        if (((u32 *)p)[1] == sid && ((u32 *)p)[0] <= 0x10000u) return off;
    }
    return 0;
}

/* Always inlined: the passthrough path must not spill x0-x8 just to make this
 * call, or the point of the thin wrapper is lost.  Every offset comes from the
 * one packed word, so the guard costs a single load and the only chain left is
 * task -> cred -> blob -> sid. */
static __always_inline u32 kp_current_cred_sid(void)
{
    u64 path = READ_ONCE(g_cred_sid_path);
    struct cred *cred;
    void *blob;

    if (unlikely(!path)) return SECSID_NULL;
    cred = *(struct cred **)((uintptr_t)current + KP_CRED_PATH_CRED(path));
    if (!cred) return SECSID_NULL;
    blob = *(void **)((uintptr_t)cred + KP_CRED_PATH_SEC(path));
    if (!blob) return SECSID_NULL;
    return ((u32 *)((uintptr_t)blob + KP_CRED_PATH_ADD(path)))[1];
}

/* ---- avc_denied triage ----
 *
 * This is installed as an inline hook, so every denial pays the entry
 * trampoline whether or not it has anything to do with su.  Everything in
 * front of that decision therefore stays minimal: no argument array, no shape
 * branch, no spills -- three register compares plus the one cred read that the
 * "ssid is not the caller's cred" case still needs.  Anything that can flip or
 * partially grant a decision lives in kp_avc_denied_slow(). */
static __attribute__((__noinline__)) int kp_avc_denied_slow(void *a0, void *a1, void *a2, void *a3, void *a4,
                                                            void *a5, void *a6, void *a7, void *a8);

static int selinux_decision_avc_denied(void *a0, void *a1, void *a2, void *a3, void *a4, void *a5, void *a6,
                                       void *a7, void *a8)
{
    u32 su_sid = READ_ONCE(g_su_sid);

    kp_shape_note(a0);

    /* su_sid is written once the boot policy resolves; until then, and after a
     * failed self-test, the hook is a pure passthrough. */
    if (unlikely(READ_ONCE(g_decision_degraded) || su_sid == SECSID_NULL)) goto passthrough;

    /* Shape-independent prefilter.  state form: ssid=a1, tsid=a2; plain form:
     * ssid=a0, tsid=a1.  The kernel_service/use_as_override case needs
     * tsid==su as well, so these three compares cover it too.  A pointer whose
     * low 32 bits happen to equal a sid only costs a slow-path visit, never a
     * wrong allow.  The cred read is the one condition the sid registers cannot
     * answer: a check whose ssid is an override rather than the caller's cred. */
    if ((u32)(uint64_t)a0 != su_sid && (u32)(uint64_t)a1 != su_sid && (u32)(uint64_t)a2 != su_sid &&
        kp_current_cred_sid() != su_sid)
        goto passthrough;

    return kp_avc_denied_slow(a0, a1, a2, a3, a4, a5, a6, a7, a8);

passthrough:
    return avc_denied_backup ? avc_denied_backup(a0, a1, a2, a3, a4, a5, a6, a7, a8) : -EACCES;
}

static __attribute__((__noinline__)) int kp_avc_denied_slow(void *a0, void *a1, void *a2, void *a3, void *a4,
                                                            void *a5, void *a6, void *a7, void *a8)
{
    void *args[9] = { a0, a1, a2, a3, a4, a5, a6, a7, a8 };
    u32 ssid_off;
    u32 avd_off;
    u32 ssid, tsid, requested;
    u16 tclass;
    u32 su_sid;
    struct av_decision *avd;
    bool state_shape = ((u64)(uintptr_t)a0) >= 0xffff000000000000ull;
    /* 6.13 added base_perm: still nine arguments with the decision pointer in
     * slot 8, but the first argument is now the plain ssid. The 8-argument
     * form keeps a caller stack word in slot 8, so slot 8 is only trusted as
     * an avd pointer from 6.13 on. */
    bool base_perm_shape = !state_shape && kver >= VERSION(6, 13, 0) &&
                           ((u64)(uintptr_t)a8) >= 0xffff000000000000ull;

    if (state_shape) {
        ssid_off = 1;
        avd_off = 8;
    } else {
        ssid_off = 0;
        avd_off = base_perm_shape ? 8u : 7u;
    }

    ssid = (u32)(uint64_t)args[ssid_off];
    tsid = (u32)(uint64_t)args[ssid_off + 1];
    tclass = (u16)((uint32_t)(uint64_t)args[ssid_off + 2] & 0xffffu);
    requested = (u32)(uint64_t)args[ssid_off + 3];
    avd = (struct av_decision *)args[avd_off];

    su_sid = READ_ONCE(g_su_sid);

    /* comp_sid is an alias of su_sid (on_policy_loaded writes both), so one id
     * covers every check this hook needs. */
    if (g_decision_degraded || su_sid == SECSID_NULL) goto passthrough;

    /* The caller itself sits in su: privileged, nothing left to check. */
    if (ssid == su_sid) goto flip;

    /* set_security_override() checks current -> su with
     * kernel_service/use_as_override before writing the sid; the caller is
     * init/shell, so this check is not covered by the rule table. */
    if (g_ksvc_cls && tclass == g_ksvc_cls && tsid == su_sid) goto flip;

    if (tsid == su_sid) {
        /* Inbound: the target carries su. The KSU table is the whole policy on
         * this path -- the absorbed copy is no longer consulted, so the cost
         * is two compares plus one rule lookup. */
        u32 mask = kp_ksu_rule_mask(ssid, tclass);

        if (mask == 0xffffffffu) goto flip;
        if (mask & requested) {
            u32 grant = requested & mask;

            if (avd) {
                avd->allowed |= grant;
                avd->auditdeny &= ~grant;
            }
            return 0;
        }

        /* Keep the su target out of the audit record on a denial. */
        if (avd) avd->auditdeny &= ~requested;
        goto passthrough;
    }

    /* Neither side names su. The kernel denial stands unless the calling task
     * itself carries su (a check whose ssid is not the caller's cred). */
    if (kp_current_cred_sid() == su_sid) goto flip;

passthrough:
    return avc_denied_backup ? avc_denied_backup(a0, a1, a2, a3, a4, a5, a6, a7, a8) : -EACCES;

/* The flip lives in the caller's avd copy, never in the avc node: a cached
 * grant would answer later checks without reaching this triage. */
flip:
    if (avd) {
        avd->allowed = 0xffffffff;
        avd->auditallow = 0;
        avd->auditdeny = 0;
    }
    return 0;
}

/* ---- secctx lookup: live first, alias only what live cannot resolve ---- */

#define KP_SECCTX_BUF 96u

/* True when the third segment (type) of "u:r:<type>[:...]" is @name. */
static int kp_ctx_seg_eq(const char *a, const char *b, u32 n)
{
    u32 i;

    for (i = 0; i < n; i++) {
        if (a[i] != b[i]) return 0;
    }
    return 1;
}

static int kp_ctx_type_is(const char *s, u32 len, const char *name)
{
    u32 i, seg = 0, st = 0, n = 0, l;

    while (name[n]) n++;
    for (i = 0; i < len && s[i]; i++) {
        if (s[i] != ':') continue;
        if (seg == 2) {
            l = i - st;
            return l == n && kp_ctx_seg_eq(s + st, name, n);
        }
        seg++;
        st = i + 1;
    }
    return 0;
}

static int selinux_decision_secctx_to_secid(const char *secdata, u32 seclen, u32 *secid)
{
    char buf[KP_SECCTX_BUF];
    u8 ctx[KP_SE_CTX_BUF];
    unsigned int i, seg = 1, seg_len = 0, seg_ok = 1;
    int rc, prc;

    if (!secctx_to_secid_backup) return -ENOSYS;

    /* The component domain is never part of live: manager reloads are absorbed
     * into the copy. A privileged lookup of that domain therefore answers with
     * the su sid, which is the sid those tasks actually carry. */
    if (secid && selinux_decision_ready() && READ_ONCE(g_su_sid) && seclen &&
        (kp_ctx_type_is(secdata, seclen, "magisk") || kp_ctx_type_is(secdata, seclen, "ksu") ||
         kp_ctx_type_is(secdata, seclen, "apatch"))) {
        *secid = READ_ONCE(g_su_sid);
        if (++g_secctx_alias_n <= 8u)
            logkfi("secctx comp '%.16s' -> su sid=%u\n", secdata, READ_ONCE(g_su_sid));
        return 0;
    }

    rc = secctx_to_secid_backup(secdata, seclen, secid);
    if (!rc || !secid) return rc;

    if (!selinux_decision_ready() || !READ_ONCE(g_comp_sid) || !seclen || seclen >= sizeof(buf)) return rc;

    memcpy(buf, secdata, seclen);
    buf[seclen] = 0;

    for (i = 0; i < seclen; i++) {
        if (buf[i] == ':') {
            if (!seg_len) seg_ok = 0;
            seg++;
            seg_len = 0;
        } else {
            seg_len++;
        }
    }
    if (!seg_len || seg < 3u || seg > 5u) seg_ok = 0;
    if (!seg_ok) return rc;

    memset(ctx, 0, sizeof(ctx));
    prc = selinux_sepolicy_parse_ctx(buf, ctx);
    /* -2 means the copy does not carry the type (injection not absorbed yet):
     * the shape is legal, so the alias still applies. */
    if (prc && prc != -2) return rc;

    if (secid) *secid = READ_ONCE(g_comp_sid);
    if (++g_secctx_alias_n <= 8u) logkfi("secctx alias '%.16s' -> comp sid=%u\n", buf, READ_ONCE(g_comp_sid));
    return 0;
}

/* ---- su credential ---- */

static void selinux_decision_rebuild_su_cred(u32 sid)
{
    struct cred *cred;
    unsigned long flags;

    if (!kfunc(prepare_creds) || !kfunc(set_security_override) || !kfunc(abort_creds)) return;

    cred = kp_su_cred_prepare(0);
    if (!cred) {
        logkfw("prepare su cred failed\n");
        return;
    }
    if (set_security_override(cred, sid)) {
        abort_creds(cred);
        logkfw("set su sid %u on cred failed\n", sid);
        return;
    }
    if (!READ_ONCE(g_cred_sid_path)) {
        u32 sec_off = kp_locate_cred_sec(cred, sid);
        u32 cred_off = (u32)task_struct_offset.cred_offset;

        /* Without both offsets the lookup stays off and the triage keeps its
         * ssid/tsid-only behaviour instead of reading a guessed address. */
        if (sec_off && cred_off) {
            WRITE_ONCE(g_cred_sid_path, KP_CRED_PATH(cred_off, sec_off, g_cred_sec_add));
            logkfi("cred sid path: cred off=%u sec off=%u add=%u\n", cred_off, sec_off, g_cred_sec_add);
        }
    }

    /* override_creds() takes its own reference, so a racing enter either gets
     * the old cred before the swap (and pins it) or the new one afterwards.
     * The old cred may still be pinned by an active window: do not free it. */
    flags = kp_private_spin_lock(&g_su_cred_lock);
    WRITE_ONCE(g_su_cred, cred);
    kp_private_spin_unlock(&g_su_cred_lock, flags);
}

const struct cred *selinux_decision_su_cred_enter(void)
{
    const struct cred *saved = NULL;
    unsigned long flags;

    if (!kfunc(override_creds)) return NULL;
    flags = kp_private_spin_lock(&g_su_cred_lock);
    if (g_su_cred) saved = override_creds(g_su_cred);
    kp_private_spin_unlock(&g_su_cred_lock, flags);
    return saved;
}
KP_EXPORT_SYMBOL(selinux_decision_su_cred_enter);

void selinux_decision_su_cred_leave(const struct cred *saved)
{
    if (saved && kfunc(revert_creds)) revert_creds(saved);
}
KP_EXPORT_SYMBOL(selinux_decision_su_cred_leave);

/* One live probe after the hooks are in place: init -> su binder 0xf must be
 * allowed by our own replace. A failure means the decision plane is not
 * effective, so pass everything through instead of half-applying it. */
static void selinux_decision_selftest(void)
{
    int shape;
    int rc;

    if (!g_su_sid || !g_ksu_sid_init) return;
    shape = selinux_decision_avc_shape();
    if (shape < 0) {
        logkfw("decision selftest skipped: no avc_denied shape evidence yet\n");
        return;
    }
    if (shape) {
        if (!kp_avc_has_perm_state || !kp_selinux_state_addr) {
            logkfw("decision selftest unavailable (avc_has_perm/state)\n");
            return;
        }
        rc = kp_avc_has_perm_state((void *)kp_selinux_state_addr, g_ksu_sid_init, g_su_sid,
                                   KP_BINDER_HOOK_CLASS, 0xfu, NULL);
    } else {
        if (!kp_avc_has_perm_plain) {
            logkfw("decision selftest unavailable (avc_has_perm)\n");
            return;
        }
        rc = kp_avc_has_perm_plain(g_ksu_sid_init, g_su_sid, KP_BINDER_HOOK_CLASS, 0xfu, NULL);
    }

    if (rc) {
        g_decision_degraded = true;
        logkfw("decision selftest failed rc=%d, degraded to passthrough\n", rc);
    } else {
        logkfi("decision selftest ok (init=%u su=%u binder=%u)\n", g_ksu_sid_init, g_su_sid,
               KP_BINDER_HOOK_CLASS);
    }
}

void selinux_decision_on_policy_loaded(void)
{
    u32 sid = SECSID_NULL;
    u32 old_sid;
    int rc;

    if (!secctx_to_secid_backup) return;

    if (!g_scm_addr || !g_ksu_ready) kp_ksu_init();
    if (!g_ksvc_cls && g_scm_addr) g_ksvc_cls = kp_class_of("kernel_service");
    kp_ksu_recal_sids();

    rc = secctx_to_secid_backup(KP_SU_CONTEXT, sizeof(KP_SU_CONTEXT) - 1, &sid);
    if (rc || sid < 2u) {
        /* A boot-time load can run before the new policy is published: the
         * lookup then answers the kernel initial sid. Skip the rebuild instead
         * of switching tasks to it; a later load retries. */
        logkfw("su context unresolved rc=%d sid=%u, keep sid %u\n", rc, sid, READ_ONCE(g_su_sid));
        return;
    }

    old_sid = READ_ONCE(g_su_sid);
    WRITE_ONCE(g_su_sid, sid);
    /* The component domain never enters live: manager reloads are absorbed
     * into the copy, and a privileged request for that domain is aliased to
     * the su sid. So the component sid is the su sid, always. */
    WRITE_ONCE(g_comp_sid, sid);
    if (!g_su_cred || old_sid != sid) selinux_decision_rebuild_su_cred(sid);
    logkfi("su sid=%u comp sid=%u\n", sid, READ_ONCE(g_comp_sid));
    selinux_decision_selftest();
}

/* An avc node is computed once and then served from the cache, so a decision
 * flipped later is never re-evaluated. Ind flushes the cache after every
 * recalibration for the same reason. Callers must be in process context:
 * avc_ss_reset runs reset callbacks that may wait for an RCU grace period, so
 * it cannot be called from an RCU read section (KP event threads).
 *
 * Shape: <6.4 takes (struct selinux_avc *avc, u32 seqno), >=6.4 takes seqno
 * only; seqno 0 clears the cache without pushing a notif. */
static unsigned long p_avc_reset;
static unsigned long p_avc_struct;

void selinux_decision_flush_avc(void)
{
    if (!p_avc_reset) return;

    if (kver >= VERSION(6, 4, 0))
        ((int (*)(u32))p_avc_reset)(0);
    else if (p_avc_struct)
        ((int (*)(void *, u32))p_avc_reset)((void *)p_avc_struct, 0);
}

/* A live reload rebuilds the sidtab, so a su sid resolved earlier no longer
 * names the su context. The manager's writes come through selinuxfs and are
 * absorbed, but APatch and vendor init also reach the kernel entry directly;
 * the selinuxfs gate cannot see those. Hook the entry and re-resolve after
 * every successful load, which is what keeps commit_common_su honest. */
static unsigned long p_sec_load_policy;
static void *sec_load_policy_backup;

static int kp_sec_load_policy4(void *state, void *data, size_t len, void *load_state)
{
    int rc = ((int (*)(void *, void *, size_t, void *))sec_load_policy_backup)(state, data, len, load_state);

    if (!rc) selinux_decision_on_policy_loaded();
    return rc;
}

static int kp_sec_load_policy_state(void *state, void *data, size_t len)
{
    int rc = ((int (*)(void *, void *, size_t))sec_load_policy_backup)(state, data, len);

    if (!rc) selinux_decision_on_policy_loaded();
    return rc;
}

static int kp_sec_load_policy(void *data, size_t len)
{
    int rc = ((int (*)(void *, size_t))sec_load_policy_backup)(data, len);

    if (!rc) selinux_decision_on_policy_loaded();
    return rc;
}

int selinux_decision_install(void)
{
    unsigned long addr;
    hook_err_t err;

    if (!selinux_hide_is_supported()) return 0;
    spin_lock_init(&g_su_cred_lock);
    kp_ksu_init();

    p_avc_reset = lookup_name_with_suffix("avc_ss_reset");
    p_avc_struct = lookup_name_with_suffix("selinux_avc");
    if (!p_avc_reset)
        logkfw("avc_ss_reset not found, cache will not be flushed\n");
    else if (kver < VERSION(6, 4, 0) && !p_avc_struct)
        logkfw("selinux_avc not found, cache will not be flushed\n");

    /* One symbol, two call shapes; the shape is selected from the live
     * avc_denied evidence, not from the preset version. */
    kp_avc_has_perm_plain = (avc_has_perm_plain_fn)lookup_name_with_suffix("avc_has_perm");
    kp_avc_has_perm_state = (avc_has_perm_state_fn)lookup_name_with_suffix("avc_has_perm");
    kp_selinux_state_addr = lookup_name_with_suffix("selinux_state");
    if (!kp_avc_has_perm_plain) logkfw("avc_has_perm not found for selftest\n");
    if (!kp_selinux_state_addr) logkfw("selinux_state not found for selftest\n");

    p_blob_sizes = lookup_name_with_suffix("selinux_blob_sizes");
    addr = lookup_name_with_suffix("security_secctx_to_secid");
    if (addr) {
        err = hook((void *)addr, (void *)selinux_decision_secctx_to_secid,
                   (void **)&secctx_to_secid_backup);
        if (err != HOOK_NO_ERR) logkfw("selinux_hide: secctx hook failed: %d\n", err);
    } else {
        logkfw("selinux_hide: security_secctx_to_secid missing\n");
    }

    addr = patch_config->avc_denied;
    if (addr) {
        err = hook((void *)addr, (void *)selinux_decision_avc_denied, (void **)&avc_denied_backup);
        if (err != HOOK_NO_ERR) logkfw("selinux_hide: avc_denied hook failed: %d\n", err);
    } else {
        logkfw("selinux_hide: avc_denied missing\n");
    }

    p_sec_load_policy = lookup_name_with_suffix("security_load_policy");
    if (p_sec_load_policy) {
        /* 3 args on 4.19 and 6.6 (state dropped, load_state kept), 4 on
         * 5.10-6.3. Forward all argument registers: an extra one is ignored by
         * a shorter callee on AAPCS64, a missing one is not. */
        err = hook((void *)p_sec_load_policy, (void *)kp_sec_load_policy4, &sec_load_policy_backup);
        if (err != HOOK_NO_ERR) logkfw("selinux_hide: policy hook failed: %d\n", err);
    } else {
        logkfw("selinux_hide: security_load_policy missing\n");
    }

    return 0;
}
