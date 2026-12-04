/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Copyright (C) 2026 bmax121. All Rights Reserved.
 *
 * SELinux policy copy for the built-in hide engine.
 *
 * The copy is a policydb parsed out of a policy blob by the kernel's own
 * policydb_read(), so every inner table belongs to it. Privileged queries are
 * answered from it (parse/render/compute_av all take the copy), live stays
 * factory. Calibration locates the live policydb and the field offsets from
 * the running kernel instead of a version table.
 */

#include <selinux_sepolicy.h>
#include <selinux_hide.h>
#include <selinux_decision.h>

#include <ktypes.h>
#include <common.h>
#include <log.h>
#include <ksyms.h>
#include <kallsyms.h>
#include <hook.h>
#include <predata.h>
#include <kputils.h>
#include <baselib.h>
#include <linux/fs.h>
#include <linux/err.h>
#include <linux/kernel.h>
#include <linux/slab.h>
#include <linux/vmalloc.h>
#include <linux/string.h>
#include <asm/current.h>
#include <asm/cmpxchg.h>
#include <uapi/asm-generic/errno.h>
#include <security/selinux/include/security.h>
#include <security/selinux/include/avc.h>

/* ---- constants ---- */

#define KP_SE_PDB_BUF  2048u          /* covers policydb 4.19 (488B) .. 6.18 (608B) */
#define KP_SE_MAX_BIN  (64u << 20)
#define KP_SE_MAGIC    0xf97cff8cu    /* SELINUX_MAGIC in the serialized header */
#define KP_SE_CTX_BUF  256u           /* struct context prefix, generous */
#define KP_SE_AVD_BUF  64u
#define KP_SE_GFP      0xcc0u         /* __GFP_RECLAIM | __GFP_IO | __GFP_FS */
#define KP_SECSID_NULL 0u

#define KP_SE_SYM_COMMONS 0u
#define KP_SE_SYM_CLASSES 1u
#define KP_SE_SYM_ROLES   2u
#define KP_SE_SYM_TYPES   3u
#define KP_SE_SYM_USERS   4u
#define KP_SE_SYM_NUM     8u

#define KP_SE_STR_MLS (-95)

struct kp_se_out {
    char *buf;
    u32 cap;
    u32 n;
};

struct kp_bin_hdr {
    u32 vers;
    u32 perm_off;
    u32 perm_len;
    u32 sym_num;
    u32 np_off;
};

/* Calibration result. Offsets are derived from the running kernel. */
struct kp_se_calib {
    int ok;
    u32 kver_major, kver_minor;
    u32 vers;      /* policy version from the serialized header */
    u32 perm;      /* permissive_map offset inside policydb */
    u32 lenoff;    /* len offset inside policydb */
    u32 bin_len;
    u32 slot;      /* selinux_state slot holding the policy container */
    u32 pdb_off;   /* policydb offset inside the container */
    void *container;
    void *sidtab;
    void *copy;    /* our own policydb */
    void *pdb;     /* live policydb */
    u32 su_type;
    u32 probe_hits;
    u32 sym_num;
    u32 symtab_off;
    u32 symtab_stride;
    u32 avtab_off;
    u32 avtab_nel;
    u32 rules_ok;
    u32 rules_fail;
};

static struct kp_se_calib L;

/* ---- symbol slots (resolved once at boot) ---- */

static unsigned long p_read_policy;
static unsigned long p_pdb_read;
static unsigned long p_pdb_destroy;
static unsigned long p_pdb_write;
static unsigned long p_eval_conds;
static unsigned long p_eval_cond_node;
static unsigned long p_kread;
static unsigned long p_secctx_to_sid;
static unsigned long p_sidtab_entry;
static unsigned long p_sidtab_search;
static unsigned long p_sidtab_to_sid;
static unsigned long p_ctx_to_str;
static unsigned long p_compute_av;
static unsigned long p_avtab_node_search;
static unsigned long p_avtab_search;
static unsigned long p_avtab_add;
static unsigned long p_avtab_read;
static unsigned long p_symtab_search;
static unsigned long p_hashtab_search;
static unsigned long p_get_perms;
static unsigned long p_ebitmap_set;
static unsigned long p_get_bit;
static unsigned long p_kfree;
static unsigned long p_kvzalloc;
static unsigned long p_kvfree;
static unsigned long p_vmalloc;
static unsigned long p_vfree;
static unsigned long p_vmalloc_user;
static unsigned long p_selinux_state;

static void *g_copy_prev;
static void *g_rp_mirror;
static void *g_rp_mirror_prev;
static u32 g_rp_mirror_len;
static void *g_policy_image;
static size_t g_policy_image_len;

static bool g_backup_ready;
static bool g_clean_locked;
static bool g_snapshot_dirty;
static int g_factory_deny_unknown = 1;
static void *g_calib_blob; /* serialized policy kept from calibration */
static volatile int g_snapshot_busy;
static void *g_defer_blob;
static size_t g_defer_len;

/* ---- primitives (KP side) ---- */

static int kp_se_kread(void *dst, const void *src, unsigned long n)
{
    if (!p_kread) return -1;
    return ((int (*)(void *, const void *, unsigned long))p_kread)(dst, src, n);
}static int kp_se_kptr_ok(u64 v)
{
    return v && (v >> 48) == 0xffffull && v != 0xffffffffffffffffull;
}

static int kp_se_eq(const void *a, const void *b, unsigned long n)
{
    const u8 *x = a, *y = b;
    unsigned long i;

    for (i = 0; i < n; i++)
        if (x[i] != y[i]) return 0;
    return 1;
}

static int kp_se_str_eq(const char *a, const char *b)
{
    if (!a || !b) return 0;
    while (*a && *a == *b) {
        a++;
        b++;
    }
    return *a == *b;
}

static u32 kp_se_rd32(const u8 *p)
{
    u32 v = 0;

    memcpy(&v, p, 4);
    return v;
}

static u64 kp_se_rd64(const u8 *p)
{
    u64 v = 0;

    memcpy(&v, p, 8);
    return v;
}

static void kp_se_wr32(u8 *p, u32 v)
{
    memcpy(p, &v, 4);
}

static void kp_se_wr64(u8 *p, u64 v)
{
    memcpy(p, &v, 8);
}

void *kp_vmalloc(unsigned long size)
{
    if (!p_vmalloc) return 0;
    return ((void *(*)(unsigned long))p_vmalloc)(size);
}

void kp_vfree(const void *addr)
{
    if (!addr || !p_vfree) return;
    ((void (*)(const void *))p_vfree)((void *)addr);
}

void kp_kernel_str_free(void *p)
{
    if (p && p_kfree) ((void (*)(const void *))p_kfree)(p);
}

/* kvzalloc keeps small tables off the vmalloc area; free through kvfree. */
static void *kp_se_alloc(unsigned long size)
{
    if (p_kvzalloc) return ((void *(*)(unsigned long, u32))p_kvzalloc)(size, KP_SE_GFP);
    return kp_vmalloc(size);
}

static void kp_se_free(void *p)
{
    if (!p) return;
    if (p_kvfree) ((void (*)(const void *))p_kvfree)(p);
    else kp_vfree(p);
}

/* security_read_policy() allocates its output with vmalloc(); kvfree() picks
 * the right primitive for both vmalloc and kmalloc backed pointers. */
static void kp_se_policy_free(void *p)
{
    if (!p) return;
    if (p_kvfree) ((void (*)(const void *))p_kvfree)(p);
    else if (p_vfree) ((void (*)(const void *))p_vfree)(p);
}

int selinux_sepolicy_snapshot_busy(void)
{
    return g_snapshot_busy;
}

/* Queue one /load arriving during the snapshot; the newest wins, matching the
 * write-last semantics of the node. */
int selinux_sepolicy_defer_blob(const void *blob, size_t len)
{
    void *copy;

    if (!blob || !len || len > KP_SE_MAX_BIN) return -1;
    copy = kp_se_alloc(len);
    if (!copy) return -1;
    memcpy(copy, blob, len);
    if (g_defer_blob) kp_se_free(g_defer_blob);
    g_defer_blob = copy;
    g_defer_len = len;
    return 0;
}

/* ---- symbol resolution ---- */

unsigned long lookup_name_with_suffix(const char *base);

static void kp_se_bind(void)
{
    p_selinux_state = lookup_name_with_suffix("selinux_state");
    p_read_policy = lookup_name_with_suffix("security_read_policy");
    p_pdb_read = lookup_name_with_suffix("policydb_read");
    p_pdb_destroy = lookup_name_with_suffix("policydb_destroy");
    p_pdb_write = lookup_name_with_suffix("policydb_write");
    p_eval_conds = lookup_name_with_suffix("evaluate_cond_nodes");
    p_eval_cond_node = lookup_name_with_suffix("evaluate_cond_node");
    p_kread = lookup_name_with_suffix("copy_from_kernel_nofault");
    if (!p_kread) p_kread = lookup_name_with_suffix("probe_kernel_read");
    p_secctx_to_sid = lookup_name_with_suffix("security_secctx_to_secid");
    p_sidtab_entry = lookup_name_with_suffix("sidtab_search_entry");
    p_sidtab_search = lookup_name_with_suffix("sidtab_search");
    p_sidtab_to_sid = lookup_name_with_suffix("sidtab_context_to_sid");
    p_ctx_to_str = lookup_name_with_suffix("context_struct_to_string");
    p_compute_av = lookup_name_with_suffix("context_struct_compute_av");
    p_avtab_node_search = lookup_name_with_suffix("avtab_search_node");
    p_avtab_search = lookup_name_with_suffix("avtab_search");
    p_avtab_add = lookup_name_with_suffix("avtab_insert_nonunique");
    p_avtab_read = lookup_name_with_suffix("avtab_read");
    p_symtab_search = lookup_name_with_suffix("symtab_search");
    p_hashtab_search = lookup_name_with_suffix("hashtab_search");
    p_get_perms = lookup_name_with_suffix("security_get_permissions");
    p_ebitmap_set = lookup_name_with_suffix("ebitmap_set_bit");
    p_get_bit = lookup_name_with_suffix("ebitmap_get_bit");
    p_kfree = lookup_name_with_suffix("kfree");
    p_kvzalloc = lookup_name_with_suffix("kvzalloc");
    if (!p_kvzalloc) p_kvzalloc = lookup_name_with_suffix("__kmalloc");
    p_kvfree = lookup_name_with_suffix("kvfree");
    p_vmalloc = lookup_name_with_suffix("vmalloc");
    p_vfree = lookup_name_with_suffix("vfree");
    p_vmalloc_user = lookup_name_with_suffix("vmalloc_user");

    /* The copy engine rides on static SELinux helpers. Without
     * CONFIG_KALLSYMS_ALL they cannot be resolved, and every gate must keep
     * the stock answer instead of pretending to work. */
    if (!p_compute_av || !p_ctx_to_str || !p_symtab_search)
        logkfw("copy engine unresolved (KALLSYMS_ALL=n?), gates keep stock answers\n");
}

/* ---- serialized policy access ---- */

/* security_read_policy takes state as its first argument through 6.3 and lost
 * it in 6.4 (state became a singleton), so both shapes are dispatched. */
static int kp_se_read_policy(void **out, unsigned long *out_len)
{
    void *state = (void *)p_selinux_state;
    int rc;

    if (!p_read_policy) return -2;

    if (kver >= VERSION(6, 4, 0)) {
        rc = ((int (*)(void **, unsigned long *))p_read_policy)(out, out_len);
    } else {
        if (!state) return -3;
        rc = ((int (*)(void *, void **, unsigned long *))p_read_policy)(state, out, out_len);
    }
    if (rc) return rc;
    if (!*out || !*out_len || *out_len > KP_SE_MAX_BIN) return -4;
    return 0;
}

static int kp_ebitmap_seg(const u8 *p, u32 avail, u32 *out)
{
    u32 unit, count;
    u64 total;

    if (avail < 12) return -1;
    unit = kp_se_rd32(p);
    count = kp_se_rd32(p + 8);
    if (unit != 64) return -1;
    if (count > avail / 12) return -1;
    total = 12ull + (u64)count * 12ull;
    if (total > avail) return -1;
    *out = (u32)total;
    return 0;
}

static int kp_parse_hdr(const u8 *b, u32 blen, struct kp_bin_hdr *h)
{
    u32 slen, off, seg;

    if (blen < 24) return -1;
    if (kp_se_rd32(b) != KP_SE_MAGIC) return -2;

    slen = kp_se_rd32(b + 4);
    if (slen == 0 || slen > 64 || 8u + slen + 16u > blen) return -3;
    off = 8u + slen;

    h->vers = kp_se_rd32(b + off);
    off += 16u; /* policyvers/config/sym_num/ocon_num */

    if (kp_ebitmap_seg(b + off, blen - off, &seg)) return -4;
    off += seg;

    h->perm_off = off;
    if (kp_ebitmap_seg(b + off, blen - off, &h->perm_len)) return -5;
    off += h->perm_len;

    h->np_off = off;
    h->sym_num = kp_se_rd32(b + 8u + slen + 8u);
    if (h->sym_num == 0 || h->sym_num > 8u) return -6;
    if (off + h->sym_num * 4u > blen) return -7;
    return 0;
}

static u32 kp_pick_type(const u8 *b, const struct kp_bin_hdr *h)
{
    const u8 *p = b + h->perm_off;
    u32 count = kp_se_rd32(p + 8);
    u32 t, i;

    for (t = 1; t < 1024; t++) {
        int set = 0;

        for (i = 0; i < count; i++) {
            const u8 *e = p + 12u + i * 12u;
            u32 sb = kp_se_rd32(e);
            u64 m = kp_se_rd64(e + 4);

            if (t >= sb && t < sb + 64) {
                set = ((m >> (t - sb)) & 1ull) != 0;
                break;
            }
        }
        if (!set) return t;
    }
    return 0;
}

/* Build B': the same blob with the permissive segment replaced (empty when B
 * is non-empty, a single bit otherwise). Diffing the two parsed policydbs
 * locates permissive_map without any version assumption. */
static u8 *kp_make_bprime(const u8 *b, u32 blen, const struct kp_bin_hdr *h, u32 type, int empty, u32 *out_len)
{
    u32 seg = empty ? 12u : 24u;
    u32 tail_off = h->perm_off + h->perm_len;
    u32 newlen, tail;
    u8 *nb;

    if (h->perm_len == 0 || tail_off > blen) return 0;
    tail = blen - tail_off;
    newlen = h->perm_off + seg + tail;

    nb = kp_se_alloc(newlen);
    if (!nb) return 0;

    memcpy(nb, b, h->perm_off);
    kp_se_wr32(nb + h->perm_off, 64);
    if (empty) {
        kp_se_wr32(nb + h->perm_off + 4, 0);
        kp_se_wr32(nb + h->perm_off + 8, 0);
    } else {
        kp_se_wr32(nb + h->perm_off + 4, (type + 63u) & ~63u);
        kp_se_wr32(nb + h->perm_off + 8, 1u);
        kp_se_wr32(nb + h->perm_off + 12, type & ~63u);
        kp_se_wr64(nb + h->perm_off + 16, 1ull << (type & 63u));
    }
    if (tail) memcpy(nb + h->perm_off + seg, b + tail_off, tail);

    *out_len = newlen;
    return nb;
}

/* One policydb_read of @bin into @out (2048B snapshot); @scratch is destroyed
 * through the kernel destructor so the inner tables do not leak. */
static int kp_pdb_read_copy(const u8 *bin, u32 blen, u8 *out, u8 *scratch)
{
    u8 pf[16];
    int rc;

    if (!p_pdb_read) return -1;

    memset(scratch, 0, KP_SE_PDB_BUF);
    kp_se_wr64(pf, (u64)(unsigned long)bin);
    kp_se_wr64(pf + 8, blen);

    rc = ((int (*)(void *, void *))p_pdb_read)(scratch, pf);
    if (rc) return rc;

    memcpy(out, scratch, KP_SE_PDB_BUF);
    if (p_pdb_destroy) ((void (*)(void *))p_pdb_destroy)(scratch);
    return 0;
}

/* permissive_map locator: parse the two blobs and find the adjacent 8-byte
 * pair that changed from a kernel pointer to NULL (ebitmap node) with a zero
 * high 32-bit word at +8 (ebitmap highbit). Exactly one hit is trusted. */
static int kp_probe_perm(const u8 *b, u32 blen, const u8 *bp, u32 bplen, u32 *off_out)
{
    u8 *m1 = 0, *m3 = 0, *c1 = 0, *c3 = 0;
    u32 hits = 0, hit_off = 0, off;
    int rc = -1;

    m1 = kp_se_alloc(KP_SE_PDB_BUF);
    m3 = kp_se_alloc(KP_SE_PDB_BUF);
    c1 = kp_se_alloc(KP_SE_PDB_BUF);
    c3 = kp_se_alloc(KP_SE_PDB_BUF);
    if (!m1 || !m3 || !c1 || !c3) goto out;

    rc = kp_pdb_read_copy(b, blen, c1, m1);
    if (rc) goto out;
    rc = kp_pdb_read_copy(bp, bplen, c3, m3);
    if (rc) goto out;

    for (off = 0; off + 16u <= KP_SE_PDB_BUF; off += 8u) {
        u64 n1 = kp_se_rd64(c1 + off), n3 = kp_se_rd64(c3 + off);
        u64 h1 = kp_se_rd64(c1 + off + 8), h3 = kp_se_rd64(c3 + off + 8);
        u64 node, hb;

        if (n1 == n3 || h1 == h3) continue;
        if (n1 && n3) continue;
        node = n1 ? n1 : n3;
        if ((node >> 48) != 0xffffull) continue;
        hb = h1 ? h1 : h3;
        if ((hb >> 32) != 0) continue;

        hits++;
        hit_off = off;
    }

    L.probe_hits = hits;
    if (hits != 1) { rc = -1; goto out; }
    *off_out = hit_off;
    rc = 0;
out:
    kp_se_free(m1); kp_se_free(m3);
    kp_se_free(c1); kp_se_free(c3);
    return rc;
}

/* policydb tail is fixed: policycaps(16) -> permissive_map(16) -> len ->
 * policyvers (neveraudit_map inserts another 16 bytes on >= 6.17), so
 * x + perm + gap must hold len and +8 must hold the blob's policy version. */
static int kp_anchor(const u8 *p, u32 vers, u32 *gap_out, u64 *len_out)
{
    u64 node = kp_se_rd64(p);
    u32 hb = kp_se_rd32(p + 8);
    u32 gap;

    for (gap = 16u; gap <= 32u; gap += 16u) {
        u64 len = kp_se_rd64(p + gap);
        u32 pv = kp_se_rd32(p + gap + 8u);

        if (pv != vers) continue;
        if (len < (1ull << 16) || len > (u64)KP_SE_MAX_BIN) continue;
        if (node == 0) {
            if (hb != 0) continue;
        } else if ((node >> 48) != 0xffffull || hb == 0) {
            continue;
        }
        *gap_out = gap;
        *len_out = len;
        return 1;
    }
    return 0;
}

static void *kp_scan_pdb(void *base, u32 range, u32 blen, u32 *off_out, u32 *gap_out)
{
    u32 off, n = 0, n_blen = 0, off_b = 0, gap_b = 0, off_o = 0, gap_o = 0;
    u8 tmp[48];

    for (off = 0; off + 8u <= range; off += 8u) {
        u32 gap;
        u64 len;

        if (kp_se_kread(tmp, (u8 *)base + off + L.perm, sizeof(tmp))) continue;
        if (!kp_anchor(tmp, L.vers, &gap, &len)) continue;

        n++;
        off_o = off;
        gap_o = gap;
        if (blen && len == (u64)blen) {
            n_blen++;
            off_b = off;
            gap_b = gap;
        }
    }

    if (n_blen == 1) {
        *off_out = off_b;
        *gap_out = gap_b;
        return (u8 *)base + off_b;
    }
    if (!n_blen && n == 1) {
        *off_out = off_o;
        *gap_out = gap_o;
        return (u8 *)base + off_o;
    }
    return 0;
}

static int kp_locate(void)
{
    void *state = (void *)p_selinux_state;
    u32 i;

    if (!state) return -1;

    for (i = 0; i < 32; i++) {
        u64 v;
        u32 off = 0, gap = 0;
        void *pdb;

        if (kp_se_kread(&v, (u8 *)state + i * 8u, 8)) break;
        if ((v >> 48) != 0xffffull || v == 0xffffffffffffffffull) continue;

        pdb = kp_scan_pdb((void *)(unsigned long)v, 2048u, L.bin_len, &off, &gap);
        if (!pdb) continue;

        L.slot = i;
        L.pdb_off = off;
        L.container = (void *)(unsigned long)v;
        L.pdb = pdb;
        L.lenoff = L.perm + gap;

        /* 5.10+ wraps the policydb in struct selinux_policy { sidtab *; policydb };
         * older trees embed the sidtab at the container start. */
        if (L.pdb_off == sizeof(void *)) {
            u64 sp = 0;

            if (kp_se_kread(&sp, L.container, 8)) return -3;
            if ((sp >> 48) != 0xffffull) return -4;
            L.sidtab = (void *)(unsigned long)sp;
        } else {
            L.sidtab = L.container;
        }
        return 0;
    }
    return -2;
}

static int kp_ctx_type(const char *s, u32 *type_out)
{
    u32 sid = 0, type = 0;
    u64 cptr = 0;
    int rc;

    if (!p_secctx_to_sid || !L.sidtab) return -1;

    rc = ((int (*)(const char *, u32, u32 *))p_secctx_to_sid)(s, (u32)strlen(s), &sid);
    if (rc) return rc;
    if (!sid) return -2;

    if (p_sidtab_entry) {
        u64 entry = ((u64 (*)(void *, u32))p_sidtab_entry)(L.sidtab, sid);
        /* u32 hash joined sidtab_entry at 5.8: {sid, context} before it, so
         * the type sits at +12 on 5.6/5.7 and +16 from 5.8 on. */
        u32 type_off = (kver >= VERSION(5, 8, 0)) ? 16u : 12u;

        if (!entry || !kp_se_kptr_ok(entry) ||
            kp_se_kread(&type, (void *)(unsigned long)(entry + type_off), 4))
            return -3;
        cptr = entry + (u64)(type_off - 8u);
    } else if (p_sidtab_search) {
        cptr = ((u64 (*)(void *, u32))p_sidtab_search)(L.sidtab, sid);
        if (!cptr || !kp_se_kptr_ok(cptr) ||
            kp_se_kread(&type, (void *)(unsigned long)cptr + 8u, 4))
            return -4;
    } else {
        return -5;
    }
    if (!type) return -6;

    *type_out = type;
    return 0;
}

/* ---- layout derivation ---- */

/* Fallback: avtab_alloc guarantees nslot is a power of two with mask = nslot-1;
 * adding a kernel htable pointer and a sane nel makes the signature unique. */
static int kp_scan_avtab(const u8 *copy)
{
    u32 off;

    for (off = 8u; off + 24u <= KP_SE_PDB_BUF && off < 1024u; off += 8u) {
        u64 ht = kp_se_rd64(copy + off);
        u32 nel = kp_se_rd32(copy + off + 8u);
        u32 nslot = kp_se_rd32(copy + off + 12u);
        u32 mask = kp_se_rd32(copy + off + 16u);

        if ((ht >> 48) != 0xffffull || ht == 0xffffffffffffffffull) continue;
        if (nel == 0 || nel > (1u << 22)) continue;
        if (nslot < 8u || nslot > (1u << 24) || (nslot & (nslot - 1u))) continue;
        if (mask != nslot - 1u) continue;

        L.avtab_off = off;
        L.avtab_nel = nel;
        return 0;
    }
    return -1;
}

/* symtab[0] sits 96 bytes (8 value tables + 4 val_to_struct pointers) before
 * te_avtab; the stride is the hashtab shape: 16 with a table pointer (<= 5.7),
 * 24 with the hashtab embedded (>= 5.8). A candidate only wins when every
 * symtab looks like {NULL or kernel pointer, sane nprim} AND a non-NULL table
 * has a power-of-two bucket count -- the weaker check accepted the wrong grid
 * on 6.1 and every later type lookup walked a bogus hashtab. */
static int kp_symtab_from_avtab(const u8 *copy)
{
    static const u32 stride_old[] = { 16u, 24u, 32u, 40u, 48u };
    static const u32 stride_new[] = { 24u, 16u, 32u, 40u, 48u };
    const u32 *strides = (kver >= VERSION(5, 8, 0)) ? stride_new : stride_old;
    u32 si;

    for (si = 0; si < 5u; si++) {
        u32 stride = strides[si];
        u32 need = 96u + L.sym_num * stride;
        u32 base;
        u32 i;
        int ok = 1;

        if (L.avtab_off < need) continue;
        base = L.avtab_off - need;

        for (i = 0; i < L.sym_num; i++) {
            const u8 *sym = copy + base + i * stride;
            u32 nprim = kp_se_rd32(sym + stride - 8u);
            u64 first = kp_se_rd64(sym);
            u32 size;
            u64 htbl;

            if (nprim > 0x100000u) { ok = 0; break; }

            if (stride == 16u) {
                /* <= 5.7: symtab.table is a pointer to struct hashtab. The
                 * pointed-to count is not read here: a wrong candidate grid
                 * would dereference a garbage pointer, and the header fields
                 * already decide the shape. */
                if (first && (first >> 48) != 0xffffull) { ok = 0; break; }
                if (first == 0xffffffffffffffffull) { ok = 0; break; }
                continue;
            }

            /* >= 5.8: hashtab is embedded, {htable, size, ...}. */
            htbl = first;
            size = kp_se_rd32(sym + 8u);
            if (htbl && (htbl >> 48) != 0xffffull) { ok = 0; break; }
            if (htbl == 0xffffffffffffffffull) { ok = 0; break; }
            if (!htbl) continue;
            if (!size || size > (1u << 20) || (size & (size - 1u))) { ok = 0; break; }
        }
        if (!ok) continue;

        L.symtab_off = base;
        L.symtab_stride = stride;
        return 0;
    }
    return -1;
}

/* Derive the layout on an already parsed copy: the avtab is located by its
 * alloc invariants and symtab[0] is derived from it. Pure reads; a miss leaves
 * the offsets zero so every type lookup fails closed. */
static int kp_derive_layout(const u8 *copy)
{
    int rc;

    if (!L.avtab_off) {
        rc = kp_scan_avtab(copy);
        if (rc) {
            logkfw("selinux_hide: avtab scan miss\n");
            return rc;
        }
        logkfi("selinux_hide: avtab by scan off=%u nel=%u\n", L.avtab_off, L.avtab_nel);
    }

    if (L.symtab_off && L.symtab_stride) return 0;

    rc = kp_symtab_from_avtab(copy);
    if (rc) {
        logkfw("selinux_hide: layout derive miss rc=%d avtab_off=%u\n", rc, L.avtab_off);
        return rc;
    }
    logkfi("selinux_hide: layout symoff=%u stride=%u avtab=%u nel=%u\n", L.symtab_off, L.symtab_stride,
           L.avtab_off, L.avtab_nel);
    return 0;
}

static int kp_calibrate(void)
{
    void *b = 0;
    unsigned long blen = 0;
    u8 *bp = 0;
    u32 bplen = 0, perm = 0, type = 0;
    struct kp_bin_hdr h;
    int rc;

    memset(&L, 0, sizeof(L));
    L.kver_major = kver >> 16;
    L.kver_minor = (kver >> 8) & 0xff;

    rc = kp_se_read_policy(&b, &blen);
    if (rc) {
        logkfw("selinux_hide: read policy rc=%d\n", rc);
        return rc;
    }
    L.bin_len = (u32)blen;

    rc = kp_parse_hdr((u8 *)b, (u32)blen, &h);
    if (rc) {
        logkfw("selinux_hide: policy header rc=%d\n", rc);
        kp_se_policy_free(b);
        return rc;
    }
    L.vers = h.vers;
    L.sym_num = h.sym_num;

    type = kp_pick_type((u8 *)b, &h);
    if (!type) {
        kp_se_policy_free(b);
        return -5;
    }

    bp = kp_make_bprime((u8 *)b, (u32)blen, &h, type, h.perm_len != 12u, &bplen);
    if (!bp) {
        kp_se_policy_free(b);
        return -6;
    }

    rc = kp_probe_perm((u8 *)b, (u32)blen, bp, bplen, &perm);
    kp_se_free(bp);
    if (rc) {
        kp_se_policy_free(b);
        logkfw("selinux_hide: permissive probe rc=%d hits=%u\n", rc, L.probe_hits);
        return -7;
    }
    L.perm = perm;

    rc = kp_locate();
    if (rc) {
        kp_se_policy_free(b);
        logkfw("selinux_hide: policydb locate rc=%d\n", rc);
        return rc;
    }

    /* Keep the serialized policy for the copy build: a second
     * security_read_policy() would re-serialize live and, if the live
     * policydb is transiently inconsistent, walk a broken symbol table. */
    g_calib_blob = b;
    L.ok = 1;
    return 0;
}

/* ---- copy primitives ---- */

static void *kp_sym_search(void *sym, const char *name)
{
    /* A bad table pointer would dereference NULL+offset inside the kernel. */
    if (!sym || ((unsigned long)sym >> 48) != 0xffffull) return 0;
    if (p_symtab_search)
        return (void *)((unsigned long (*)(void *, const char *))p_symtab_search)(sym, name);
    if (p_hashtab_search) {
        u64 tbl = 0;

        if (kp_se_kread(&tbl, sym, 8) || !kp_se_kptr_ok(tbl)) return 0;
        return (void *)((unsigned long (*)(void *, const void *))p_hashtab_search)((void *)(unsigned long)tbl,
                                                                                   name);
    }
    return 0;
}

static int kp_type_val_at(void *pdb, const char *name, u32 *out)
{
    void *sym = (u8 *)pdb + L.symtab_off + KP_SE_SYM_TYPES * L.symtab_stride;
    void *d;

    if (!L.symtab_off || !L.symtab_stride) return -1;
    d = kp_sym_search(sym, name);
    if (!d || ((unsigned long)d >> 48) != 0xffffull) return -2;
    if (kp_se_kread(out, d, 4)) return -3;
    if (*out == 0 || *out > 0xffffu) return -4;
    return 0;
}

static int kp_class_val_at(void *pdb, const char *name, u32 *out)
{
    void *sym = (u8 *)pdb + L.symtab_off + KP_SE_SYM_CLASSES * L.symtab_stride;
    void *d;

    if (!L.symtab_off || !L.symtab_stride) return -1;
    d = kp_sym_search(sym, name);
    if (!d || ((unsigned long)d >> 48) != 0xffffull) return -2;
    if (kp_se_kread(out, d, 4)) return -3;
    if (*out == 0 || *out > 0xffffu) return -4;
    return 0;
}

/* Class numbers are looked up in the copy: a class a manager added is not in
 * the factory copy and must answer exactly like "unknown class" does. */
int selinux_sepolicy_class_of(const char *name, u16 *out)
{
    u32 v = 0;

    if (kp_class_val_at(L.copy, name, &v)) return -ENOENT;
    *out = (u16)v;
    return 0;
}

static u32 kp_sym_nprim(const u8 *pdb, u32 idx)
{
    u32 off = L.symtab_off + idx * L.symtab_stride + L.symtab_stride - 8u;

    if (off + 4u > KP_SE_PDB_BUF) return 0;
    return kp_se_rd32(pdb + off);
}

/* security_get_permissions() hands back one kstrdup'ed name per permission in
 * value order, so index i is bit i; the array and every string must be freed. */
static void kp_free_perms(char **perms, u32 n)
{
    u32 i;

    if (!perms || !p_kfree) return;
    for (i = 0; i < n && i < 256u; i++) {
        u64 p = 0;

        if (kp_se_kread(&p, (u8 *)perms + i * 8u, 8)) break;
        if (p && (p >> 48) == 0xffffull) ((void (*)(const void *))p_kfree)((void *)(unsigned long)p);
    }
    ((void (*)(const void *))p_kfree)(perms);
}

static int kp_perm_mask_shared(const char *cls, const char **want, u32 nwant, u32 *out)
{
    void *first = (kver >= VERSION(5, 10, 0)) ? L.container : (void *)p_selinux_state;
    char **perms = 0;
    u32 n = 0, i, mask = 0;
    int rc;

    if (!p_get_perms) return -1;

    rc = ((int (*)(void *, char *, char ***, u32 *))p_get_perms)(first, (char *)cls, &perms, &n);
    if (rc || !perms) return -2;

    if (!nwant) {
        mask = (n >= 32u) ? 0xffffffffu : ((1u << n) - 1u);
    } else {
        for (i = 0; i < n && i < 32u; i++) {
            u64 nm = 0;
            char nb[64];
            u32 k;

            if (kp_se_kread(&nm, (u8 *)perms + i * 8u, 8) || !nm) continue;
            memset(nb, 0, sizeof(nb));
            if (kp_se_kread(nb, (void *)(unsigned long)nm, sizeof(nb) - 1)) continue;
            for (k = 0; k < nwant; k++) {
                if (want[k] && kp_se_str_eq(nb, want[k])) mask |= 1u << i;
            }
        }
    }
    kp_free_perms(perms, n);

    if (!mask) return -3;
    *out = mask;
    return 0;
}

static int kp_add_allow_at(void *pdb, u32 src, u32 tgt, u32 cls, u32 bits)
{
    void *avtab = (u8 *)pdb + L.avtab_off;
    u8 key[8];
    u8 dat[8];
    void *node;

    key[0] = (u8)src; key[1] = (u8)(src >> 8);
    key[2] = (u8)tgt; key[3] = (u8)(tgt >> 8);
    key[4] = (u8)cls; key[5] = (u8)(cls >> 8);
    key[6] = 0x01; key[7] = 0x00; /* AVTAB_ALLOWED */
    memset(dat, 0, sizeof(dat));
    kp_se_wr32(dat, bits);

    if (p_avtab_node_search) {
        /* node + 8 is datum.u.data from 4.19 through 6.18. */
        node = (void *)((unsigned long (*)(void *, void *))p_avtab_node_search)(avtab, key);
        if (node && ((unsigned long)node >> 48) == 0xffffull) {
            volatile u32 *p32 = (volatile u32 *)((u8 *)node + 8u);

            *p32 |= bits;
            return 0;
        }
    } else if (p_avtab_search) {
        void *r = (void *)((unsigned long (*)(void *, void *))p_avtab_search)(avtab, key);

        if (r && ((unsigned long)r >> 48) == 0xffffull) {
            u8 k[8];

            if (!kp_se_kread(k, (u8 *)r - 8u, 8) && kp_se_eq(k, key, 8)) {
                *(volatile u32 *)r |= bits;
                return 0;
            }
            if (!kp_se_kread(k, r, 8) && kp_se_eq(k, key, 8)) {
                *(volatile u32 *)((u8 *)r + 8u) |= bits;
                return 0;
            }
        }
    }
    if (!p_avtab_add) return -1;
    /* avtab_insert_nonunique returns a node pointer; only NULL means failure. */
    return ((void *(*)(void *, void *, void *))p_avtab_add)(avtab, key, dat) ? 0 : -1;
}

static int kp_clear_allow_at(void *pdb, u32 src, u32 tgt, u32 cls, u32 bits)
{
    void *avtab = (u8 *)pdb + L.avtab_off;
    u8 key[8];
    void *node;

    key[0] = (u8)src; key[1] = (u8)(src >> 8);
    key[2] = (u8)tgt; key[3] = (u8)(tgt >> 8);
    key[4] = (u8)cls; key[5] = (u8)(cls >> 8);
    key[6] = 0x01; key[7] = 0x00;

    if (p_avtab_node_search) {
        node = (void *)((unsigned long (*)(void *, void *))p_avtab_node_search)(avtab, key);
        if (node && ((unsigned long)node >> 48) == 0xffffull) {
            volatile u32 *p32 = (volatile u32 *)((u8 *)node + 8u);

            *p32 &= ~bits;
        }
        return 0;
    }
    if (p_avtab_search) {
        void *r = (void *)((unsigned long (*)(void *, void *))p_avtab_search)(avtab, key);

        if (r && ((unsigned long)r >> 48) == 0xffffull) {
            u8 k[8];

            if (!kp_se_kread(k, (u8 *)r - 8u, 8) && kp_se_eq(k, key, 8)) {
                *(volatile u32 *)r &= ~bits;
                return 0;
            }
            if (!kp_se_kread(k, r, 8) && kp_se_eq(k, key, 8)) {
                *(volatile u32 *)((u8 *)r + 8u) &= ~bits;
                return 0;
            }
        }
    }
    return 0;
}

/* Attribute types of the copy (datum.attribute at +9 is the reliable marker;
 * value 0 means unset). */
static u32 kp_copy_attrs(void *pdb, u32 *out, u32 cap)
{
    u64 sym = (u64)(unsigned long)pdb + L.symtab_off + KP_SE_SYM_TYPES * L.symtab_stride;
    u64 tbl = 0, ht = 0, node = 0, datum = 0, next = 0;
    u32 size = 0, i, cnt = 0, guard;
    u8 td[8];

    if (!L.symtab_stride) return 0;

    if (L.symtab_stride == 16u) {
        if (kp_se_kread(&tbl, (void *)(unsigned long)sym, 8) || !kp_se_kptr_ok(tbl)) return 0;
        if (kp_se_kread(&ht, (void *)(unsigned long)tbl, 8) ||
            kp_se_kread(&size, (u8 *)(unsigned long)tbl + 8u, 4))
            return 0;
    } else {
        if (kp_se_kread(&ht, (void *)(unsigned long)sym, 8) ||
            kp_se_kread(&size, (u8 *)(unsigned long)sym + 8u, 4))
            return 0;
    }
    if (!kp_se_kptr_ok(ht) || size == 0 || size > (1u << 20)) return 0;

    for (i = 0; i < size; i++) {
        if (kp_se_kread(&node, (u8 *)(unsigned long)ht + (u64)i * 8u, 8)) return 0;
        guard = 0;
        while (node && kp_se_kptr_ok(node) && ++guard < 64u) {
            if (kp_se_kread(&datum, (u8 *)(unsigned long)node + 8u, 8) || !kp_se_kptr_ok(datum) ||
                kp_se_kread(td, (void *)(unsigned long)datum, 8))
                return 0;
            if (td[4] > 1u || td[5] > 1u) return 0; /* not type_datum{value,bounds,primary,attribute} */
            if (td[5] == 1u && cnt < cap) out[cnt++] = kp_se_rd32(td);
            if (kp_se_kread(&next, (u8 *)(unsigned long)node + 16u, 8)) return 0;
            node = next;
        }
        if (guard >= 64u) return 0;
    }
    return cnt;
}

/* Domain the copy grants: the one tasks actually carry, su. An absorbed
 * manager blob may also define magisk, but no task runs there (the secctx gate
 * resolves those names to the su sid), so stamping magisk would leave every
 * u:r:su:s0 query -- servicemanager's caller checks among them -- on the
 * factory answer. magisk is only a fallback when the copy has no su type. */
static u32 kp_stamp_domain(void *pdb)
{
    u32 t = 0;

    if (pdb) {
        if (kp_type_val_at(pdb, "su", &t)) t = 0;
        if (!t && kp_type_val_at(pdb, "magisk", &t)) t = 0;
    }
    return t ? t : L.su_type;
}

/* Grant the stamp domain every class/permission on every attribute (the LKM
 * applies the same superset); falls back to per-type when the attribute walk
 * cannot be trusted. */
static int kp_stamp_rules(void *pdb)
{
    u32 comp_type = kp_stamp_domain(pdb);
    u32 ncls, ntyp, t;
    u32 attrs[512];
    u32 n, c, i;

    if (!comp_type) return -1;
    if (!p_avtab_add && !p_avtab_node_search) return -1;

    ncls = kp_sym_nprim(pdb, KP_SE_SYM_CLASSES);
    ntyp = kp_sym_nprim(pdb, KP_SE_SYM_TYPES);
    if (ncls > 512u) ncls = 512u;
    if (ntyp > 4096u) ntyp = 4096u;

    n = kp_copy_attrs(pdb, attrs, 512u);
    if (n && n < 512u) {
        for (c = 1; c <= ncls; c++)
            for (i = 0; i < n; i++) kp_add_allow_at(pdb, comp_type, attrs[i], c, 0xffffffffu);
    } else {
        for (c = 1; c <= ncls; c++)
            for (t = 1; t <= ntyp; t++) kp_add_allow_at(pdb, comp_type, t, c, 0xffffffffu);
    }
    return 0;
}

/* Inbound half: the rules KernelSU writes for its own domain. Permission bits
 * are resolved from the copy's own class tables (perm_datum->value is bit + 1),
 * so the result follows whatever classmap the policy was built with. Names are
 * passed as literals and collected on the stack: kpimg carries no relocation
 * table, so a static pointer array would still hold link-time addresses after
 * loading. The constants are the fallback for a class the copy cannot parse.
 * All of this runs at snapshot/absorb time, never on a denial. */
#define KP_P_READ      (1u << 1)
#define KP_P_WRITE     (1u << 2)
#define KP_P_SIGKILL   (1u << 3)
#define KP_P_GETATTR   (1u << 4)
#define KP_P_GETOPT    (1u << 15)
#define KP_P_OPEN      (1u << 18)
#define KP_P_CONNECTTO (1u << 21)
#define KP_P_SIGCHLD   (1u << 2)
#define KP_P_GETPGID   (1u << 11)
#define KP_P_FD_USE    (1u << 0)
#define KP_P_EXECUTE   (1u << 14)
#define KP_P_MAP       (1u << 10)

/* class_datum: value(4), pad(4), comkey(8), comdatum(8), permissions.
 * common_datum: value(4), pad(4), permissions. Both hold on 4.19..6.12. */
#define KP_CD_COM_OFF 16u
#define KP_CD_PERM_OFF 24u
#define KP_COMMON_PERM_OFF 8u

static int kp_perm_bit_at(void *sym, const char *name, u32 *bit)
{
    void *d = kp_sym_search(sym, name);
    u32 v = 0;

    if (!d || ((unsigned long)d >> 48) != 0xffffull) return -1;
    if (kp_se_kread(&v, d, 4) || !v || v > 32u) return -2;
    *bit = v - 1u;
    return 0;
}

/* Resolve a permission set by name from the copy. Returns 0 only when every
 * requested name was found, so a partial answer never masks a missing rule. */
static int kp_perm_mask_copy(void *pdb, const char *cls, const char **names, u32 n, u32 *out)
{
    void *sym = (u8 *)pdb + L.symtab_off + KP_SE_SYM_CLASSES * L.symtab_stride;
    void *cd, *com = 0;
    u32 bits = 0, bit, i, found = 0;

    if (!L.symtab_off || !L.symtab_stride || !n) return -1;
    cd = kp_sym_search(sym, cls);
    if (!cd || ((unsigned long)cd >> 48) != 0xffffull) return -2;

    /* A name may live in the class table or in the common prefix; both store
     * the final bit position in perm_datum, so lookup order does not matter. */
    if (kp_se_kread(&com, (u8 *)cd + KP_CD_COM_OFF, 8) || ((unsigned long)com >> 48) != 0xffffull)
        com = 0;
    for (i = 0; i < n; i++) {
        if (!kp_perm_bit_at((u8 *)cd + KP_CD_PERM_OFF, names[i], &bit)) {
            bits |= 1u << bit;
            found++;
            continue;
        }
        if (com && !kp_perm_bit_at((u8 *)com + KP_COMMON_PERM_OFF, names[i], &bit)) {
            bits |= 1u << bit;
            found++;
        }
    }

    if (found != n) return -3;
    *out = bits;
    return 0;
}

static void kp_stamp_add(void *pdb, u32 src, u32 tgt, const char *cls, u32 fallback,
                         const char *p0, const char *p1, const char *p2, const char *p3, const char *p4)
{
    const char *names[5];
    u32 cv = 0, bits = 0, n = 0, i;

    if (!src || !tgt) return;
    if (kp_class_val_at(pdb, cls, &cv) || !cv) return;

    names[0] = p0; names[1] = p1; names[2] = p2; names[3] = p3; names[4] = p4;
    for (i = 0; i < 5u && names[i]; i++) n++;

    if (!n) {
        kp_add_allow_at(pdb, src, tgt, cv, fallback);
        return;
    }
    if (kp_perm_mask_copy(pdb, cls, names, n, &bits)) {
        bits = fallback;
        logkfw("selinux_hide: stamp %s mask fallback\n", cls);
    } else if (bits != fallback) {
        logkfw("selinux_hide: stamp %s bits=%x fallback=%x\n", cls, bits, fallback);
    }
    if (bits) kp_add_allow_at(pdb, src, tgt, cv, bits);
}

/* init -> su keeps the blanket grant: it is the caller of every bootstrap step
 * and has no finer rule to copy. */
static void kp_stamp_all_classes(void *pdb, u32 src, u32 tgt)
{
    u32 ncls = kp_sym_nprim(pdb, KP_SE_SYM_CLASSES);
    u32 c;

    if (ncls > 512u) ncls = 512u;
    for (c = 1; c <= ncls; c++) kp_add_allow_at(pdb, src, tgt, c, 0xffffffffu);
}

static void kp_stamp_inbound(void *pdb, u32 comp_type)
{
    u32 search = (kver >= VERSION(5, 10, 0)) ? (1u << 28) : (1u << 23);
    u32 dom = 0, t = 0;

    if (!selinux_decision_ready() || !comp_type) return;
    if (kp_type_val_at(pdb, "domain", &dom) || !dom) return;

    /* Any domain may hand su an fd, a fifo, a socket, a memfd or a binder
     * object, and may reap its children. */
    kp_stamp_add(pdb, dom, comp_type, "process", KP_P_SIGCHLD, "sigchld", 0, 0, 0, 0);
    kp_stamp_add(pdb, dom, comp_type, "fd", KP_P_FD_USE, "use", 0, 0, 0, 0);
    kp_stamp_add(pdb, dom, comp_type, "fifo_file",
                 KP_P_READ | KP_P_WRITE | KP_P_OPEN | KP_P_GETATTR,
                 "read", "write", "open", "getattr", 0);
    kp_stamp_add(pdb, dom, comp_type, "unix_stream_socket",
                 KP_P_READ | KP_P_WRITE | KP_P_CONNECTTO | KP_P_GETOPT | KP_P_GETATTR,
                 "read", "write", "connectto", "getopt", "getattr");
    kp_stamp_add(pdb, dom, comp_type, "memfd_file",
                 KP_P_EXECUTE | KP_P_MAP | KP_P_READ | KP_P_WRITE | KP_P_GETATTR,
                 "execute", "map", "read", "write", "getattr");
    kp_stamp_add(pdb, dom, comp_type, "binder", 0xffffffffu, 0, 0, 0, 0, 0);

    if (!kp_type_val_at(pdb, "init", &t) && t) kp_stamp_all_classes(pdb, t, comp_type);

    /* suRights: servicemanager lists su's files and reads its label. */
    t = 0;
    if (!kp_type_val_at(pdb, "servicemanager", &t) && t) {
        kp_stamp_add(pdb, t, comp_type, "dir", search | KP_P_READ, "search", "read", 0, 0, 0);
        kp_stamp_add(pdb, t, comp_type, "file", KP_P_OPEN | KP_P_READ, "open", "read", 0, 0, 0);
        kp_stamp_add(pdb, t, comp_type, "process", KP_P_GETATTR, "getattr", 0, 0, 0, 0);
    }

    /* allowLog */
    t = 0;
    if (!kp_type_val_at(pdb, "logd", &t) && t) {
        kp_stamp_add(pdb, t, comp_type, "dir", search, "search", 0, 0, 0, 0);
        kp_stamp_add(pdb, t, comp_type, "file", KP_P_OPEN | KP_P_READ | KP_P_GETATTR,
                     "open", "read", "getattr", 0, 0);
    }

    /* bootctl */
    t = 0;
    if (!kp_type_val_at(pdb, "hwservicemanager", &t) && t) {
        kp_stamp_add(pdb, t, comp_type, "dir", search, "search", 0, 0, 0, 0);
        kp_stamp_add(pdb, t, comp_type, "file", KP_P_OPEN | KP_P_READ, "open", "read", 0, 0, 0);
        kp_stamp_add(pdb, t, comp_type, "process", KP_P_GETATTR, "getattr", 0, 0, 0, 0);
    }

    /* system_server may only inspect and kill it. */
    t = 0;
    if (!kp_type_val_at(pdb, "system_server", &t) && t)
        kp_stamp_add(pdb, t, comp_type, "process", KP_P_GETPGID | KP_P_SIGKILL,
                     "getpgid", "sigkill", 0, 0, 0);
}

static void kp_set_permissive(void *pdb, u32 type)
{
    if (!p_ebitmap_set || !L.perm || !type) return;
    ((int (*)(void *, unsigned long, int))p_ebitmap_set)((u8 *)pdb + L.perm, (unsigned long)type, 1);
}

/* 4.19-5.6 keep the singular evaluate_cond_node(p, node); the plural version
 * (and the cond_list array) arrived at 5.7. The linked-list walk below is
 * shaped for those trees, so every offset is self-checked against the
 * calibrated layout before use and a mismatch just leaves the copy's boolean
 * state as policydb_read() produced it. */
static void kp_eval_conds_419(void *pdb)
{
    void *cur = 0, *head = 0;
    u32 n = 0;

    if (!p_eval_cond_node || L.symtab_stride != 16u || !L.lenoff || L.lenoff < 136u) return;
    if (L.perm != L.lenoff - 16u || L.avtab_off != L.lenoff - 232u) return;
    if (kp_se_kread(&head, (u8 *)pdb + L.lenoff - 136u, 8)) return;
    if (head && !kp_se_kptr_ok((u64)(unsigned long)head)) return;

    for (cur = head; cur; ) {
        void *expr = 0, *next = 0;
        int rc, st = 0;

        if (++n > 65536u) return;
        if (kp_se_kread(&expr, (u8 *)cur + 8u, 8) || !expr ||
            !kp_se_kptr_ok((u64)(unsigned long)expr))
            return;
        rc = ((int (*)(void *, void *))p_eval_cond_node)(pdb, cur);
        if (rc || kp_se_kread(&st, cur, 4) || (st != 0 && st != 1)) return;
        if (kp_se_kread(&next, (u8 *)cur + 32u, 8)) return;
        if (next && !kp_se_kptr_ok((u64)(unsigned long)next)) return;
        cur = next;
    }
}

void se_retire_copy(void *fresh)
{
    void *old = L.copy;

    L.copy = fresh;
    if (g_copy_prev && p_pdb_destroy) ((void (*)(void *))p_pdb_destroy)(g_copy_prev);
    kp_se_free(g_copy_prev);
    g_copy_prev = old;
}

/* Serialized image of the copy taken before stamping: exactly the factory
 * policy plus whatever the absorbed blobs carried, which is what a manager
 * reads back and chains onto. vmalloc_user keeps it migratable-free and
 * kfree-able. Published with one retired generation for readers in flight. */
static void kp_mirror_capture(void *pdb)
{
    u64 sz, left = 0;
    u8 pf[16];
    void *nd;
    long wrc;

    g_rp_mirror_len = 0;
    if (!pdb || !p_pdb_write || !p_vmalloc_user || !p_vfree) return;

    sz = (u64)L.bin_len * 2u + (1u << 20);
    nd = (void *)((void *(*)(u64))p_vmalloc_user)(sz);
    if (!nd) return;
    kp_se_wr64(pf, (u64)(unsigned long)nd);
    kp_se_wr64(pf + 8, sz);
    wrc = ((long (*)(void *, void *))p_pdb_write)(pdb, pf);
    if (wrc) {
        ((void (*)(void *))p_vfree)(nd);
        logkfw("selinux_hide: mirror capture rc=%ld\n", wrc);
        return;
    }
    if (kp_se_kread(&left, pf + 8, 8) || !left || left > sz) {
        ((void (*)(void *))p_vfree)(nd);
        return;
    }
    /* Readers copy the mirror without a lock, so keep one retired generation:
     * a pointer taken before a swap stays valid across the next one. */
    if (g_rp_mirror_prev) ((void (*)(void *))p_vfree)(g_rp_mirror_prev);
    g_rp_mirror_prev = g_rp_mirror;
    g_rp_mirror = nd;
    g_rp_mirror_len = (u32)(sz - left);
    logkfi("selinux_hide: mirror captured len=%u\n", g_rp_mirror_len);
}

/* One copy build: parse the blob, stamp the engine rules, publish. */
static int kp_copy_build(const void *blob, size_t blen)
{
    u8 *buf;
    u8 pf[16];
    u32 comp_type;
    int rc;

    buf = kp_se_alloc(KP_SE_PDB_BUF);
    if (!buf) return -1;
    memset(buf, 0, KP_SE_PDB_BUF);
    logkfi("selinux_hide: copy: policydb_read start len=%zu\n", blen);
    kp_se_wr64(pf, (u64)(unsigned long)blob);
    kp_se_wr64(pf + 8, (u32)blen);
    rc = ((int (*)(void *, void *))p_pdb_read)(buf, pf);
    logkfi("selinux_hide: copy: policydb_read rc=%d\n", rc);
    if (rc) {
        kp_se_free(buf);
        return rc;
    }

    /* Calibrate on this copy instead of parsing a second one: one parse means
     * one destroy path and no scratch policydb to tear down. */
    if (kp_derive_layout(buf))
        logkfw("selinux_hide: copy: layout incomplete\n");

    /* A copy whose symtab could not be calibrated must not be serialized: the
     * write walks every symbol name and a wrong table pointer turns that into
     * a wild strlen. The /policy gate then keeps the stock answer. */
    if (L.symtab_off && L.symtab_stride)
        kp_mirror_capture(buf);
    else
        logkfw("selinux_hide: copy: symtab uncalibrated, mirror skipped\n");
    logkfi("selinux_hide: mirror ready len=%u (snapshot)\n", g_rp_mirror_len);

    comp_type = kp_stamp_domain(buf);
    logkfw("selinux_hide: stamp begin comp=%u su=%u add=%lx node=%lx ebit=%lx eval=%lx\n", comp_type,
           L.su_type, p_avtab_add, p_avtab_node_search, p_ebitmap_set, p_eval_conds);
    if (comp_type && (p_avtab_add || p_avtab_node_search)) {
        u32 ncls = kp_sym_nprim(buf, KP_SE_SYM_CLASSES);
        u32 ntyp = kp_sym_nprim(buf, KP_SE_SYM_TYPES);
        u32 attrs[512];
        u32 n, c, t, i;

        if (ncls > 512u) ncls = 512u;
        if (ntyp > 4096u) ntyp = 4096u;
        n = kp_copy_attrs(buf, attrs, 512u);
        logkfw("selinux_hide: stamp classes=%u types=%u attrs=%u\n", ncls, ntyp, n);
        if (n && n < 512u) {
            for (c = 1; c <= ncls; c++)
                for (i = 0; i < n; i++) kp_add_allow_at(buf, comp_type, attrs[i], c, 0xffffffffu);
        } else {
            for (c = 1; c <= ncls; c++)
                for (t = 1; t <= ntyp; t++) kp_add_allow_at(buf, comp_type, t, c, 0xffffffffu);
        }
        logkfw("selinux_hide: stamp comp done\n");
        kp_stamp_inbound(buf, comp_type);
        logkfw("selinux_hide: stamp inbound done\n");
    }
    kp_set_permissive(buf, comp_type ? comp_type : L.su_type);
    logkfw("selinux_hide: stamp permissive done\n");

    if (p_eval_conds) ((void (*)(void *))p_eval_conds)(buf);
    else kp_eval_conds_419(buf);
    logkfw("selinux_hide: stamp cond done\n");
    logkfi("selinux_hide: copy stamped (classes=%u types=%u)\n", kp_sym_nprim(buf, KP_SE_SYM_CLASSES),
           kp_sym_nprim(buf, KP_SE_SYM_TYPES));

    se_retire_copy(buf);
    return 0;
}

/* Absorb a privileged /load. Guards, in order: magic/length, class count equal
 * to the copy's, and length not shorter than the published mirror (a shorter
 * blob is an old read and would drop rules accumulated since). All guards
 * return success so the writer retries instead of aborting its chain. */
int selinux_sepolicy_absorb_blob(const void *blob, size_t len)
{
    u8 *buf;
    u8 pf[16];
    u32 magic = 0, ncls_blob = 0, ncls_copy = 0;
    u32 comp_type;
    int rc;

    if (!blob || !len || len > KP_SE_MAX_BIN || !L.ok || !L.copy || !p_pdb_read) return 0;
    if (len < 16u) goto drop;

    memcpy(&magic, blob, 4);
    if (magic != KP_SE_MAGIC) goto drop;

    buf = kp_se_alloc(KP_SE_PDB_BUF);
    if (!buf) goto drop;
    memset(buf, 0, KP_SE_PDB_BUF);
    kp_se_wr64(pf, (u64)(unsigned long)blob);
    kp_se_wr64(pf + 8, (u32)len);
    rc = ((int (*)(void *, void *))p_pdb_read)(buf, pf);
    if (rc) {
        kp_se_free(buf);
        goto drop;
    }

    ncls_blob = kp_sym_nprim(buf, KP_SE_SYM_CLASSES);
    ncls_copy = kp_sym_nprim(L.copy, KP_SE_SYM_CLASSES);
    if (!ncls_blob || ncls_blob != ncls_copy) {
        logkfw("selinux_hide: absorb class mismatch blob=%u copy=%u\n", ncls_blob, ncls_copy);
        kp_se_free(buf);
        goto drop;
    }

    if (g_rp_mirror_len && len < g_rp_mirror_len) {
        logkfw("selinux_hide: stale blob len=%zu < mirror=%u\n", len, g_rp_mirror_len);
        kp_se_free(buf);
        goto drop;
    }

    kp_mirror_capture(buf);

    comp_type = kp_stamp_domain(buf);
    if (kp_stamp_rules(buf)) {
        kp_se_free(buf);
        goto drop;
    }
    kp_stamp_inbound(buf, comp_type);
    kp_set_permissive(buf, comp_type ? comp_type : L.su_type);
    if (p_eval_conds) ((void (*)(void *))p_eval_conds)(buf);
    else kp_eval_conds_419(buf);

    se_retire_copy(buf);
    g_clean_locked = true;
    logkfi("selinux_hide: absorbed blob len=%zu classes=%u\n", len, ncls_blob);
    return 0;

drop:
    logkfw("selinux_hide: blob dropped len=%zu magic=%08x\n", len, magic);
    return 0;
}

/* ---- renderer ---- */

/* hashtab handle of symtab[idx]: 4.x keeps a table pointer, 5.9+ embeds it. */
static int kp_sym_ht(void *pdb, u32 idx, u64 *ht_out, u32 *size_out)
{
    u64 sym = (u64)(unsigned long)pdb + L.symtab_off + (u64)idx * L.symtab_stride;
    u64 tbl = 0, ht = 0;
    u32 size = 0;

    if (!L.symtab_off || !L.symtab_stride) return -1;

    if (L.symtab_stride == 16u) {
        if (kp_se_kread(&tbl, (void *)(unsigned long)sym, 8) || !kp_se_kptr_ok(tbl)) return -2;
        if (kp_se_kread(&ht, (void *)(unsigned long)tbl, 8) ||
            kp_se_kread(&size, (u8 *)(unsigned long)tbl + 8u, 4))
            return -2;
    } else {
        if (kp_se_kread(&ht, (void *)(unsigned long)sym, 8) ||
            kp_se_kread(&size, (u8 *)(unsigned long)sym + 8u, 4))
            return -2;
    }
    if (!kp_se_kptr_ok(ht) || !size || size > (1u << 20)) return -3;

    *ht_out = ht;
    *size_out = size;
    return 0;
}

/* value -> name by walking the symtab hashtab: node{key@0, datum@8, next@16}
 * is identical across 4.19..6.18, while sym_name() flips between flex_array and
 * a plain pointer array, so the walk is the layout-stable path. */
static int kp_sym_name_by_val(void *pdb, u32 idx, u32 value, char *out, u32 cap)
{
    u64 ht = 0, node = 0, datum = 0, next = 0, key = 0;
    u32 size = 0, i, guard;
    int rc;

    if (!value || !cap) return -1;
    rc = kp_sym_ht(pdb, idx, &ht, &size);
    if (rc) return rc;

    for (i = 0; i < size; i++) {
        if (kp_se_kread(&node, (u8 *)(unsigned long)ht + (u64)i * 8u, 8)) return -4;
        guard = 0;
        while (node && kp_se_kptr_ok(node) && ++guard < 64u) {
            u32 v = 0;

            if (kp_se_kread(&datum, (u8 *)(unsigned long)node + 8u, 8) || !kp_se_kptr_ok(datum) ||
                kp_se_kread(&v, (void *)(unsigned long)datum, 4))
                return -5;
            if (v == value) {
                if (kp_se_kread(&key, (void *)(unsigned long)node, 8) || !kp_se_kptr_ok(key)) return -6;
                memset(out, 0, cap);
                if (kp_se_kread(out, (void *)(unsigned long)key, cap - 1u)) return -7;
                return 0;
            }
            if (kp_se_kread(&next, (u8 *)(unsigned long)node + 16u, 8)) return -5;
            node = next;
        }
        if (guard >= 64u) return -8;
    }
    return -9;
}

static int kp_seg_val(void *pdb, u32 idx, const char *seg, u32 *out)
{
    void *sym = (u8 *)pdb + L.symtab_off + (u64)idx * L.symtab_stride;
    void *d;
    u32 v = 0;

    d = kp_sym_search(sym, seg);
    if (!d || ((unsigned long)d >> 48) != 0xffffull) return -2;
    if (kp_se_kread(&v, d, 4)) return -3;
    if (!v || v > 0xffffu) return -4;
    *out = v;
    return 0;
}

/* Context string -> struct context, in place. The kernel's
 * string_to_context_struct has two shapes in the same version family, so it is
 * never called: the three value fields are resolved against the copy and the
 * MLS segment is skipped (mls-disabled kernels skip it too; >= 6 segments is
 * structurally invalid). */
int selinux_sepolicy_parse_ctx(char *buf, void *ctxbuf)
{
    static const u32 symidx[3] = { KP_SE_SYM_USERS, KP_SE_SYM_ROLES, KP_SE_SYM_TYPES };
    char *seg[5];
    u8 *ctx = ctxbuf;
    int i, n = 1;

    if (!buf || !ctxbuf || !L.copy || !L.symtab_off) return -1;

    memset(ctxbuf, 0, KP_SE_CTX_BUF);

    seg[0] = buf;
    for (i = 0; buf[i]; i++) {
        if (buf[i] == ':') {
            buf[i] = 0;
            if (n < 5) seg[n] = &buf[i + 1];
            n++;
        }
    }
    if (n < 3) return -2;
    if (n > 5) return -KP_SE_STR_MLS;

    for (i = 0; i < 3; i++) {
        u32 v = 0;
        int rc = kp_seg_val(L.copy, symidx[i], seg[i], &v);

        if (rc) return rc;
        kp_se_wr32(ctx + (u32)i * 4u, v);
    }
    kp_se_wr32(ctx + 12, 0u);
    return 0;
}

/* struct context -> canonical string for contexts this file produced
 * (len == 0 and an all-zero range); anything else keeps the kernel renderer. */
int selinux_sepolicy_ctx_to_str(void *ctx, char *out, u32 outlen)
{
    static const u32 symidx[3] = { KP_SE_SYM_USERS, KP_SE_SYM_ROLES, KP_SE_SYM_TYPES };
    u32 off, i, o = 0;
    int rc;

    if (!ctx || !out || !outlen) return -1;

    if (kp_se_rd32((u8 *)ctx + 12) != 0u) goto fallback;
    for (off = 16u; off < 56u; off += 4u)
        if (kp_se_rd32((u8 *)ctx + off) != 0u) goto fallback;

    memset(out, 0, outlen);
    for (i = 0; i < 3u; i++) {
        char name[64];
        u32 nl;

        rc = kp_sym_name_by_val(L.copy, symidx[i], kp_se_rd32((u8 *)ctx + i * 4u), name, sizeof(name));
        if (rc) return rc;
        nl = (u32)strlen(name);
        if (!nl || o + 1u + nl >= outlen) return -3;
        if (i) out[o++] = ':';
        memcpy(out + o, name, nl);
        o += nl;
    }
    out[o] = 0;
    return 0;

fallback:
{
    u64 str = 0;
    u32 len = 0;
    int r;

    if (!p_ctx_to_str || !L.copy) return -1;
    r = ((int (*)(void *, void *, u64 *, u32 *))p_ctx_to_str)(L.copy, ctx, &str, &len);
    if (r) return r;
    if (!str || len == 0 || len >= outlen) return -3;

    memset(out, 0, outlen);
    if (kp_se_kread(out, (void *)(unsigned long)str, len)) return -4;
    if (p_kfree) ((void (*)(const void *))p_kfree)((void *)(unsigned long)str);
    return 0;
}
}

/* Context -> sid through the live sidtab (type numbering in an absorbed blob
 * is checked against the copy, so the values match the factory ids). */
int selinux_sepolicy_ctx_to_sid(const char *s, u32 *sid_out)
{
    char buf[64];
    u8 ctx[KP_SE_CTX_BUF];
    unsigned long n = strlen(s);
    u32 sid = 0;
    int rc;

    if (!p_sidtab_to_sid || n >= sizeof(buf)) return -1;

    memcpy(buf, s, n + 1);
    memset(ctx, 0, sizeof(ctx));

    rc = selinux_sepolicy_parse_ctx(buf, ctx);
    if (rc) return rc;
    rc = ((int (*)(void *, void *, u32 *))p_sidtab_to_sid)(L.sidtab, ctx, &sid);
    if (rc) return rc;

    *sid_out = sid;
    return 0;
}

/* Compute an AV decision on the copy. seqno is 0: the copy is taken once and
 * never reloaded, which is exactly "no policy reload" to libselinux. */
int selinux_sepolicy_compute_av(void *sctx, void *tctx, u32 tclass, u32 *avd5)
{
    u8 avd[KP_SE_AVD_BUF];
    u32 sctype;
    void *pdb = L.copy;

    if (!p_compute_av || !pdb) return -1;

    memset(avd, 0, sizeof(avd));
    kp_se_wr32(avd + 8, 0xffffffffu); /* auditdeny */
    kp_se_wr32(avd + 12, 0u);         /* seqno */

    /* compute_av leaves permissive to the caller (services.c does the same). */
    sctype = kp_se_rd32((u8 *)sctx + 8);
    if (p_get_bit && L.perm && ((int (*)(void *, unsigned long))p_get_bit)((u8 *)pdb + L.perm, sctype))
        kp_se_wr32(avd + 16, kp_se_rd32(avd + 16) | 0x1u);

    /* >= 6.17 adds neveraudit_map right after permissive_map; both bits set
     * makes the kernel answer everything allowed (services.c). */
    if (p_get_bit && L.perm && L.lenoff == L.perm + 32u &&
        ((int (*)(void *, unsigned long))p_get_bit)((u8 *)pdb + L.perm + 16u, sctype)) {
        kp_se_wr32(avd + 16, kp_se_rd32(avd + 16) | 0x2u);
        if (kp_se_rd32(avd + 16) == 0x3u) {
            avd5[0] = 0xffffffffu;
            avd5[1] = 0;
            avd5[2] = 0xffffffffu;
            avd5[3] = 0;
            avd5[4] = kp_se_rd32(avd + 16);
            return 0;
        }
    }

    ((void (*)(void *, void *, void *, u32, void *, void *))p_compute_av)(pdb, sctx, tctx, tclass, avd, 0);

    avd5[0] = kp_se_rd32(avd);
    avd5[1] = kp_se_rd32(avd + 4);
    avd5[2] = kp_se_rd32(avd + 8);
    avd5[3] = kp_se_rd32(avd + 12);
    avd5[4] = kp_se_rd32(avd + 16);
    return 0;
}

void selinux_sepolicy_selftest(void)
{
    u32 cls = 0, avd[5];
    u8 sctx[KP_SE_CTX_BUF], tctx[KP_SE_CTX_BUF];
    char buf[64];
    char out[128];
    int rc;

    memcpy(buf, "u:r:su:s0", sizeof("u:r:su:s0"));
    rc = selinux_sepolicy_parse_ctx(buf, sctx);
    if (rc) return;

    memcpy(buf, "u:r:su:s0", sizeof("u:r:su:s0"));
    if (selinux_sepolicy_parse_ctx(buf, tctx)) return;

    rc = selinux_sepolicy_ctx_to_str(sctx, out, sizeof(out));

    if (selinux_sepolicy_class_of("process", (u16 *)&cls) || !cls) return;
    rc = selinux_sepolicy_compute_av(sctx, tctx, cls, avd);
}

/* ---- public API ---- */

static bool selinux_sepolicy_supported(void)
{
    return selinux_hide_is_supported();
}

int selinux_sepolicy_resolve(void)
{
    kp_se_bind();
    return 0;
}

int selinux_sepolicy_boot_init(void)
{
    if (!selinux_sepolicy_supported()) return -EOPNOTSUPP;
    kp_se_bind();
    return 0;
}

int selinux_sepolicy_init(void)
{
    kp_se_bind();
    return 0;
}

bool selinux_sepolicy_backup_ready(void)
{
    return g_backup_ready;
}

bool selinux_sepolicy_locked(void)
{
    return g_clean_locked;
}

bool selinux_sepolicy_snapshot_dirty(void)
{
    return g_snapshot_dirty;
}

bool selinux_sepolicy_av_ready(void)
{
    return L.ok && L.copy && p_compute_av;
}

u32 selinux_sepolicy_clean_seq(void)
{
    /* The copy is taken once and never reloaded: factory boot sequence. */
    return 0;
}

int selinux_sepolicy_clean_deny_unknown(void)
{
    return g_factory_deny_unknown;
}

int selinux_sepolicy_factory_deny_unknown(void)
{
    return g_factory_deny_unknown;
}

/* Take the factory policy into the copy. Runs while live is still untouched. */
static int kp_snapshot_inner(void)
{
    void *b = 0;
    unsigned long blen = 0;
    int rc;

    if (!selinux_sepolicy_supported()) return -EOPNOTSUPP;

    logkfw("selinux_sepolicy build %s %s\n", __DATE__, __TIME__);

    if (!L.ok) {
        rc = kp_calibrate();
        if (rc) return rc;
        if (kp_ctx_type("u:r:su:s0", &L.su_type))
            logkfw("selinux_hide: su type unresolved, stamping falls back\n");
        else
            log_boot("selinux_hide: su type=%u\n", L.su_type);
    }

    b = g_calib_blob;
    blen = L.bin_len;
    logkfw("selinux_hide: snapshot src=%lx ok=%d ready=%d\n", (unsigned long)(unsigned long)b, L.ok,
           g_backup_ready);
    if (b) {
        g_calib_blob = 0;
    } else {
        rc = kp_se_read_policy(&b, &blen);
        if (rc) {
            logkfw("selinux_hide: snapshot read rc=%d\n", rc);
            return rc;
        }
    }
    logkfw("selinux_hide: snapshot blob len=%lu reused=%d\n", blen, L.bin_len == (u32)blen);
    rc = kp_copy_build(b, blen);
    kp_se_policy_free(b);
    if (rc) {
        logkfw("selinux_hide: copy build rc=%d\n", rc);
        return rc;
    }
    /* The self-test needs the published copy: it parses, renders and evaluates
     * through the same paths the gates use. */
    selinux_sepolicy_selftest();

    g_backup_ready = true;
    log_boot("selinux_hide: copy ready (blob %lu, types %u, su_type %u, symoff %u/%u)\n", blen,
             kp_sym_nprim(L.copy, KP_SE_SYM_TYPES), L.su_type, L.symtab_off, L.symtab_stride);
    return 0;
}

int selinux_sepolicy_snapshot(void)
{
    int rc;

    g_snapshot_busy = 1;
    rc = kp_snapshot_inner();
    g_snapshot_busy = 0;

    /* A /load that arrived during the snapshot was queued rather than handed
     * to the kernel, so live never changed under us. Absorb it now that the
     * copy exists. */
    if (!rc && g_defer_blob) {
        void *blob = g_defer_blob;
        size_t len = g_defer_len;

        g_defer_blob = 0;
        g_defer_len = 0;
        log_boot("selinux_hide: absorbing deferred /load (%zu bytes)\n", len);
        if (selinux_sepolicy_absorb_blob(blob, len))
            logkfw("selinux_hide: deferred /load absorb failed\n");
        kp_se_free(blob);
    }
    return rc;
}

/* Mark scan for the clean-boot check. The needles are literals supplied by the
 * caller: a static pointer table would keep link-time addresses in kpimg,
 * which carries no relocations. */
static bool kp_blob_has(const void *blob, size_t len, const char *mark)
{
    const char *p = blob;
    size_t n = strlen(mark);
    size_t j;

    for (j = 0; n && j + n <= len; j++) {
        if (p[j] == mark[0] && kp_se_eq(p + j, mark, n)) return true;
    }
    return false;
}

bool selinux_sepolicy_blob_is_clean(const void *blob, size_t len)
{
    if (!blob || len < 4096) return false;
    if (kp_blob_has(blob, len, "magisk")) return false;
    if (kp_blob_has(blob, len, "ksu")) return false;
    if (kp_blob_has(blob, len, "apatch")) return false;
    if (kp_blob_has(blob, len, "supolicy")) return false;
    if (kp_blob_has(blob, len, "lsposed")) return false;
    if (kp_blob_has(blob, len, "xposed")) return false;
    return true;
}

const void *selinux_sepolicy_policy_image(size_t *len)
{
    const void *p = g_rp_mirror;

    if (!p || !g_rp_mirror_len) {
        p = g_policy_image;
        if (len) *len = g_policy_image_len;
        return p;
    }
    if (len) *len = g_rp_mirror_len;
    return p;
}

void *kp_vmalloc_user(unsigned long size)
{
    if (!p_vmalloc_user) return 0;
    return ((void *(*)(unsigned long))p_vmalloc_user)(size);
}

/* Mirror handle for the /policy open gate: the gate copies it under its own
 * CAS slot, so it only needs the current pointer and length. */
const void *selinux_sepolicy_mirror(u32 *len)
{
    if (!g_rp_mirror || !g_rp_mirror_len) return 0;
    if (len) *len = g_rp_mirror_len;
    return g_rp_mirror;
}

/* Serialized length of the factory policy: the /policy snapshot's own length,
 * used as the content-unique anchor when calibrating the open path. */
u32 selinux_sepolicy_bin_len(void)
{
    return L.bin_len;
}

/* A clean load that was allowed through to live does not exist here: every
 * privileged load is absorbed, and live stays factory. Kept as the hook the
 * old snapshot path used. */
int selinux_sepolicy_note_clean_load(void)
{
    return 0;
}

int selinux_sepolicy_context_to_sid(const char *scontext, u32 scontext_len, u32 *out_sid, gfp_t gfp)
{
    char buf[128];
    u8 ctx[KP_SE_CTX_BUF];
    u32 sid = 0;
    int rc;

    (void)gfp;
    if (!scontext || !out_sid || !scontext_len || scontext_len >= sizeof(buf)) return -EINVAL;
    if (!L.copy || !L.sidtab) return -ENOSYS;

    memcpy(buf, scontext, scontext_len);
    buf[scontext_len] = 0;
    memset(ctx, 0, sizeof(ctx));

    rc = selinux_sepolicy_parse_ctx(buf, ctx);
    if (rc) return -EINVAL;
    rc = ((int (*)(void *, void *, u32 *))p_sidtab_to_sid)(L.sidtab, ctx, &sid);
    if (rc) return rc;

    *out_sid = sid;
    return 0;
}

int selinux_sepolicy_context_str_to_sid(const char *scontext, u32 *out_sid, gfp_t gfp)
{
    return selinux_sepolicy_context_to_sid(scontext, (u32)strlen(scontext), out_sid, gfp);
}

int selinux_sepolicy_sid_to_context(u32 sid, char **scontext, u32 *scontext_len)
{
    u64 ctx = 0;
    u64 str = 0;
    u32 len = 0;
    int rc;

    if (!scontext || !scontext_len || !L.sidtab || !p_ctx_to_str) return -EINVAL;

    if (p_sidtab_entry) {
        u64 entry = ((u64 (*)(void *, u32))p_sidtab_entry)(L.sidtab, sid);

        if (!entry || !kp_se_kptr_ok(entry)) return -ENOENT;
        ctx = entry + 8u;
    } else if (p_sidtab_search) {
        ctx = ((u64 (*)(void *, u32))p_sidtab_search)(L.sidtab, sid);
        if (!ctx || !kp_se_kptr_ok(ctx)) return -ENOENT;
    } else {
        return -ENOSYS;
    }

    rc = ((int (*)(void *, void *, u64 *, u32 *))p_ctx_to_str)(L.copy, (void *)(unsigned long)ctx, &str, &len);
    if (rc) return rc;
    if (!str || !len) return -ENOENT;

    *scontext = (char *)(unsigned long)str;
    *scontext_len = len;
    return 0;
}

int selinux_sepolicy_sid_to_type(u32 sid, u32 *type)
{
    u64 entry;
    u32 v = 0;

    if (!type || !L.sidtab) return -EINVAL;
    if (!p_sidtab_entry) return -ENOSYS;
    entry = ((u64 (*)(void *, u32))p_sidtab_entry)(L.sidtab, sid);
    if (!entry || !kp_se_kptr_ok(entry)) return -ENOENT;
    if (kp_se_kread(&v, (void *)(unsigned long)(entry + 16u), 4)) return -EFAULT;
    *type = v;
    return 0;
}

bool selinux_sepolicy_sid_has_type(u32 sid, const char *name)
{
    u32 want = 0, have = 0;

    if (kp_type_val_at(L.copy, name, &want)) return false;
    if (selinux_sepolicy_sid_to_type(sid, &have)) return false;
    return want == have;
}

/* Copy avtab closure query: every requested bit must be allowed for
 * (ssid, tsid, tclass). Used by the decision plane when the KSU rule table
 * does not cover a denial. */
int selinux_sepolicy_copy_query_allow(u32 ssid, u32 tsid, u16 tclass, u32 requested)
{
    u8 key[8];
    void *avtab;
    void *node;
    u32 bits = 0;

    if (!L.copy || !L.avtab_off || !p_avtab_node_search) return 0;

    avtab = (u8 *)L.copy + L.avtab_off;
    key[0] = (u8)ssid; key[1] = (u8)(ssid >> 8);
    key[2] = (u8)tsid; key[3] = (u8)(tsid >> 8);
    key[4] = (u8)tclass; key[5] = (u8)(tclass >> 8);
    key[6] = 0x01; key[7] = 0x00;

    node = (void *)((unsigned long (*)(void *, void *))p_avtab_node_search)(avtab, key);
    if (!node || ((unsigned long)node >> 48) != 0xffffull) return 0;
    if (kp_se_kread(&bits, (u8 *)node + 8u, 4)) return 0;
    return (bits & requested) == requested;
}

/* AV query by sid pair (decision plane input): resolve both contexts from the
 * live sidtab and evaluate on the copy. */
int selinux_sepolicy_compute_av_user(u32 ssid, u32 tsid, u16 tclass, struct av_decision *avd)
{
    u8 sctx[KP_SE_CTX_BUF], tctx[KP_SE_CTX_BUF];
    u64 sc = 0, tc = 0;
    u32 avd5[5];

    if (!avd) return -EINVAL;
    if (!L.sidtab || !L.copy) return -ENOSYS;

    if (p_sidtab_entry) {
        u64 e = ((u64 (*)(void *, u32))p_sidtab_entry)(L.sidtab, ssid);

        if (!e || !kp_se_kptr_ok(e)) return -ENOENT;
        sc = e + 8u;
        e = ((u64 (*)(void *, u32))p_sidtab_entry)(L.sidtab, tsid);
        if (!e || !kp_se_kptr_ok(e)) return -ENOENT;
        tc = e + 8u;
    } else if (p_sidtab_search) {
        sc = ((u64 (*)(void *, u32))p_sidtab_search)(L.sidtab, ssid);
        tc = ((u64 (*)(void *, u32))p_sidtab_search)(L.sidtab, tsid);
        if (!sc || !tc) return -ENOENT;
    } else {
        return -ENOSYS;
    }

    memset(sctx, 0, sizeof(sctx));
    memset(tctx, 0, sizeof(tctx));
    if (kp_se_kread(sctx, (void *)(unsigned long)sc, 96u)) return -EFAULT;
    if (kp_se_kread(tctx, (void *)(unsigned long)tc, 96u)) return -EFAULT;

    if (selinux_sepolicy_compute_av(sctx, tctx, tclass, avd5)) return -EINVAL;

    avd->allowed = avd5[0];
    avd->auditallow = avd5[1];
    avd->auditdeny = avd5[2];
    avd->seqno = avd5[3];
    avd->flags = avd5[4];
    return 0;
}

/* ---- KSU sepolicy batch (wire format identical to KernelSU's uapi) ---- */

#define KP_SEPOLICY_MAX_BATCH (8u * 1024u * 1024u)
#define KP_SEPOLICY_MAX_ARGS  5
#define KP_CMD_NORMAL_PERM    1u
#define KP_CMD_XPERM          2u
#define KP_CMD_TYPE_STATE     3u
#define KP_CMD_TYPE           4u
#define KP_CMD_TYPE_ATTR      5u
#define KP_CMD_ATTR           6u
#define KP_CMD_TYPE_TRANSITION 7u
#define KP_CMD_TYPE_CHANGE    8u
#define KP_CMD_GENFSCON       9u
#define KP_SUB_PERM_ALLOW     1u
#define KP_SUB_PERM_DENY      2u
#define KP_SUB_STATE_PERMISSIVE 1u
#define KP_SUB_STATE_ENFORCE    2u

struct kp_sepol_hdr {
    u32 cmd;
    u32 subcmd;
};

struct kp_sepol_cursor {
    const u8 *cur;
    const u8 *end;
};

static int kp_sepol_hdr(struct kp_sepol_cursor *c, struct kp_sepol_hdr *h)
{
    if ((size_t)(c->end - c->cur) < sizeof(*h)) return -EINVAL;
    memcpy(h, c->cur, sizeof(*h));
    c->cur += sizeof(*h);
    return 0;
}

static int kp_sepol_str(struct kp_sepol_cursor *c, const char **out)
{
    u32 len;
    const char *s;

    if ((size_t)(c->end - c->cur) < sizeof(len)) return -EINVAL;
    memcpy(&len, c->cur, sizeof(len));
    c->cur += sizeof(len);
    if (len >= (size_t)(c->end - c->cur)) return -EINVAL;

    s = (const char *)c->cur;
    {
        u32 i;

        for (i = 0; i < len; i++)
            if (!s[i]) return -EINVAL;
    }
    if (s[len] != 0) return -EINVAL;

    c->cur += len + 1;
    *out = len ? s : 0; /* empty string means ALL */
    return 0;
}

static int kp_sepol_argc(u32 cmd)
{
    switch (cmd) {
    case KP_CMD_NORMAL_PERM: return 4;
    case KP_CMD_XPERM: return 5;
    case KP_CMD_TYPE_STATE: return 1;
    case KP_CMD_TYPE:
    case KP_CMD_TYPE_ATTR: return 2;
    case KP_CMD_ATTR: return 1;
    case KP_CMD_TYPE_TRANSITION: return 5;
    case KP_CMD_TYPE_CHANGE: return 4;
    case KP_CMD_GENFSCON: return 3;
    default: return -EINVAL;
    }
}

/* One allow/deny into the copy's avtab; ALL expands to every attribute (or
 * every concrete type when the attribute walk fails), all classes or all
 * permission bits. */
static int kp_sepol_apply_perm(void *db, const char *src, const char *tgt, const char *cls, const char *perm,
                               int deny)
{
    u32 sv = 0, cv = 0, mask = 0;
    u32 attrs[512];
    u32 n, i, c, ncls;

    if (kp_type_val_at(db, src, &sv)) return -EINVAL;

    if (cls) {
        if (kp_class_val_at(db, cls, &cv)) return -EINVAL;
        ncls = cv;
        if (kp_perm_mask_shared(cls, &perm, perm ? 1u : 0u, &mask)) return -EINVAL;

        if (!tgt) {
            u32 nt = kp_copy_attrs(db, attrs, 512u);

            if (nt && nt < 512u) {
                for (i = 0; i < nt; i++) {
                    if (deny) kp_clear_allow_at(db, sv, attrs[i], cv, mask);
                    else if (kp_add_allow_at(db, sv, attrs[i], cv, mask)) return -EINVAL;
                }
                return 0;
            }
            {
                u32 ntyp = kp_sym_nprim(db, KP_SE_SYM_TYPES);
                u32 t;

                if (ntyp > 4096u) ntyp = 4096u;
                for (t = 1; t <= ntyp; t++) {
                    if (deny) kp_clear_allow_at(db, sv, t, cv, mask);
                    else if (kp_add_allow_at(db, sv, t, cv, mask)) return -EINVAL;
                }
            }
            return 0;
        }
        {
            u32 tv = 0;

            if (kp_type_val_at(db, tgt, &tv)) return -EINVAL;
            if (deny) kp_clear_allow_at(db, sv, tv, cv, mask);
            else if (kp_add_allow_at(db, sv, tv, cv, mask)) return -EINVAL;
        }
        return 0;
    }

    if (!tgt) {
        n = kp_copy_attrs(db, attrs, 512u);
        ncls = kp_sym_nprim(db, KP_SE_SYM_CLASSES);
        if (!ncls || ncls > 512u) ncls = 512u;
        if (n && n < 512u) {
            for (c = 1; c <= ncls; c++)
                for (i = 0; i < n; i++) {
                    if (deny) kp_clear_allow_at(db, sv, attrs[i], c, 0xffffffffu);
                    else kp_add_allow_at(db, sv, attrs[i], c, 0xffffffffu);
                }
        } else {
            u32 ntyp = kp_sym_nprim(db, KP_SE_SYM_TYPES);
            u32 t;

            if (ntyp > 4096u) ntyp = 4096u;
            for (c = 1; c <= ncls; c++)
                for (t = 1; t <= ntyp; t++) {
                    if (deny) kp_clear_allow_at(db, sv, t, c, 0xffffffffu);
                    else kp_add_allow_at(db, sv, t, c, 0xffffffffu);
                }
        }
        return 0;
    }
    {
        u32 tv = 0;

        if (kp_type_val_at(db, tgt, &tv)) return -EINVAL;
        ncls = kp_sym_nprim(db, KP_SE_SYM_CLASSES);
        if (!ncls || ncls > 512u) ncls = 512u;
        for (c = 1; c <= ncls; c++) {
            if (deny) kp_clear_allow_at(db, sv, tv, c, 0xffffffffu);
            else if (kp_add_allow_at(db, sv, tv, c, 0xffffffffu)) return -EINVAL;
        }
    }
    return 0;
}

int kp_se_got_unsupported;

static int kp_sepol_apply_one(void *db, const struct kp_sepol_hdr *h, const char **args)
{
    switch (h->cmd) {
    case KP_CMD_NORMAL_PERM:
        if (h->subcmd == KP_SUB_PERM_ALLOW) return kp_sepol_apply_perm(db, args[0], args[1], args[2], args[3], 0);
        if (h->subcmd == KP_SUB_PERM_DENY) return kp_sepol_apply_perm(db, args[0], args[1], args[2], args[3], 1);
        if (!kp_se_got_unsupported++)
            logkfw("selinux_hide: sepol subcmd %u needs non-ALLOW datum, unsupported\n", h->subcmd);
        return -EOPNOTSUPP;

    case KP_CMD_TYPE_STATE:
    {
        u32 tv = 0;

        if (!args[0] || kp_type_val_at(db, args[0], &tv)) return -EINVAL;
        if (h->subcmd == KP_SUB_STATE_PERMISSIVE) {
            kp_set_permissive(db, tv);
            return 0;
        }
        if (h->subcmd == KP_SUB_STATE_ENFORCE) {
            if (!p_ebitmap_set) return -EOPNOTSUPP;
            ((int (*)(void *, unsigned long, int))p_ebitmap_set)((u8 *)db + L.perm, (unsigned long)tv, 0);
            return 0;
        }
        return -EINVAL;
    }

    /* Commands that need symtab/hashtab insertion or xperm data. */
    case KP_CMD_XPERM:
    case KP_CMD_TYPE:
    case KP_CMD_TYPE_ATTR:
    case KP_CMD_ATTR:
    case KP_CMD_TYPE_TRANSITION:
    case KP_CMD_TYPE_CHANGE:
    case KP_CMD_GENFSCON:
        if (!kp_se_got_unsupported++)
            logkfw("selinux_hide: sepol cmd %u needs symtab insertion, unsupported\n", h->cmd);
        return -EOPNOTSUPP;

    default:
        return -EINVAL;
    }
}

/* Apply a KSU sepolicy batch to the copy. Live is never written; the batch is
 * serialized against copy rebuilds by a single CAS slot. */
long selinux_sepolicy_handle_batch(const void *payload, u32 len)
{
    static u32 busy;
    struct kp_sepol_cursor c;
    struct kp_sepol_hdr h;
    const char *args[KP_SEPOLICY_MAX_ARGS];
    u32 idx = 0, ok = 0;
    long ret = 0;

    if (!payload || !len) return -EINVAL;
    if (len > KP_SEPOLICY_MAX_BATCH) return -E2BIG;
    if (!L.ok || !L.copy) return -EAGAIN;

    if (cmpxchg(&busy, 0u, 1u) != 0) return -EAGAIN;

    c.cur = payload;
    c.end = (const u8 *)payload + len;

    while (c.cur < c.end) {
        int argc, a;
        int rc = kp_sepol_hdr(&c, &h);

        if (rc) {
            ret = rc;
            break;
        }
        argc = kp_sepol_argc(h.cmd);
        if (argc < 0 || argc > KP_SEPOLICY_MAX_ARGS) {
            ret = -EINVAL;
            break;
        }
        for (a = 0; a < argc; a++) {
            args[a] = 0;
            rc = kp_sepol_str(&c, &args[a]);
            if (rc) break;
        }
        if (rc) {
            ret = rc;
            break;
        }

        rc = kp_sepol_apply_one(L.copy, &h, args);
        if (rc < 0) logkfw("selinux_hide: sepol cmd #%u failed cmd=%u rc=%d\n", idx, h.cmd, rc);
        else ok++;
        idx++;
    }

    busy = 0;
    logkfi("selinux_hide: sepol batch cmds=%u ok=%u (copy only)\n", idx, ok);
    if (!ret) ret = (long)ok;
    return ret;
}


