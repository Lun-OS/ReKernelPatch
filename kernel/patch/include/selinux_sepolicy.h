/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Copyright (C) 2026 bmax121. All Rights Reserved.
 *
 * Policy copy used by the built-in SELinux hide engine.
 *
 * The copy is a policydb parsed from a policy blob by the kernel's own
 * policydb_read(); calibration locates the live policydb and the field
 * offsets at runtime. Privileged queries are parsed, rendered and evaluated
 * against it, live stays factory.
 */

#ifndef _KP_SELINUX_SEPOLICY_H_
#define _KP_SELINUX_SEPOLICY_H_

#include <ktypes.h>

struct selinux_state;
struct av_decision;

#define KP_SE_CTX_BUF 256u /* struct context prefix, generous */

/* vmalloc/vfree with the *_noprof fallback (GKI 6.12 renamed them). */
void *kp_vmalloc(unsigned long size);
void kp_vfree(const void *addr);

void kp_kernel_str_free(void *p);

/* Resolve the ss/ symbols needed by the copy and the query helpers. */
int selinux_sepolicy_resolve(void);
int selinux_sepolicy_boot_init(void);
int selinux_sepolicy_init(void);

/* Calibrate, take the factory policy into the copy and stamp the engine
 * rules. Runs while live is still untouched. */
int selinux_sepolicy_snapshot(void);
/* True while the initial snapshot runs. The /load gate then queues blobs
 * instead of passing them to the kernel, which would reload live underneath
 * the snapshot and invalidate the tables being parsed. */
int selinux_sepolicy_snapshot_busy(void);
int selinux_sepolicy_defer_blob(const void *blob, size_t len);

bool selinux_sepolicy_backup_ready(void);
bool selinux_sepolicy_snapshot_dirty(void);
bool selinux_sepolicy_locked(void);

/* Renderer: context string <-> struct context and AV decisions, all on the
 * copy. The kernel's string_to_context_struct / context_struct_to_string are
 * only used as a fallback for contexts this file did not produce. */
int selinux_sepolicy_parse_ctx(char *buf, void *ctxbuf);
int selinux_sepolicy_ctx_to_str(void *ctx, char *out, u32 outlen);
int selinux_sepolicy_ctx_to_sid(const char *s, u32 *sid_out);
int selinux_sepolicy_compute_av(void *sctx, void *tctx, u32 tclass, u32 *avd5);
void selinux_sepolicy_selftest(void);

/* Query helpers that answer against the deep copy. */
int selinux_sepolicy_context_to_sid(const char *scontext, u32 scontext_len, u32 *out_sid, gfp_t gfp);
int selinux_sepolicy_sid_to_context(u32 sid, char **scontext, u32 *scontext_len);
int selinux_sepolicy_context_str_to_sid(const char *scontext, u32 *out_sid, gfp_t gfp);
int selinux_sepolicy_compute_av_user(u32 ssid, u32 tsid, u16 tclass, struct av_decision *avd);

/* True when the copy can actually compute an AV decision. Gates must fall back
 * to the live handler when this is false. */
bool selinux_sepolicy_av_ready(void);

u32 selinux_sepolicy_clean_seq(void);

/* Resolve a class name against the copy's class table (never the live one). */
int selinux_sepolicy_class_of(const char *name, u16 *out);

int selinux_sepolicy_sid_to_type(u32 sid, u32 *type);
bool selinux_sepolicy_sid_has_type(u32 sid, const char *name);

/* Copy avtab closure query: 1 = every requested bit is allowed by the copy. */
int selinux_sepolicy_copy_query_allow(u32 ssid, u32 tsid, u16 tclass, u32 requested);

int selinux_sepolicy_clean_deny_unknown(void);
int selinux_sepolicy_factory_deny_unknown(void);

/* Marker scan on a policy blob (the magisk/root names only; su is factory). */
bool selinux_sepolicy_blob_is_clean(const void *blob, size_t len);

/* Absorb a privileged /load into the copy (guarded, live never written). */
int selinux_sepolicy_absorb_blob(const void *blob, size_t len);

/* Apply a KSU sepolicy batch to the copy (wire format from KernelSU's uapi). */
long selinux_sepolicy_handle_batch(const void *payload, u32 len);

int selinux_sepolicy_note_clean_load(void);

/* Serialized form of the current copy, served by the /policy read gate. */
const void *selinux_sepolicy_policy_image(size_t *len);

/* Same image without allocating: pointer + length for the open-time snapshot
 * replacement. Callers copy it under their own busy slot. */
const void *selinux_sepolicy_mirror(u32 *len);

u32 selinux_sepolicy_bin_len(void);

void *kp_vmalloc_user(unsigned long size);

#endif
