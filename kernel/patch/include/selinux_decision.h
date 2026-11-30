/* SPDX-License-Identifier: GPL-2.0-or-later */
/*
 * Copyright (C) 2026 bmax121. All Rights Reserved.
 */

#ifndef _KP_SELINUX_DECISION_H_
#define _KP_SELINUX_DECISION_H_

#include <ktypes.h>
#include <linux/cred.h>

/* Install the avc_denied / security_secctx_to_secid hooks. */
int selinux_decision_install(void);

/* Cached sid of u:r:su:s0, SECSID_NULL until the first policy load. */
u32 selinux_decision_su_sid(void);

/* 1 when the triage is installed and its live self-test passed. */
int selinux_decision_ready(void);

/* 1: state-form avc_denied (through 6.3), 0: plain form (6.4+), -1: no call
 * observed yet. Related ABI shapes wait for this evidence instead of using
 * the preset kernel version. */
int selinux_decision_avc_shape(void);

/* Resolve a policy load's su sid and rebuild the cred used by privileged
 * in-kernel reads. Called from the security_load_policy after-hook. */
void selinux_decision_on_policy_loaded(void);

/* Invalidate the kernel avc after the copy was rebuilt, so nodes computed from
 * the pre-rebuild policy stop being served. Process context only: avc_ss_reset
 * runs reset callbacks that may wait for an RCU grace period. */
void selinux_decision_flush_avc(void);

/* Temporarily run the current task under the prebuilt su credential. Returns
 * the previous cred (NULL when no su cred is available); pass it to leave. */
const struct cred *selinux_decision_su_cred_enter(void);
void selinux_decision_su_cred_leave(const struct cred *saved);

#endif
