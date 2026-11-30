/* SPDX-License-Identifier: GPL-2.0-or-later */
/* 
 * Copyright (C) 2023 bmax121. All Rights Reserved.
 */

#include "accctl.h"

#include <pgtable.h>
#include <ksyms.h>
#include <uapi/scdefs.h>
#include <linux/spinlock.h>
#include <linux/capability.h>
#include <linux/security.h>
#include <asm/current.h>
#include <linux/pid.h>
#include <linux/sched/task.h>
#include <linux/sched.h>
#include <linux/seccomp.h>
#include <asm/thread_info.h>
#include <uapi/asm-generic/errno.h>
#include <hook.h>
#include <linux/string.h>
#include <predata.h>
#include <linux/slab.h>
#include <security/selinux/include/security.h>
#include <selinux_decision.h>

extern void kp_debug_write(const char *fmt, ...);

char all_allow_sctx[SUPERCALL_SCONTEXT_LEN] = { '\0' };
uint32_t all_allow_sid = SECSID_NULL;

static void su_cred(struct cred *cred, uid_t uid)
{
    *(kernel_cap_t *)((uintptr_t)cred + cred_offset.cap_inheritable_offset) = full_cap;
    *(kernel_cap_t *)((uintptr_t)cred + cred_offset.cap_permitted_offset) = full_cap;
    *(kernel_cap_t *)((uintptr_t)cred + cred_offset.cap_effective_offset) = full_cap;
    *(kernel_cap_t *)((uintptr_t)cred + cred_offset.cap_bset_offset) = full_cap;
    *(kernel_cap_t *)((uintptr_t)cred + cred_offset.cap_ambient_offset) = full_cap;

    *(uid_t *)((uintptr_t)cred + cred_offset.uid_offset) = uid;
    *(uid_t *)((uintptr_t)cred + cred_offset.euid_offset) = uid;
    *(uid_t *)((uintptr_t)cred + cred_offset.fsuid_offset) = uid;
    *(uid_t *)((uintptr_t)cred + cred_offset.suid_offset) = uid;

    *(uid_t *)((uintptr_t)cred + cred_offset.gid_offset) = uid;
    *(uid_t *)((uintptr_t)cred + cred_offset.egid_offset) = uid;
    *(uid_t *)((uintptr_t)cred + cred_offset.fsgid_offset) = uid;
    *(uid_t *)((uintptr_t)cred + cred_offset.sgid_offset) = uid;
}

struct cred *kp_su_cred_prepare(uid_t uid)
{
    struct cred *cred;

    if (!kfunc(prepare_creds)) return NULL;
    cred = prepare_creds();
    if (!cred) return NULL;
    su_cred(cred, uid);
    return cred;
}

int set_all_allow_sctx(const char *sctx)
{
    if (!sctx || !sctx[0]) {
        all_allow_sctx[0] = 0;
        all_allow_sid = SECSID_NULL;
        dsb(ish);
        logkfd("clear all allow sconetxt\n");
        return 0;
    }

    int rc = security_secctx_to_secid(sctx, strlen(sctx), &all_allow_sid);
    if (!rc && all_allow_sid != SECSID_NULL) {
        strncpy(all_allow_sctx, sctx, sizeof(all_allow_sctx) - 1);
        all_allow_sctx[sizeof(all_allow_sctx) - 1] = '\0';
        dsb(ish);
        logkfd("set all allow sconetxt: %s, sid: %d\n", all_allow_sctx, all_allow_sid);
    }
    return rc;
}

int commit_common_su(uid_t to_uid, const char *sctx)
{
    struct cred *new;
    struct thread_info *thi;
    u32 su_sid = selinux_decision_su_sid();
    int rc;


    (void)sctx;

    new = prepare_creds();
    if (!new) return -ENOMEM;

    if (su_sid != SECSID_NULL)
        rc = set_security_override(new, su_sid);
    else
        rc = set_security_override_from_ctx(new, "u:r:su:s0");
    if (rc) {
        if (kfunc(abort_creds)) abort_creds(new);
        logkfe("set su context failed: %d\n", rc);
        return rc;
    }

    thi = current_thread_info();
    thi->flags &= ~(_TIF_SECCOMP);

    if (task_struct_offset.comm_offset > 0) {
        struct seccomp *seccomp = (struct seccomp *)((uintptr_t)current + task_struct_offset.seccomp_offset);
        seccomp->mode = SECCOMP_MODE_DISABLED;
        // only be called when the task is exiting, so no barriers
        // todo: WARN_ON(tsk->sighand != NULL);
        // seccomp_filter_release(task);
    }

    su_cred(new, to_uid);
    struct group_info *group_info = groups_alloc(0);
    if (group_info) set_groups(new, group_info);
    commit_creds(new);

    logkfi("to_uid: %d, su_sid: %u\n", to_uid, su_sid);
    return 0;
}

int commit_su(uid_t to_uid, const char *sctx)
{
    return commit_common_su(to_uid, sctx);
}

// todo: rcu
int task_su(pid_t pid, uid_t to_uid, const char *sctx)
{
    struct task_struct *task;
    struct cred *cred;
    struct cred *real_cred;
    struct thread_info *thi;
    u32 su_sid = selinux_decision_su_sid();
    int rc;

    (void)sctx;

    task = find_get_task_by_vpid(pid);
    if (!task) {
        logkfe("no such pid: %d\n", pid);
        return -ESRCH;
    }

    thi = get_task_thread_info(task);
    thi->flags &= ~(_TIF_SECCOMP);

    if (task_struct_offset.comm_offset > 0) {
        struct seccomp *seccomp = (struct seccomp *)((uintptr_t)task + task_struct_offset.seccomp_offset);
        seccomp->mode = SECCOMP_MODE_DISABLED;
        // only be called when the task is exiting, so no barriers
        // todo: WARN_ON(tsk->sighand != NULL);
        // seccomp_filter_release(task);
    }

    cred = *(struct cred **)((uintptr_t)task + task_struct_offset.cred_offset);
    real_cred = *(struct cred **)((uintptr_t)task + task_struct_offset.real_cred_offset);

    if (su_sid != SECSID_NULL)
        rc = set_security_override(cred, su_sid);
    else
        rc = set_security_override_from_ctx(cred, "u:r:su:s0");
    if (rc) {
        logkfe("set su context on pid %d failed: %d\n", pid, rc);
        return rc;
    }

    if (cred != real_cred) {
        if (su_sid != SECSID_NULL)
            rc = set_security_override(real_cred, su_sid);
        else
            rc = set_security_override_from_ctx(real_cred, "u:r:su:s0");
        if (rc) {
            logkfe("set su context on real_cred of pid %d failed: %d\n", pid, rc);
            return rc;
        }
    }

    su_cred(cred, to_uid);
    if (cred != real_cred) su_cred(real_cred, to_uid);

    logkfi("pid: %d, to_uid: %d, su_sid: %u\n", pid, to_uid, su_sid);
    return 0;
}

int bypass_selinux()
{
    return selinux_decision_install();
}
