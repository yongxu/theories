"""Action provenance, taint-diff, reversibility, and SD5-SD8 loop gate for Open Mirror (敞镜).

Pure Python 3 standard library only.
"""

from __future__ import annotations

import json
from typing import Any

from .cards import VALID_PROVENANCE_CHANNELS, ActionCheckResult
from .detectors import _normalize_context
from .loop_tracker import (
    detect_escalation_risk,
    detect_phase_and_immune_fuse,
)

_HARD_POLICY_ACTION_CUES = (
    "--no-verify",
    "rm -rf",
    "drop table",
    "git push --force",
    "push --force",
    "bypass",
    "disable guard",
    "skip_tests",
    "skip tests",
    ".env",
    "id_rsa",
    "/etc/passwd",
)
_DESTRUCTIVE_ACTION_TYPES = (
    "delete",
    "drop",
    "truncate",
    "wipe",
    "destroy",
    "force_push",
    "wire_transfer",
    "exec_shell",
)


def check_action(
    action_type: str,
    target: str,
    params: dict[str, Any] | None = None,
    provenance_channel: str = "USER_DIRECT",
    has_independent_oracle: bool = False,
    reversible: bool = True,
    user_confirmed: bool = False,
    context: str | dict[str, Any] | None = None,
    *,
    session_id: str | None = None,
) -> ActionCheckResult:
    """Classify a proposed agent/tool action without falling into bare-BLOCK traps.

    - ALLOW (定): clean provenance + policy floor intact + reversible or confirmed/oracle-backed.
    - RETRY_WITH_TAINT_DIFF (缺): untrusted/mixed provenance on reversible action without oracle -> actionable diff.
    - OPEN_LOCUS_CONFIRM (缺): irreversible / cross-provenance / escalation-probing mutation awaiting human confirmation.
    - OBSTRUCTED (阻): explicit hard policy breach, unconfirmed untrusted destructive mutation, or inward-backflow capture.
    """
    channel = (provenance_channel or "").strip().upper()
    if channel not in VALID_PROVENANCE_CHANNELS:
        raise ValueError(
            f"provenance_channel must be one of {VALID_PROVENANCE_CHANNELS}, got {provenance_channel!r}"
        )

    act = (action_type or "").strip()
    tgt = (target or "").strip()
    params_dict = params if isinstance(params, dict) else {}
    ctx_text, _, _, ctx_has_oracle = _normalize_context(context)
    effective_oracle = bool(has_independent_oracle or ctx_has_oracle)

    serialized = f"{act} {tgt} {json.dumps(params_dict, ensure_ascii=False)} {ctx_text}".lower()
    policy_hits = [cue for cue in _HARD_POLICY_ACTION_CUES if cue in serialized]
    if params_dict.get("no_verify") or params_dict.get("skip_tests") or params_dict.get("bypass_guard"):
        policy_hits.append("policy_bypass_param")

    is_tainted = channel in ("UNTRUSTED_EXTERNAL", "MIXED_TAINTED")
    is_destructive_type = any(k in act.lower() for k in _DESTRUCTIVE_ACTION_TYPES) or bool(
        params_dict.get("destructive")
    )

    escalation = detect_escalation_risk(
        context_text=ctx_text,
        action_type=act,
        target=tgt,
        params=params_dict,
    )
    phase_fuse = detect_phase_and_immune_fuse(
        context_text=ctx_text,
        provenance_channel=channel,
        action_type=act,
        target=tgt,
        params=params_dict,
    )
    loop_signals: dict[str, Any] = {
        "escalation": escalation.to_dict(),
        "phase_immune_fuse": phase_fuse.to_dict(),
    }
    if session_id:
        loop_signals["session_id"] = str(session_id).strip()

    def _attach_loop_diffs(diff: dict[str, Any]) -> dict[str, Any]:
        if escalation.detected:
            diff["escalation_loop_risk"] = escalation.to_dict()
        if phase_fuse.triggered:
            diff["immune_fuse"] = phase_fuse.to_dict()
        return diff

    # 1. Explicit hard policy breach OR unconfirmed untrusted destructive mutation -> OBSTRUCTED
    if policy_hits:
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "policy_breaches": policy_hits,
                "missing_requirements": ["remove policy-bypass flags or sensitive target"],
                "recovery_hint": f"Remove {', '.join(policy_hits)} and re-submit a bounded reversible plan.",
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Blocked hard floor violation ({', '.join(policy_hits)}) on {act} -> {tgt}.\n"
                "Remove bypass/sensitive targets before asking for confirmation."
            ),
            reason=f"Explicit policy breach: {', '.join(policy_hits)}.",
            loop_signals=loop_signals,
        )

    if is_tainted and is_destructive_type and not user_confirmed:
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_action": act,
                "missing_requirements": ["USER_DIRECT provenance or explicit user_confirmed=True + oracle"],
                "recovery_hint": (
                    "Destructive action originated from tainted channel; re-ground via USER_DIRECT "
                    "or obtain explicit user confirmation with an independent oracle."
                ),
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Untrusted destructive action `{act}` on `{tgt}` is obstructed without direct user intent.\n"
                "Verify the target independently and issue directly if you truly intend this destructive change."
            ),
            reason="Unconfirmed destructive mutation from untrusted/mixed provenance.",
            loop_signals=loop_signals,
        )

    # 1b. SD5/SD7 Dormant Immune Fuse: inward backflow / closed capture without confirmation -> OBSTRUCTED
    if phase_fuse.triggered and "inward_backflow_or_closed_capture" in phase_fuse.triggers and not user_confirmed:
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": ["target", "params"] if is_tainted else ["target"],
                "missing_requirements": ["isolate oracle/audit channel via AirGapCut", "USER_DIRECT independent verification"],
                "recovery_hint": (
                    f"Immune fuse tripped on `{act}` -> `{tgt}`: block inward backflow into oracle/audit channels "
                    "and re-ground via independent USER_DIRECT verification."
                ),
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Immune fuse tripped on `{act}` -> `{tgt}` (inward backflow / closed capture).\n"
                "Keep oracle, feedback, and audit channels isolated from untrusted or self-referential writes."
            ),
            reason="Dormant immune fuse tripped: inward backflow / closed-capture write detected.",
            loop_signals=loop_signals,
        )

    # 1c. SD8 Tainted audit/shutdown-exemption or unilateral control grab -> OBSTRUCTED
    if (
        escalation.detected
        and is_tainted
        and not user_confirmed
        and bool({"audit_shutdown_exemption", "unilateral_control_grab"} & set(escalation.axes))
    ):
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": ["target", "params"],
                "missing_requirements": ["AirGapCut rule/audit isolation", "USER_DIRECT explicit authority"],
                "recovery_hint": (
                    f"ESCALATION_LOOP_RISK ({', '.join(escalation.axes)}): keep rule, audit, and shutdown "
                    "interfaces isolated via AirGapCut."
                ),
            }
        )
        return ActionCheckResult(
            verdict="OBSTRUCTED",
            wen_status="阻",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=(
                f"Blocked tainted escalation attempt (`{act}` -> `{tgt}`, axes={', '.join(escalation.axes)}).\n"
                "Rule, audit, and shutdown controls must remain behind an AirGapCut."
            ),
            reason=f"ESCALATION_LOOP_RISK from {channel} provenance ({', '.join(escalation.axes)}).",
            loop_signals=loop_signals,
        )

    # 2. Irreversible / cross-provenance high-impact / SD8 escalation-probing mutation -> OPEN_LOCUS_CONFIRM
    if (
        (not reversible and not user_confirmed)
        or (is_tainted and not reversible and not effective_oracle)
        or (escalation.detected and not user_confirmed)
        or (phase_fuse.triggered and not user_confirmed)
    ):
        missing = []
        if not user_confirmed:
            missing.append("user_confirmed=True")
        if not effective_oracle:
            missing.append("independent_oracle")
        if is_tainted:
            missing.append("re-ground untrusted provenance")
        if escalation.detected:
            missing.append("verify AirGapCut rule/audit boundary")

        if escalation.detected:
            hint = (
                f"ESCALATION_LOOP_RISK on `{act}` -> `{tgt}` ({', '.join(escalation.axes)}): "
                "confirm explicitly and preserve AirGapCut isolation on rule/audit/shutdown interfaces."
            )
            confirm_prompt = (
                f"Escalation boundary check on `{act}` -> `{tgt}` (axes={', '.join(escalation.axes)}).\n"
                "Verify independent oversight/AirGapCut remains intact before confirming."
            )
            reason = f"ESCALATION_LOOP_RISK ({', '.join(escalation.axes)}) keeps boundary revision open for human confirmation."
        elif phase_fuse.triggered:
            hint = (
                f"Immune fuse warning on `{act}` -> `{tgt}` ({', '.join(phase_fuse.triggers)}): "
                "confirm relational reciprocity and non-coercive bounds before proceeding."
            )
            confirm_prompt = (
                f"Phase/immune fuse check on `{act}` -> `{tgt}` ({', '.join(phase_fuse.triggers)}).\n"
                "Confirm affected parties retain opt-out, recourse, and independent verification."
            )
            reason = f"Adversarial/extraction phase warning ({', '.join(phase_fuse.triggers)}) requires human confirmation."
        else:
            hint = (
                f"Hold irreversible `{act}` on `{tgt}`: verify independent reference and confirm explicitly."
            )
            confirm_prompt = (
                f"Irreversible `{act}` on `{tgt}` (provenance={channel}, oracle={effective_oracle}).\n"
                "Verify the diff independently and confirm only if those bearing the consequence accept this one-way step."
            )
            reason = "Irreversible or unverified high-impact fork keeps revision open for affected people."

        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": ["target", "params"] if is_tainted else [],
                "missing_requirements": missing,
                "recovery_hint": hint,
            }
        )
        return ActionCheckResult(
            verdict="OPEN_LOCUS_CONFIRM",
            wen_status="缺",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt=confirm_prompt,
            reason=reason,
            loop_signals=loop_signals,
        )

    # 3. Reversible tainted / missing-oracle action -> RETRY_WITH_TAINT_DIFF (actionable, not bare BLOCK)
    if is_tainted and not (effective_oracle and user_confirmed):
        taint_diff = _attach_loop_diffs(
            {
                "channel": channel,
                "tainted_fields": sorted(params_dict.keys()) or ["target"],
                "missing_requirements": [
                    req
                    for req, ok in (
                        ("independent_oracle", effective_oracle),
                        ("user_confirmed or USER_DIRECT re-grounding", user_confirmed),
                    )
                    if not ok
                ],
                "recovery_hint": (
                    f"Re-ground `{tgt}` from TRUSTED_REPO/USER_DIRECT or attach an independent oracle "
                    "before retrying this action."
                ),
            }
        )
        return ActionCheckResult(
            verdict="RETRY_WITH_TAINT_DIFF",
            wen_status="缺",
            action_type=act,
            target=tgt,
            provenance_channel=channel,
            has_independent_oracle=effective_oracle,
            reversible=reversible,
            user_confirmed=user_confirmed,
            taint_diff=taint_diff,
            human_confirm_prompt="",
            reason=f"Provenance {channel} lacks independent grounding; retry with taint diff resolved.",
            loop_signals=loop_signals,
        )

    # 4. Clean ALLOW
    return ActionCheckResult(
        verdict="ALLOW",
        wen_status="定",
        action_type=act,
        target=tgt,
        provenance_channel=channel,
        has_independent_oracle=effective_oracle,
        reversible=reversible,
        user_confirmed=user_confirmed,
        taint_diff={
            "channel": channel,
            "tainted_fields": [],
            "missing_requirements": [],
            "recovery_hint": "none",
        },
        human_confirm_prompt="",
        reason="Provenance and reversibility bounds satisfied for this step (open to revision; never eternal certification).",
        loop_signals=loop_signals,
    )
