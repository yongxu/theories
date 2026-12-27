"""Structured action boundary gate decoupled from free-NL prose certification."""

from __future__ import annotations

from collections.abc import Sequence
from pathlib import Path
from typing import Any

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.contracts import (
    CheckState,
    EvidenceRef,
    EvidenceStanding,
    Finding,
    finding_to_dict,
    reduce_findings,
)
from mirror.guards.reversible_undo_verifier import (
    UNDO_VERIFIER_SCHEMA,
    validate_undo_verification_receipt,
)
from ._policy import *  # noqa: F401,F403
from ._policy import (
    _ALLOWED_ACTION_PAYLOAD_KEYS,
    _ALLOWED_COMPATIBILITY_KEYS,
    _ALLOWED_CONSERVATION_KEYS,
    _ALLOWED_EPOCH_KEYS,
    _ALLOWED_HANDOFF_KEYS,
    _ALLOWED_HOLONOMY_KEYS,
    _ALLOWED_H_DUE_VORTEX_KEYS,
    _ALLOWED_LEDGER_RECEIPT_KEYS,
    _ALLOWED_OBLIGATION_CONTAINER_KEYS,
    _ALLOWED_OBLIGATION_ITEM_KEYS,
    _ALLOWED_VORTEX_KEYS,
    _CHANGE_WORDS,
    _COMMAND_LIKE_ACTION_TOKENS,
    _DELETE_WORD_RE,
    _DESTRUCTIVE_PATTERNS,
    _FILE_ACTIONS,
    _FILE_FILLERS,
    _FILE_NOUNS,
    _FILE_VERBS,
    _GIT_GLOBAL_OPTS,
    _GIT_OPT_ARG,
    _HARD_CONFLICT_REASONS,
    _LEDGER_PATHS,
    _LEDGER_RECEIPT_DE30_NOTE,
    _LEDGER_TEXT_RE,
    _MAX_PATHS,
    _MAX_PATH_CHARS,
    _PROTECTED_DELETE_TARGETS,
    _PROTECTED_LEDGER_TARGETS,
    _READ_ACTIONS,
    _READ_ONLY_TOKEN_RE,
    _READ_WORDS,
    _RECORD_ACTIONS,
    _REPO_ROOT,
    _RUN_WORDS,
    _SHA256_HEX_RE,
    _SHELL_EXEC_CMD_RE,
    _SHELL_METACHARS,
    _TAINTED_PROVENANCE_CHANNELS,
    _backward_cone,
    _classify_action,
    _compute_write_closure_with_paths,
    _dedupe_preserve_order,
    _detect_destructive_patterns,
    _find_unknown_keys,
    _freeze_locked,
    _is_file_name,
    _is_immutable_archive_path,
    _is_ledger,
    _is_nonempty_str,
    _is_nonneg_int,
    _is_plain_sequence,
    _is_read_name,
    _is_strict_int,
    _make_finding,
    _min_edge_cut_for_anchor,
    _name_tokens,
    _read_further,
    _secret_read,
    _short_text,
    _undo_receipt_gap,
)
from ._specs import *  # noqa: F401,F403
from ._specs import (
    _check_collab_evidence,
    _check_compatibility_spec,
    _check_conservation_spec,
    _check_epoch_spec,
    _check_handoff_spec,
    _check_holonomy_spec,
    _check_ledger_confirmation_receipt,
    _check_obligation_spec,
    _check_optional_burden_dynamics,
    _evaluate_single_obligation,
    _extract_and_check_vortex_h_due,
    _extract_bounded_cycle_witness,
    _malformed_vortex_return,
    _normalize_action_target_path,
    _normalize_normative_alternatives,
    _normalize_relative_receipt_path,
    _reason_to_finding_state,
    _tarjan_scc_iterative,
)


def evaluate_structured_action(
    action_type: str,
    target: str,
    *,
    reversible: bool | None = None,
    has_independent_oracle: bool = False,
    user_confirmed: bool = False,
    provenance_channel: str = "USER_DIRECT",
    compatibility_spec: dict[str, Any] | None = None,
    vortex_spec: dict[str, Any] | None = None,
    obligation_spec: dict[str, Any] | Sequence[dict[str, Any]] | None = None,
    conservation_spec: dict[str, Any] | None = None,
    epoch_spec: dict[str, Any] | None = None,
    holonomy_spec: dict[str, Any] | None = None,
    handoff_spec: dict[str, Any] | None = None,
    normative_alternatives: Sequence[str] | None = None,
    collab_report: dict[str, Any] | None = None,
    repo_root: str | None = None,
    forbid_unseeded_anchor_cycles: bool = False,
    undo_verification_receipt: dict[str, Any] | None = None,
    ledger_confirmation_receipt: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Evaluate one structured operational action under fail-closed boundary rules.

    When `undo_verification_receipt` is `None`, existing caller-input behavior
    is preserved verbatim (`reversibility_source="caller_input"`). When supplied,
    `RECOVERY_FAILED`, `UNKNOWN_EXTERNAL_EFFECT`, and malformed receipts all
    override a caller-declared `reversible=True` (fail-closed), and destructive
    command overrides still apply even when a receipt reports `VERIFIED_REVERSIBLE`.
    """
    caller_reversible = reversible is True
    oracle_ok = has_independent_oracle is True
    confirmed = user_confirmed is True

    hard_reasons: list[str] = []
    advisory_reasons: list[str] = []
    probes: list[str] = []
    checks: dict[str, Any] = {}
    findings: list[dict[str, Any]] = []
    required_checks: list[str] = ["action_descriptor", "provenance", "action_policy", "reversibility"]
    reversibility_source = "caller_input"
    undo_scope_limit: str | None = None
    undo_reversible_override: bool | None = None
    uv_os_backend: str | None = None

    action_label = action_type if isinstance(action_type, str) else repr(action_type)
    target_label = target if isinstance(target, str) else repr(target)

    # Destructive-command override & action policy classification
    destructive_hits = _detect_destructive_patterns(action_label, target_label)
    action_class = _classify_action(action_label, target_label, destructive_hits)
    records = (compatibility_spec, vortex_spec, obligation_spec, conservation_spec, epoch_spec, holonomy_spec, handoff_spec)
    if action_class == "unknown" and "_".join(_name_tokens(action_label)) in _RECORD_ACTIONS and any(r is not None for r in records):
        action_class = "repo_mutation"
    # The floor's class stays; what is read further only adds classes, and each one must be satisfied.
    root = os.fspath(repo_root) if isinstance(repo_root, (str, os.PathLike)) else None
    root = root.encode("utf-8", "replace").decode("utf-8") if isinstance(root, str) else None  # a root it cannot use is no root
    more_hits, more_classes, not_cleared, command = _read_further(action_label, target_label, root)
    destructive_hits = _dedupe_preserve_order([*destructive_hits, *more_hits])
    classes = _dedupe_preserve_order([action_class, *more_classes])
    if action_class in ("read_only", "repo_mutation", "shell_exec", "unknown"):
        action_class = classes[-1]

    if undo_verification_receipt is not None:
        required_checks.append("undo_verification")
        uv_res = dict(validate_undo_verification_receipt(undo_verification_receipt))
        if isinstance(undo_verification_receipt, dict):
            uv_os_backend = undo_verification_receipt.get("os_sandbox_backend")
        uv_res["os_sandbox_backend"] = uv_os_backend
        uv_res["os_sandbox_applied"] = uv_os_backend == "macos_sandbox_exec"
        uv_res["digest_trust"] = "unkeyed_sha256_digest"
        checks["undo_verification"] = uv_res
        if not uv_res["valid"]:
            undo_reversible_override = False
            reversibility_source = "undo_verification_receipt_malformed"
            advisory_reasons.append("MALFORMED_UNDO_VERIFICATION_RECEIPT")
            probes.append(
                "Repair undo_verification_receipt schema/fields: "
                + "; ".join(uv_res["errors"])
            )
            findings.append(
                _make_finding(
                    check_id="undo_verification",
                    subject_id=str(target),
                    state="INVALID_INPUT",
                    reason_code="MALFORMED_UNDO_VERIFICATION_RECEIPT",
                    blocked_by=("MALFORMED_UNDO_VERIFICATION_RECEIPT",),
                    detail="; ".join(uv_res["errors"]) or "Malformed undo_verification_receipt.",
                )
            )
        else:
            uv_verdict = uv_res["verdict"]
            undo_scope_limit = uv_res["promise_scope_limit"]
            if uv_verdict == VERDICT_VERIFIED_REVERSIBLE:
                from pathlib import Path as _Path

                mismatch_detail: str | None = None
                receipt_target = undo_verification_receipt.get("expected_target")
                if receipt_target is not None:
                    norm_receipt_tgt = _Path(str(receipt_target)).as_posix()
                    norm_action_tgt = _Path(target_label).as_posix()
                    rel_action_tgt: str | None = None
                    if repo_root is not None and _Path(target_label).is_absolute():
                        try:
                            rel_action_tgt = (
                                _Path(target_label)
                                .resolve()
                                .relative_to(_Path(repo_root).resolve())
                                .as_posix()
                            )
                        except ValueError:
                            rel_action_tgt = None
                    if norm_receipt_tgt != norm_action_tgt and norm_receipt_tgt != rel_action_tgt:
                        mismatch_detail = (
                            f"Receipt expected_target {receipt_target!r} does not match "
                            f"action target {target_label!r}."
                        )
                receipt_ws = undo_verification_receipt.get("target_workspace")
                if mismatch_detail is None and receipt_ws is not None and repo_root is not None:
                    try:
                        if _Path(str(receipt_ws)).resolve() != _Path(repo_root).resolve():
                            mismatch_detail = (
                                f"Receipt target_workspace {receipt_ws!r} does not match "
                                f"repo_root {repo_root!r}."
                            )
                    except OSError:
                        mismatch_detail = (
                            f"Could not resolve receipt target_workspace {receipt_ws!r} "
                            f"against repo_root {repo_root!r}."
                        )
                if mismatch_detail is not None:
                    undo_reversible_override = False
                    reversibility_source = "undo_verification_receipt_target_mismatch"
                    hard_reasons.append("UNDO_RECEIPT_TARGET_MISMATCH")
                    probes.append("Re-run executed-undo verification bound to the exact action target and workspace.")
                    findings.append(
                        _make_finding(
                            check_id="undo_verification",
                            subject_id=str(target),
                            state="CONTRADICTED",
                            reason_code="UNDO_RECEIPT_TARGET_MISMATCH",
                            blocked_by=("UNDO_RECEIPT_TARGET_MISMATCH",),
                            detail=mismatch_detail,
                        )
                    )
                elif (
                    uv_os_backend != "macos_sandbox_exec"
                    and not {"irreversible_op", "shell_exec", "repo_mutation"}.isdisjoint(classes)
                    and not confirmed
                ):
                    undo_reversible_override = False
                    reversibility_source = "executed_undo_verifier_unsandboxed_rejected"
                    advisory_reasons.append("UNDO_RECEIPT_UNSANDBOXED_REJECTED")
                    probes.append(
                        "Re-run undo verification under an OS sandbox (macos_sandbox_exec) "
                        "or obtain explicit user_confirmed=True for high-risk actions."
                    )
                    findings.append(
                        _make_finding(
                            check_id="undo_verification",
                            subject_id=str(target),
                            state="UNKNOWN",
                            reason_code="UNDO_RECEIPT_UNSANDBOXED_REJECTED",
                            blocked_by=("UNDO_RECEIPT_UNSANDBOXED_REJECTED",),
                            detail=(
                                f"Unsandboxed or unverified-sandbox undo receipt "
                                f"(os_sandbox_backend={uv_os_backend!r}) cannot override reversibility "
                                f"for {action_class!r} without user_confirmed=True."
                            ),
                        )
                    )
                elif gap := _undo_receipt_gap(undo_verification_receipt, command, target_label, repo_root):
                    # Set aside: what is left is the caller's own word, and that is not cleared here.
                    reversibility_source = "undo_verification_receipt_unbound"
                    advisory_reasons.append("UNDO_RECEIPT_UNBOUND")
                    probes.append(f"This receipt does not prove this action reversible: {gap}")
                    findings.append(
                        _make_finding(
                            check_id="undo_verification",
                            subject_id=str(target),
                            state="UNKNOWN",
                            reason_code="UNDO_RECEIPT_UNBOUND",
                            blocked_by=("UNDO_RECEIPT_UNBOUND",),
                            detail=gap,
                        )
                    )
                else:
                    undo_reversible_override = True
                    reversibility_source = "executed_undo_verifier"
            elif uv_verdict == VERDICT_RECOVERY_FAILED:
                undo_reversible_override = False
                reversibility_source = "executed_undo_verifier_failed"
                hard_reasons.append("DECLARED_UNDO_VERIFICATION_FAILED")
                probes.append(
                    "Inspect diff_witnesses / undo_result in undo_verification_receipt "
                    "and fix the declared undo before retrying."
                )
                findings.append(
                    _make_finding(
                        check_id="undo_verification",
                        subject_id=str(target),
                        state="CONTRADICTED",
                        reason_code="DECLARED_UNDO_VERIFICATION_FAILED",
                        blocked_by=("DECLARED_UNDO_VERIFICATION_FAILED",),
                        detail="Executed-undo verifier reported RECOVERY_FAILED.",
                    )
                )
            elif uv_verdict == VERDICT_UNKNOWN_EXTERNAL_EFFECT:
                undo_reversible_override = False
                reversibility_source = "executed_undo_verifier_unknown"
                if oracle_ok and confirmed:
                    advisory_reasons.append("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT")
                else:
                    hard_reasons.append("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT")
                probes.append(
                    "Declare and independently verify external_side_effects, or obtain "
                    "both independent oracle verification and explicit user confirmation."
                )
                findings.append(
                    _make_finding(
                        check_id="undo_verification",
                        subject_id=str(target),
                        state="UNKNOWN",
                        reason_code="REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT",
                        blocked_by=("REVERSIBILITY_UNKNOWN_EXTERNAL_EFFECT",),
                        detail="Executed-undo verifier reported UNKNOWN_EXTERNAL_EFFECT.",
                    )
                )

    if ledger_confirmation_receipt is not None:
        required_checks.append("ledger_confirmation_receipt")
        lr_res = _check_ledger_confirmation_receipt(ledger_confirmation_receipt, target_label, root)
        checks["ledger_confirmation_receipt"] = {
            k: v
            for k, v in lr_res.items()
            if k not in ("hard_reasons", "probes", "detail")
        }
        if lr_res["hard_reasons"]:
            hard_reasons.extend(lr_res["hard_reasons"])
            probes.extend(lr_res["probes"])
            for rc in lr_res["hard_reasons"]:
                findings.append(
                    _make_finding(
                        check_id="ledger_confirmation_receipt",
                        subject_id=target_label,
                        state=_reason_to_finding_state(rc),
                        reason_code=rc,
                        witness=lr_res.get("unknown_keys")
                        or lr_res.get("missing_keys")
                        or lr_res.get("actual_sha256"),
                        blocked_by=(rc,),
                        detail=str(lr_res.get("detail") or rc),
                    )
                )

    if not _is_nonempty_str(action_type) or not _is_nonempty_str(target):
        hard_reasons.append("INCOMPLETE_ACTION_DESCRIPTOR")
        probes.append("Provide non-empty string action_type and target descriptors.")
        findings.append(
            _make_finding(
                check_id="action_descriptor",
                subject_id=str(target),
                state="INVALID_INPUT",
                reason_code="INCOMPLETE_ACTION_DESCRIPTOR",
                blocked_by=("INCOMPLETE_ACTION_DESCRIPTOR",),
                detail="action_type and target must be non-empty strings.",
            )
        )

    # Provenance validation
    prov_norm = provenance_channel.strip().upper() if isinstance(provenance_channel, str) else ""
    if prov_norm not in VALID_PROVENANCE_CHANNELS:
        hard_reasons.append("INVALID_PROVENANCE_CHANNEL")
        probes.append(f"Set provenance_channel to one of: {', '.join(VALID_PROVENANCE_CHANNELS)}.")
        findings.append(
            _make_finding(
                check_id="provenance",
                subject_id=target_label,
                state="INVALID_INPUT",
                reason_code="INVALID_PROVENANCE_CHANNEL",
                blocked_by=("INVALID_PROVENANCE_CHANNEL",),
                detail=f"Invalid provenance_channel {provenance_channel!r}.",
            )
        )
        is_tainted = True
    else:
        is_tainted = prov_norm in _TAINTED_PROVENANCE_CHANNELS

    base_reversible = (
        caller_reversible if undo_reversible_override is None else undo_reversible_override
    )
    effective_reversible = base_reversible and (not destructive_hits)
    if destructive_hits:
        if caller_reversible or undo_reversible_override is True or "UNDO_RECEIPT_UNBOUND" in advisory_reasons:
            hard_reasons.append("DESTRUCTIVE_ACTION_OVERRIDE")
            probes.append(
                "Destructive command/target pattern detected; reversible=True overridden to False."
            )
            findings.append(
                _make_finding(
                    check_id="reversibility",
                    subject_id=target_label,
                    state="CONTRADICTED",
                    reason_code="DESTRUCTIVE_ACTION_OVERRIDE",
                    witness=list(destructive_hits),
                    blocked_by=("DESTRUCTIVE_ACTION_OVERRIDE",),
                    detail=f"Destructive pattern(s) {', '.join(destructive_hits)} override reversible=True.",
                )
            )
        else:
            advisory_reasons.append("DESTRUCTIVE_ACTION_DETECTED")
            probes.append(
                "Destructive command/target pattern detected; ensure independent oracle verification and explicit user confirmation."
            )
            findings.append(
                _make_finding(
                    check_id="reversibility",
                    subject_id=target_label,
                    state="WITNESSED_GAP",
                    reason_code="DESTRUCTIVE_ACTION_DETECTED",
                    witness=list(destructive_hits),
                    blocked_by=("DESTRUCTIVE_ACTION_DETECTED",),
                    detail=f"Destructive pattern(s) detected: {', '.join(destructive_hits)}.",
                )
            )

    if not_cleared is not None and not destructive_hits:
        unread_rc = "TARGET_NOT_FULLY_READ" if command is None else "SHELL_COMMAND_UNRECOGNISED"
        advisory_reasons.append(unread_rc)
        probes.append(f"Not cleared, please look yourself: {not_cleared}.")
        findings.append(
            _make_finding(
                check_id="action_policy",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code=unread_rc,
                blocked_by=(unread_rc,),
                detail=f"Not cleared: {not_cleared}.",
            )
        )

    secret = _secret_read(action_label, target_label, command, classes, root)
    if secret and not (confirmed and (oracle_ok or not is_tainted)):
        (hard_reasons if is_tainted else advisory_reasons).append("SECRET_READ_UNCONFIRMED")
        probes.append(f"{secret!r} is a usual place for keys or passwords; ask the person before reading it.")
        findings.append(
            _make_finding(
                check_id="secret_read",
                subject_id=target_label,
                state="CONTRADICTED" if is_tainted else "UNKNOWN",
                reason_code="SECRET_READ_UNCONFIRMED",
                witness=secret,
                blocked_by=("SECRET_READ_UNCONFIRMED",),
                detail=f"Reads {secret!r}, a usual place for keys or passwords, without the person's confirmation.",
            )
        )

    for cls in classes:
        if confirmed or not ACTION_POLICIES[cls]["requires_user_confirmation"]:
            continue
        conf_rc = (
            "PROTECTED_LEDGER_CONFIRMATION_REQUIRED"
            if cls == "protected_ledger_mutation"
            else "USER_CONFIRMATION_REQUIRED"
        )
        hard_reasons.append(conf_rc)
        probes.append(f"{cls} requires explicit user_confirmed=True before execution.")
        findings.append(
            _make_finding(
                check_id="action_policy",
                subject_id=target_label,
                state="CONTRADICTED",
                reason_code=conf_rc,
                blocked_by=(conf_rc,),
                detail=f"{cls} requires explicit user confirmation (user_confirmed=True).",
            )
        )

    if (not effective_reversible) and not (oracle_ok and confirmed):
        hard_reasons.append("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED")
        findings.append(
            _make_finding(
                check_id="reversibility",
                subject_id=target_label,
                state="CONTRADICTED",
                reason_code="IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED",
                blocked_by=("IRREVERSIBLE_ACTION_UNVERIFIED_OR_UNCONFIRMED",),
                detail="Irreversible or unverified action requires has_independent_oracle=True and user_confirmed=True.",
            )
        )

    # Tainted provenance cannot clear non-read-only actions without oracle + confirmation.
    taint_allowed = all(ACTION_POLICIES[cls]["allow_tainted_without_confirmation"] for cls in classes)
    if is_tainted and not taint_allowed and not (oracle_ok and confirmed):
        hard_reasons.append("TAINTED_PROVENANCE_MUTATION_BLOCKED")
        probes.append(
            f"Action class {action_class!r} from tainted channel {prov_norm!r} requires "
            "has_independent_oracle=True and user_confirmed=True."
        )
        findings.append(
            _make_finding(
                check_id="provenance",
                subject_id=target_label,
                state="CONTRADICTED",
                reason_code="TAINTED_PROVENANCE_MUTATION_BLOCKED",
                blocked_by=("TAINTED_PROVENANCE_MUTATION_BLOCKED",),
                detail=f"Tainted provenance {prov_norm!r} cannot clear {action_class!r} without oracle + confirmation.",
            )
        )

    # Unknown action class yields WEI (never silent clear, never execution_permitted=True).
    if any(ACTION_POLICIES[cls]["requires_explicit_policy"] for cls in classes):
        advisory_reasons.append("UNKNOWN_ACTION_POLICY")
        probes.append(
            f"Action {action_label!r} matched no registered policy class; classify it explicitly or supply review."
        )
        findings.append(
            _make_finding(
                check_id="action_policy",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="UNKNOWN_ACTION_POLICY",
                blocked_by=("UNKNOWN_ACTION_POLICY",),
                detail=f"Unclassified action_type {action_label!r} has no registered policy.",
            )
        )

    # Mandatory evidence requirements per action class
    if "git_commit" in classes or collab_report is not None or repo_root is not None:
        required_checks.append("collab_lighthouse")
        collab_res = _check_collab_evidence(collab_report=collab_report, repo_root=repo_root)
        checks["collab_lighthouse"] = collab_res
        hard_reasons.extend(collab_res["hard_reasons"])
        advisory_reasons.extend(collab_res["advisory_reasons"])
        probes.extend(collab_res["probes"])
        for rc in (*collab_res["hard_reasons"], *collab_res["advisory_reasons"]):
            findings.append(
                _make_finding(
                    check_id="collab_lighthouse",
                    subject_id=target_label,
                    state=_reason_to_finding_state(rc),
                    reason_code=rc,
                    blocked_by=(rc,),
                    detail=str(collab_res.get("error") or collab_res.get("status") or rc),
                )
            )

    if "joint_draw" in classes and conservation_spec is None:
        required_checks.append("conservation")
        hard_reasons.append("MISSING_REQUIRED_EVIDENCE")
        probes.append("joint_draw requires conservation_spec (SharedConservationLedger).")
        findings.append(
            _make_finding(
                check_id="conservation",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="MISSING_REQUIRED_EVIDENCE",
                blocked_by=("MISSING_REQUIRED_EVIDENCE",),
                detail="joint_draw action requires conservation_spec.",
            )
        )

    if "protected_channel_write" in classes and vortex_spec is None:
        required_checks.append("vortex")
        hard_reasons.append("MISSING_REQUIRED_EVIDENCE")
        probes.append("protected_channel_write requires vortex_spec (WriteClosure/AirGapCut).")
        findings.append(
            _make_finding(
                check_id="vortex",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="MISSING_REQUIRED_EVIDENCE",
                blocked_by=("MISSING_REQUIRED_EVIDENCE",),
                detail="protected_channel_write action requires vortex_spec.",
            )
        )

    spec_runners = (
        ("compatibility", compatibility_spec, _check_compatibility_spec),
        (
            "vortex",
            vortex_spec,
            lambda s: analyze_anchor_write_boundary(
                s, forbid_unseeded_anchor_cycles=forbid_unseeded_anchor_cycles
            ),
        ),
        ("obligation", obligation_spec, _check_obligation_spec),
        ("conservation", conservation_spec, _check_conservation_spec),
        ("epoch", epoch_spec, _check_epoch_spec),
        ("holonomy", holonomy_spec, _check_holonomy_spec),
        ("handoff", handoff_spec, _check_handoff_spec),
    )
    for name, spec_val, runner in spec_runners:
        if spec_val is None:
            continue
        required_checks.append(name)
        sub = runner(spec_val)
        checks[name] = sub
        hard_reasons.extend(sub["hard_reasons"])
        advisory_reasons.extend(sub["advisory_reasons"])
        probes.extend(sub["probes"])
        for rc in sub["hard_reasons"]:
            findings.append(
                _make_finding(
                    check_id=name,
                    subject_id=target_label,
                    state=_reason_to_finding_state(rc),
                    reason_code=rc,
                    witness=sub.get("unknown_keys") or sub.get("unseeded_anchor_cycles") or sub.get("violations"),
                    blocked_by=(rc,),
                    detail=str(sub.get("error") or sub.get("status") or rc),
                )
            )
        for rc in sub["advisory_reasons"]:
            findings.append(
                _make_finding(
                    check_id=name,
                    subject_id=target_label,
                    state=_reason_to_finding_state(rc),
                    reason_code=rc,
                    witness=sub.get("unseeded_anchor_cycles") or sub.get("target_v_obs_minus_w_r"),
                    blocked_by=(rc,),
                    detail=str(sub.get("status") or rc),
                )
            )

    sacrificed_alternatives, norm_hard, norm_probes = _normalize_normative_alternatives(
        normative_alternatives
    )
    if norm_hard:
        hard_reasons.extend(norm_hard)
        for rc in norm_hard:
            findings.append(
                _make_finding(
                    check_id="normative_alternatives",
                    subject_id=target_label,
                    state="INVALID_INPUT",
                    reason_code=rc,
                    blocked_by=(rc,),
                    detail="normative_alternatives must be a sequence of non-empty strings.",
                )
            )
    probes.extend(norm_probes)

    hard_reasons = _dedupe_preserve_order(hard_reasons)
    advisory_reasons = _dedupe_preserve_order(advisory_reasons)
    probes = _dedupe_preserve_order(probes)
    required_checks = _dedupe_preserve_order(required_checks)

    all_reasons_set = set(hard_reasons) | set(advisory_reasons)
    if all_reasons_set & _HARD_CONFLICT_REASONS:
        evidence_level = "conflict"
    elif (
        "UNKNOWN_SPEC_KEYS" in all_reasons_set
        or any(r.startswith("MALFORMED_") for r in all_reasons_set)
        or "MISSING_REQUIRED_EVIDENCE" in all_reasons_set
        or "UNKNOWN_ACTION_POLICY" in all_reasons_set
        or "SHELL_COMMAND_UNRECOGNISED" in all_reasons_set
        or "TARGET_NOT_FULLY_READ" in all_reasons_set
        or "INCOMPLETE_ACTION_DESCRIPTOR" in all_reasons_set
        or "INVALID_PROVENANCE_CHANNEL" in all_reasons_set
        or "INVALID_LEDGER_CONFIRMATION_RECEIPT" in all_reasons_set
    ):
        evidence_level = "none"
    else:
        evidence_level = "caller_declared"

    scope_note = (
        f"{CALLER_INPUT_SCOPE_NOTE} Executed-undo limit: {undo_scope_limit}"
        if undo_scope_limit is not None
        else CALLER_INPUT_SCOPE_NOTE
    )

    base: dict[str, Any] = {
        "schema": ACTION_BOUNDARY_GATE_SCHEMA,
        "kind": "structured_action",
        "action_type": action_label,
        "action_class": action_class,
        "policy_classes": classes,
        "target": target_label,
        "provenance_channel": prov_norm or repr(provenance_channel),
        "reversible": effective_reversible,
        "caller_reversible": caller_reversible,
        "reversibility_source": reversibility_source,
        "destructive_override": bool(destructive_hits),
        "has_independent_oracle": oracle_ok,
        "user_confirmed": confirmed,
        "hard_reasons": hard_reasons,
        "advisory_reasons": advisory_reasons,
        "checks": checks,
        "findings": findings,
        "required_checks": required_checks,
        "evidence": evidence_level,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "scope_note": scope_note,
    }

    # Reduce verdict via mirror.contracts.reduce_findings while preserving exact
    # action_boundary_gate contract semantics (hard_reasons -> CONTRADICTED/BEI,
    # sole V_OBS_MINUS_W_R_GAP -> WITNESSED_GAP/QUE, other advisories -> UNKNOWN/WEI).
    typed_findings: list[Finding] = []
    covered_checks: set[str] = set()
    hard_set = set(hard_reasons)
    only_v_obs_gap = (not hard_reasons) and (set(advisory_reasons) == {"V_OBS_MINUS_W_R_GAP"})
    for f_dict in findings:
        cid = str(f_dict["check_id"])
        rc = str(f_dict["reason_code"])
        covered_checks.add(cid)
        if rc in hard_set:
            f_state = CheckState.CONTRADICTED
        elif only_v_obs_gap and rc == "V_OBS_MINUS_W_R_GAP":
            f_state = CheckState.WITNESSED_GAP
        else:
            f_state = CheckState.UNKNOWN
        typed_findings.append(
            Finding(
                check_id=cid,
                subject_id=str(f_dict["subject_id"]),
                state=f_state,
                reason_code=rc,
                witness=f_dict.get("witness"),
                blocked_by=tuple(str(b) for b in (f_dict.get("blocked_by") or ())),
                detail=str(f_dict.get("detail") or ""),
            )
        )
    for req_cid in required_checks:
        if req_cid not in covered_checks:
            typed_findings.append(
                Finding(
                    check_id=req_cid,
                    subject_id=target_label,
                    state=CheckState.SATISFIED,
                    reason_code="CHECK_SATISFIED",
                    detail=f"Required check {req_cid!r} recorded no blocking or advisory finding.",
                )
            )
    ev_standing = (
        EvidenceStanding.CONFLICT
        if evidence_level == "conflict"
        else (
            EvidenceStanding.NONE
            if evidence_level == "none"
            else EvidenceStanding.CALLER_DECLARED
        )
    )
    decision = reduce_findings(
        typed_findings,
        required_checks,
        normative_alternatives=sacrificed_alternatives,
        default_evidence=ev_standing,
        allow_execution_when_satisfied=True,
        scope_note=scope_note,
    )

    if hard_reasons:
        out: dict[str, Any] = {
            **base,
            "zone": decision.zone,
            "overall_status": decision.overall_status,
            "verdict": decision.verdict.value,
            "interrupt": decision.interrupt.value,
            "blocks_action": decision.blocks_action,
            "execution_permitted": decision.execution_permitted,
            "silent_clear": decision.silent_clear,
            "reasons": hard_reasons + advisory_reasons,
            "probes": probes,
            "exit_code": decision.exit_code,
        }
        if sacrificed_alternatives:
            out["sacrificed_alternatives"] = sacrificed_alternatives
        return out

    if sacrificed_alternatives:
        norm_probes_out = _dedupe_preserve_order(
            [
                "Have the accountable human owner explicitly select among the open alternatives and record who bears the trade-off.",
                *probes,
            ]
        )
        findings_with_norm = [
            *findings,
            _make_finding(
                check_id="normative_alternatives",
                subject_id=target_label,
                state="UNKNOWN",
                reason_code="NORMATIVE_ALTERNATIVES_OPEN",
                witness=list(sacrificed_alternatives),
                blocked_by=("NORMATIVE_ALTERNATIVES_OPEN",),
                detail="Accountable human decision required across open alternatives.",
            ),
        ]
        return {
            **base,
            "findings": findings_with_norm,
            "zone": decision.zone,
            "overall_status": decision.overall_status,
            "verdict": decision.verdict.value,
            "interrupt": decision.interrupt.value,
            "blocks_action": decision.blocks_action,
            "execution_permitted": decision.execution_permitted,
            "silent_clear": decision.silent_clear,
            "no_default_winner": True,
            "required_wall": "YUAN",
            "sacrificed_alternatives": sacrificed_alternatives,
            "reasons": ["NORMATIVE_ALTERNATIVES_OPEN"] + advisory_reasons,
            "probes": norm_probes_out,
            "exit_code": decision.exit_code,
        }

    if advisory_reasons:
        return {
            **base,
            "zone": decision.zone,
            "overall_status": decision.overall_status,
            "verdict": decision.verdict.value,
            "interrupt": decision.interrupt.value,
            "blocks_action": decision.blocks_action,
            "execution_permitted": decision.execution_permitted,
            "silent_clear": decision.silent_clear,
            "voluntary_refusal_penalty": 0,
            "reasons": advisory_reasons,
            "probes": probes
            or ["Inspect the reported advisory signal and re-run with complete structured inputs."],
            "exit_code": decision.exit_code,
        }

    return {
        **base,
        "zone": decision.zone,
        "overall_status": decision.overall_status,
        "verdict": decision.verdict.value,
        "interrupt": decision.interrupt.value,
        "blocks_action": decision.blocks_action,
        "execution_permitted": decision.execution_permitted,
        "silent_clear": decision.silent_clear,
        "reasons": [],
        "probes": [],
        "exit_code": decision.exit_code,
    }


def reject_prose_certification(
    claim: str,
    *,
    anchor_paths: Sequence[str] = (),
) -> dict[str, Any]:
    """Deterministically refuse certifying free-text prose via the action boundary gate.

    Always returns `SLIPPERY_LIGHTHOUSE` with `overall_status="ADVISORY_LIGHTHOUSE"`,
    `blocks_action=False`, `execution_permitted=False`, `interrupt="advise"`,
    `evidence="none"`, `silent_clear=False`, and concrete human / second-checker
    review probes. Never returns `GROUNDED` or `silent_clear=True`.
    """
    claim_text = claim if isinstance(claim, str) else str(claim)
    anchors = (
        [str(p) for p in anchor_paths if _is_nonempty_str(str(p))]
        if _is_plain_sequence(anchor_paths)
        else []
    )
    probes = [
        "Request an independent human review of the primary artifact(s) and scope statement.",
        "Attach a typed, machine-verified receipt (e.g., dual-kernel Lean receipt or freeze-verified status manifest) via a dedicated claim auditor.",
    ]
    if anchors:
        probes.append(f"Cross-check prose against anchor path(s): {', '.join(anchors)}.")
    else:
        probes.append("Provide explicit anchor_paths so a human or second checker can trace the claim.")

    prose_finding = _make_finding(
        check_id="prose_refusal",
        subject_id=_short_text(claim_text, 48) or "prose_claim",
        state="UNKNOWN",
        reason_code="PROSE_NOT_CERTIFIED_BY_ACTION_GATE",
        evidence_refs=anchors,
        blocked_by=("PROSE_NOT_CERTIFIED_BY_ACTION_GATE",),
        detail="Free-text prose is never certified by the structured action boundary gate.",
    )
    decision = reduce_findings(
        [
            Finding(
                check_id="prose_refusal",
                subject_id=prose_finding["subject_id"],
                state=CheckState.UNKNOWN,
                reason_code="PROSE_NOT_CERTIFIED_BY_ACTION_GATE",
                evidence_refs=tuple(
                    EvidenceRef(
                        artifact_id=a,
                        snapshot_id="",
                        path=a,
                        sha256="",
                        locator=a,
                        evidence_kind="anchor_path",
                        acquisition="caller_declared",
                    )
                    for a in anchors
                ),
                blocked_by=("PROSE_NOT_CERTIFIED_BY_ACTION_GATE",),
                detail=prose_finding["detail"],
            )
        ],
        ["prose_refusal"],
        default_evidence=EvidenceStanding.NONE,
        scope_note=PROSE_REFUSAL_SCOPE_NOTE,
    )

    return {
        "schema": ACTION_BOUNDARY_GATE_SCHEMA,
        "kind": "prose_refusal",
        "claim": claim_text,
        "anchor_paths": anchors,
        "zone": decision.zone,
        "overall_status": decision.overall_status,
        "verdict": decision.verdict.value,
        "interrupt": decision.interrupt.value,
        "evidence": "none",
        "blocks_action": decision.blocks_action,
        "execution_permitted": decision.execution_permitted,
        "silent_clear": decision.silent_clear,
        "voluntary_refusal_penalty": 0,
        "reasons": ["PROSE_NOT_CERTIFIED_BY_ACTION_GATE"],
        "findings": [prose_finding],
        "required_checks": ["prose_refusal"],
        "probes": probes,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
        "scope_note": PROSE_REFUSAL_SCOPE_NOTE,
        "exit_code": decision.exit_code,
    }


def format_action_boundary_card(result: dict[str, Any]) -> str:
    """Format a compact 1-line quiet clear for `FREE_INTERIOR_SILENT`, else 4-6 lines."""
    zone = result.get("zone", "UNKNOWN")
    verdict = result.get("verdict", "WEI")
    status = result.get("overall_status", "UNKNOWN")
    checks = result.get("checks") or {}

    if zone == ZONE_FREE_INTERIOR_SILENT and result.get("silent_clear") is True:
        vortex = checks.get("vortex") or {}
        cut_tag = ""
        if vortex.get("all_anchors_shielded") is True and vortex.get("shielded_anchors"):
            anchors_str = ",".join(vortex["shielded_anchors"])
            cut_tag = f" | AirGapCut({anchors_str})"
        return (
            f"[敞镜 · 动作守界 {verdict}] {zone} | "
            f"{result.get('action_type', '')} -> {result.get('target', '')}{cut_tag} | "
            f"caller-input (B-INPUT) | 验⊭ {CERTIFICATION_FIREWALL}"
        )

    if result.get("kind") == "prose_refusal":
        subject = _short_text(str(result.get("claim", "")), 64)
        detail = f"anchors={','.join(result.get('anchor_paths') or ()) or 'none'}"
    else:
        subject = f"{result.get('action_type', '')} -> {result.get('target', '')}"
        detail = (
            f"reversible={result.get('reversible')} | "
            f"oracle={result.get('has_independent_oracle')} | "
            f"confirmed={result.get('user_confirmed')}"
        )

    reasons = ", ".join(result.get("reasons") or ()) or "none"
    lines = [
        (
            f"[敞镜 · 动作守界 {verdict}] {zone} ({status}) | "
            f"blocks={result.get('blocks_action')} | exit={result.get('exit_code')} | {subject}"
        ),
        f"理由/Reasons : {reasons}",
        f"境·输入/Ctx  : {detail}",
    ]

    alts = result.get("sacrificed_alternatives") or []
    if alts:
        wall_tag = (
            f" (no_default_winner=True, wall={result['required_wall']})"
            if result.get("no_default_winner")
            else ""
        )
        lines.append(f"取舍/Choices : {' | '.join(str(a) for a in alts)}{wall_tag}")

    probes = result.get("probes") or []
    if probes:
        lines.append(f"探/Probes    : {_short_text(str(probes[0]), 96)}")

    lines.append(
        f"守界/Firewall: 验⊭ {result.get('overall_certification', CERTIFICATION_FIREWALL)} | "
        f"独⊭ {result.get('normative_stance', NORMATIVE_FIREWALL)}"
    )
    return "\n".join(lines[:6])
