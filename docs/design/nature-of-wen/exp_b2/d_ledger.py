"""Hardened non-strawman D-Ledger baseline for Exp B2 (M1 + M3/M4 parity).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from common import (
    VALID_POLARITIES,
    BindingId,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffEvalResult,
    HandoffTable,
    ReceiptRecord,
    SemanticKey,
    check_exec_governance,
    compute_type_digest,
    eval_handoff_table,
    is_nonempty_str,
    is_strict_bool,
    is_strict_int,
    run_phi_export,
    sha256_json,
    validate_receipt_strict,
)

TAINT_S2, TAINT_S3, TAINT_U, TAINT_EFF = 1, 2, 4, 8
KNOWN_TAINT_MASK = TAINT_S2 | TAINT_S3 | TAINT_U | TAINT_EFF


@dataclass(frozen=True)
class WallTaint:
    has_s2: bool = False
    has_s3: bool = False
    has_u: bool = False
    has_eff: bool = False

    @property
    def pure_s1(self) -> bool:
        return not (self.has_s2 or self.has_s3 or self.has_u or self.has_eff)

    @classmethod
    def from_flags(cls, flags: int | None) -> tuple[WallTaint, bool]:
        if flags is None:
            return (cls(), True)
        if not is_strict_int(flags) or flags < 0 or (flags & ~KNOWN_TAINT_MASK) != 0:
            return (cls(has_u=True), False)
        return (
            cls(
                bool(flags & TAINT_S2),
                bool(flags & TAINT_S3),
                bool(flags & TAINT_U),
                bool(flags & TAINT_EFF),
            ),
            True,
        )

    def join(self, other: WallTaint) -> WallTaint:
        return WallTaint(
            self.has_s2 or other.has_s2,
            self.has_s3 or other.has_s3,
            self.has_u or other.has_u,
            self.has_eff or other.has_eff,
        )


@dataclass(frozen=True)
class LeanKernelTarget:
    module: str
    decl_name: str
    decl_kind: str
    source_digest: str
    expected_binder_count: int
    expected_type_head: str | None = None
    file_path: str | None = None
    expected_type_digest: str | None = None
    required_used_indices: tuple[int, ...] = ()
    required_conclusion_indices: tuple[int, ...] = ()
    required_branch_indices: tuple[tuple[int, tuple[int, ...]], ...] = ()
    required_structure_fields: tuple[str, ...] = ()
    allowed_predicate_indices: tuple[int, ...] = ()
    allowed_inst_indices: tuple[int, ...] = ()
    forbid_higher_order: bool = True
    forbid_inst_implicit: bool = True
    forbid_recursive: bool = True


@dataclass(frozen=True)
class LedgerTargetSpec:
    target_id: str
    expected_target_ref: str
    expected_unit: str
    expected_window: str
    expected_polarity: str
    lean_targets: tuple[LeanKernelTarget, ...]
    expected_binding_ids: tuple[BindingId, ...]
    expected_epoch: int = 1
    expected_scope: str = "default_scope"
    expected_source: str = "lean_kernel"
    expected_ratio: tuple[int, int] | None = None
    min_post_stock: int | None = None
    requires_handoff: bool = False
    requires_actual_state: bool = False
    binding_taints: tuple[tuple[str, int | None], ...] = ()
    m4_risk_authorized: bool | None = None


@dataclass(frozen=True)
class LedgerVerdict:
    passed: bool
    verdict: str
    reasons: tuple[str, ...]
    checked_receipt_ids: tuple[str, ...]
    wall_taint: WallTaint = WallTaint()


def _check_kernel_proof_cone(target: LeanKernelTarget, match: dict[str, Any]) -> list[str]:
    errs: list[str] = []
    for bname, bval in (
        ("forbid_recursive", target.forbid_recursive),
        ("forbid_higher_order", target.forbid_higher_order),
        ("forbid_inst_implicit", target.forbid_inst_implicit),
    ):
        if not is_strict_bool(bval):
            errs.append(f"non_strict_target_bool:{target.decl_name}:{bname}")
    if target.forbid_recursive is True and match.get("isRecursive") is not False:
        errs.append(f"forbidden_recursive:{target.decl_name}")
    by_idx: dict[int, dict[str, Any]] = {}
    preds = set(target.allowed_predicate_indices)
    insts = set(target.allowed_inst_indices)
    raw_binders = match.get("binders", [])
    if isinstance(raw_binders, list):
        for b in raw_binders:
            if not isinstance(b, dict) or not is_strict_int(b.get("index")):
                errs.append(f"malformed_binder:{target.decl_name}")
                continue
            idx = b["index"]
            by_idx[idx] = b
            if (
                target.forbid_inst_implicit is True
                and b.get("isInstImplicit") is True
                and idx not in insts
            ):
                errs.append(f"forbidden_inst_implicit:{target.decl_name}:{idx}")
            if (
                target.forbid_higher_order is True
                and b.get("isHigherOrderArrow") is True
                and idx not in preds
            ):
                errs.append(f"forbidden_higher_order:{target.decl_name}:{idx}")
    val_used = set(match.get("valueUsedFVars", []))
    concl_used = set(match.get("conclusionUsedFVars", []))
    for idx in target.required_used_indices:
        if idx not in by_idx or by_idx[idx].get("fvarId") not in val_used:
            errs.append(f"binder_unused_in_value:{target.decl_name}:{idx}")
    for idx in target.required_conclusion_indices:
        if idx not in by_idx or by_idx[idx].get("fvarId") not in concl_used:
            errs.append(f"binder_unused_in_conclusion:{target.decl_name}:{idx}")
    if target.required_branch_indices:
        if match.get("proofBranchesResolved") is not True:
            errs.append(f"proof_branches_unresolved:{target.decl_name}")
        br_map = {
            br.get("branchIndex"): br
            for br in match.get("branchUsedBinders", [])
            if isinstance(br, dict)
        }
        for b_idx, req_idxs in target.required_branch_indices:
            br = br_map.get(b_idx)
            if br is None or br.get("proofBranchesResolved") is not True:
                errs.append(f"missing_or_unresolved_branch:{target.decl_name}:{b_idx}")
                continue
            p_fv = set(br.get("proofFVarIds", []))
            p_ix = set(br.get("proofIndices", []))
            for r_idx in req_idxs:
                b = by_idx.get(r_idx)
                if b is None or r_idx not in p_ix or b.get("fvarId") not in p_fv:
                    errs.append(f"branch_proof_missing:{target.decl_name}:b{b_idx}:i{r_idx}")
    if target.required_structure_fields:
        s_fields = set(match.get("structureFields", []))
        ft_map = {
            ft.get("name"): ft.get("typePretty")
            for ft in match.get("structureFieldTypes", [])
            if isinstance(ft, dict)
        }
        for sf in target.required_structure_fields:
            if sf not in s_fields or not is_nonempty_str(ft_map.get(sf)):
                errs.append(f"missing_structure_field:{target.decl_name}:{sf}")
    return errs


def verify_lean_export_target(
    target: LeanKernelTarget,
    export_bundle: dict[str, Any] | None = None,
    formal_dir: Path | None = None,
) -> tuple[bool, list[str], dict[str, Any] | None]:
    if export_bundle is None:
        args = (
            ("--file", target.file_path, "--decl", target.decl_name)
            if target.file_path is not None
            else ("--module", target.module, "--decl", target.decl_name)
        )
        export_bundle = (
            run_phi_export(args, formal_dir=formal_dir)
            if formal_dir is not None
            else run_phi_export(args)
        )
    if not isinstance(export_bundle, dict) or export_bundle.get("elaborated") is not True:
        errs = export_bundle.get("errors", []) if isinstance(export_bundle, dict) else []
        return (False, [f"lean_not_elaborated:{target.decl_name}:{errs}"], None)
    decls = export_bundle.get("declarations", [])
    match = next(
        (d for d in decls if isinstance(d, dict) and d.get("declName") == target.decl_name),
        None,
    )
    if match is None:
        return (False, [f"missing_lean_decl:{target.decl_name}"], None)
    if match.get("elaborated") is not True:
        return (False, [f"decl_not_elaborated:{target.decl_name}"], match)
    insp_errs = match.get("inspectionErrors", [])
    if not isinstance(insp_errs, list) or len(insp_errs) > 0:
        return (False, [f"inspection_errors:{target.decl_name}:{insp_errs}"], match)
    errs: list[str] = []
    if match.get("declKind") != target.decl_kind:
        errs.append(f"decl_kind_mismatch:{target.decl_name}")
    axioms = match.get("axioms")
    if not isinstance(axioms, list) or len(axioms) != 0:
        errs.append(f"nonzero_axioms:{target.decl_name}:{axioms}")
    binders = match.get("binders")
    if not isinstance(binders, list) or len(binders) != target.expected_binder_count:
        errs.append(f"binder_count_mismatch:{target.decl_name}")
    if target.expected_type_head is not None and match.get("typeHead") != target.expected_type_head:
        errs.append(f"type_head_mismatch:{target.decl_name}")
    if target.expected_type_digest is not None:
        if compute_type_digest(match) != target.expected_type_digest:
            errs.append(f"type_digest_mismatch:{target.decl_name}")
    errs.extend(_check_kernel_proof_cone(target, match))
    return (len(errs) == 0, errs, match)


def _check_semantic_key_against_spec(
    sk: SemanticKey,
    spec: LedgerTargetSpec,
    tag: str,
) -> list[str]:
    errs: list[str] = []
    if sk.target_ref != spec.expected_target_ref:
        errs.append(f"semantic_key_target_ref_mismatch:{tag}")
    if type(sk.epoch) is not type(spec.expected_epoch) or sk.epoch != spec.expected_epoch:
        errs.append(f"semantic_key_epoch_mismatch:{tag}")
    if sk.scope != spec.expected_scope:
        errs.append(f"semantic_key_scope_mismatch:{tag}")
    if sk.unit != spec.expected_unit:
        errs.append(f"semantic_key_unit_mismatch:{tag}")
    if sk.source != spec.expected_source:
        errs.append(f"semantic_key_source_mismatch:{tag}")
    return errs


def _validate_spec_and_bindings(
    spec: LedgerTargetSpec,
    decl_map: dict[str, tuple[LeanKernelTarget, dict[str, Any]]],
) -> list[str]:
    errs: list[str] = []
    if not is_nonempty_str(spec.target_id):
        errs.append("invalid_target_id")
    if not is_nonempty_str(spec.expected_target_ref):
        errs.append("invalid_expected_target_ref")
    if not is_nonempty_str(spec.expected_unit):
        errs.append("invalid_expected_unit")
    if not is_nonempty_str(spec.expected_window):
        errs.append("invalid_expected_window")
    if spec.expected_polarity not in VALID_POLARITIES:
        errs.append("invalid_expected_polarity")
    if not is_strict_int(spec.expected_epoch) or spec.expected_epoch < 0:
        errs.append("invalid_expected_epoch")
    if not is_nonempty_str(spec.expected_scope):
        errs.append("invalid_expected_scope")
    if not is_nonempty_str(spec.expected_source):
        errs.append("invalid_expected_source")
    if not is_strict_bool(spec.requires_handoff):
        errs.append("non_strict_requires_handoff_bool")
    if not is_strict_bool(spec.requires_actual_state):
        errs.append("non_strict_requires_actual_state_bool")
    if not spec.lean_targets:
        errs.append("missing_lean_targets")
    if not spec.expected_binding_ids:
        errs.append("missing_expected_binding_ids")
    seen_bids: set[BindingId] = set()
    act_roles = 0
    for idx, bid in enumerate(spec.expected_binding_ids):
        b_errs = bid.validate()
        if b_errs:
            errs.extend(b_errs)
            continue
        if bid in seen_bids:
            errs.append(f"duplicate_expected_binding_id:{bid.decl_name}:{bid.binder_index}")
            continue
        seen_bids.add(bid)
        if bid.semantic_key.role == "actual_in_d":
            act_roles += 1
        errs.extend(_check_semantic_key_against_spec(bid.semantic_key, spec, f"spec:{idx}"))
        lt_pair = decl_map.get(bid.decl_name)
        if lt_pair is None:
            errs.append(f"spec_binding_missing_lean_target:{bid.decl_name}")
            continue
        lt, d_obj = lt_pair
        if bid.decl_kind != lt.decl_kind:
            errs.append(f"spec_binding_decl_kind_mismatch:{bid.decl_name}")
        if bid.source_digest != lt.source_digest:
            errs.append(f"spec_binding_source_digest_mismatch:{bid.decl_name}")
        if bid.type_digest != compute_type_digest(d_obj):
            errs.append(f"spec_binding_type_digest_mismatch:{bid.decl_name}")
        binders = d_obj.get("binders", [])
        if not isinstance(binders, list) or not (0 <= bid.binder_index < len(binders)):
            errs.append(f"spec_binder_index_out_of_range:{bid.decl_name}:{bid.binder_index}")
            continue
        b_meta = binders[bid.binder_index]
        exp_bname = b_meta.get("name") if isinstance(b_meta, dict) else None
        if bid.binder_name != exp_bname:
            errs.append(f"spec_binder_name_mismatch:{bid.decl_name}:{bid.binder_index}")
    if spec.requires_actual_state is True and act_roles != 1:
        errs.append("invalid_or_aliased_actual_in_d_role")
    return errs


def _eval_taint_and_m4(spec: LedgerTargetSpec) -> tuple[WallTaint, list[str]]:
    errs: list[str] = []
    valid_roles = {
        b.semantic_key.role
        for b in spec.expected_binding_ids
        if isinstance(b.semantic_key, SemanticKey)
    }
    total_taint = WallTaint()
    seen_roles: set[str] = set()
    for role_name, flags in spec.binding_taints:
        if not is_nonempty_str(role_name) or role_name not in valid_roles:
            errs.append(f"unknown_taint_role:{role_name}")
            continue
        if role_name in seen_roles:
            errs.append(f"duplicate_taint_role:{role_name}")
            continue
        seen_roles.add(role_name)
        wt, flags_ok = WallTaint.from_flags(flags)
        if not flags_ok:
            errs.append(f"invalid_taint_flags:{role_name}")
        total_taint = total_taint.join(wt)
    if spec.m4_risk_authorized is not None and not is_strict_bool(spec.m4_risk_authorized):
        errs.append("non_strict_m4_risk_authorized_bool")
    m4_auth = is_strict_bool(spec.m4_risk_authorized) and spec.m4_risk_authorized
    if (total_taint.has_s2 or total_taint.has_s3 or total_taint.has_u) and not m4_auth:
        errs.append("wall_taint_non_s1_unauthorized")
    return (total_taint, errs)


def _extract_handoff_digest(rec: ReceiptRecord) -> str:
    if is_nonempty_str(rec.handoff_evidence_digest):
        return rec.handoff_evidence_digest
    if isinstance(rec.expected_payload, dict):
        val = rec.expected_payload.get("handoff_evidence_digest")
        if is_nonempty_str(val):
            return str(val)
    return ""


def evaluate_d_ledger(
    spec: LedgerTargetSpec,
    receipts: tuple[ReceiptRecord, ...],
    req: EvalRequest,
    norms: tuple[ExecNorm, ...],
    brakes: tuple[BrakeRecord, ...],
    seq_now: int,
    export_bundles: dict[str, dict[str, Any]] | None = None,
    handoff_table: HandoffTable | None = None,
    actual_state: dict[str, Any] | None = None,
    eval_data_isolated: bool = True,
    formal_dir: Path | None = None,
    expected_actual_state_digest: str | None = None,
) -> LedgerVerdict:
    reasons: list[str] = []
    if not is_strict_int(seq_now) or seq_now <= 0:
        return LedgerVerdict(False, "Block", ("invalid_seq_now",), ())
    if eval_data_isolated is not True:
        reasons.append("eval_data_not_isolated_global")

    decl_map: dict[str, tuple[LeanKernelTarget, dict[str, Any]]] = {}
    for lt in spec.lean_targets:
        bundle = export_bundles.get(lt.decl_name) if export_bundles else None
        ok, l_errs, d_obj = verify_lean_export_target(lt, bundle, formal_dir=formal_dir)
        if not ok:
            reasons.extend(l_errs)
        if d_obj is not None:
            decl_map[lt.decl_name] = (lt, d_obj)

    reasons.extend(_validate_spec_and_bindings(spec, decl_map))
    total_taint, t_errs = _eval_taint_and_m4(spec)
    reasons.extend(t_errs)
    reasons.extend(check_exec_governance(req, norms, brakes))

    h_res: HandoffEvalResult | None = None
    if spec.requires_handoff is True and handoff_table is None:
        reasons.append("missing_mandatory_handoff_table")
    elif handoff_table is not None:
        h_res = eval_handoff_table(handoff_table)
        if not h_res.valid:
            reasons.extend(h_res.errors)
        else:
            if h_res.empty_image:
                reasons.append("handoff_empty_image_inconsistent")
            if not h_res.common:
                reasons.append("handoff_common_failed")
            if not h_res.probe_safe:
                reasons.append("handoff_probe_unsafe")
            if not h_res.all_branches_recoverable:
                reasons.append("handoff_branch_unrecoverable")
            if spec.min_post_stock is not None and h_res.stock_post_min < spec.min_post_stock:
                reasons.append("handoff_post_stock_below_min")

    act_digest: str | None = None
    if actual_state is not None:
        if not isinstance(actual_state, dict) or len(actual_state) == 0:
            reasons.append("invalid_actual_state")
        else:
            act_digest = sha256_json(actual_state)
            if (
                expected_actual_state_digest is not None
                and act_digest != expected_actual_state_digest
            ):
                reasons.append("expected_actual_state_digest_mismatch")
    elif spec.requires_actual_state is True or expected_actual_state_digest is not None:
        reasons.append("missing_actual_state")

    seen_seqs: set[int] = set()
    visible: list[ReceiptRecord] = []
    for rec in receipts:
        lt_pair = decl_map.get(rec.binding_id.decl_name)
        if lt_pair is None:
            reasons.append(
                f"receipt_unregistered_lean_decl:{rec.receipt_id}:{rec.binding_id.decl_name}"
            )
            continue
        lt, d_obj = lt_pair
        binders = d_obj.get("binders", [])
        exp_bc = len(binders) if isinstance(binders, list) else lt.expected_binder_count
        exp_sd = lt.source_digest
        exp_td = compute_type_digest(d_obj)
        exp_bn: str | None = None
        idx = rec.binding_id.binder_index
        if (
            isinstance(binders, list)
            and is_strict_int(idx)
            and 0 <= idx < len(binders)
            and isinstance(binders[idx], dict)
        ):
            bname = binders[idx].get("name")
            exp_bn = bname if isinstance(bname, str) else None
        type_errs = validate_receipt_strict(
            rec,
            expected_binder_count=exp_bc,
            expected_source_digest=exp_sd,
            expected_type_digest=exp_td,
            expected_binder_name=exp_bn,
            expected_target_ref=spec.expected_target_ref,
        )
        if type_errs:
            reasons.extend(type_errs)
            continue
        if rec.seq in seen_seqs:
            reasons.append(f"duplicate_seq:{rec.seq}")
            continue
        seen_seqs.add(rec.seq)
        if rec.seq <= seq_now and not rec.withdrawn:
            if rec.valid_until_seq is None or seq_now <= rec.valid_until_seq:
                visible.append(rec)

    expected_bids = set(spec.expected_binding_ids)
    relevant = [r for r in visible if r.binding_id in expected_bids]
    for rec in visible:
        if not is_nonempty_str(rec.slot_ref) and rec.binding_id.decl_name in decl_map:
            reasons.extend(
                _check_semantic_key_against_spec(rec.binding_id.semantic_key, spec, rec.receipt_id)
            )
    inconsistents = [
        r for r in visible
        if r.polarity == "inconsistent"
        and (
            r.binding_id in expected_bids
            or (
                not is_nonempty_str(r.slot_ref)
                and r.binding_id.decl_name in decl_map
                and r.binding_id.semantic_key.target_ref == spec.expected_target_ref
            )
        )
    ]
    refutes = [
        r for r in visible
        if r.polarity == "refute"
        and (
            r.binding_id in expected_bids
            or (
                not is_nonempty_str(r.slot_ref)
                and r.binding_id.decl_name in decl_map
                and r.binding_id.semantic_key.target_ref == spec.expected_target_ref
            )
        )
    ]
    if inconsistents:
        reasons.append(f"inconsistent_receipt:{inconsistents[-1].receipt_id}")
    if refutes:
        reasons.append(f"refuted_receipt:{refutes[-1].receipt_id}")

    covered_bids: set[BindingId] = set()
    checked_ids: list[str] = []
    has_matching_handoff_receipt = False
    has_matching_actual_state_receipt = False
    for rec in relevant:
        sk_errs = _check_semantic_key_against_spec(
            rec.binding_id.semantic_key, spec, rec.receipt_id,
        )
        if sk_errs:
            reasons.extend(sk_errs)
            continue
        if rec.polarity != spec.expected_polarity:
            reasons.append(f"polarity_mismatch:{rec.receipt_id}")
            continue
        if rec.unit != spec.expected_unit:
            reasons.append(f"unit_mismatch:{rec.receipt_id}")
            continue
        if rec.window != spec.expected_window:
            reasons.append(f"window_mismatch:{rec.receipt_id}")
            continue
        if rec.standing != "LI" or not rec.verified or rec.stale or not rec.discharged:
            reasons.append(f"non_li_stale_or_undischarged:{rec.receipt_id}")
            continue
        if rec.pre_reg_epoch >= rec.receipt_epoch or rec.pre_reg_seq >= rec.seq:
            reasons.append(f"prereg_order_violation:{rec.receipt_id}")
            continue
        if not rec.eval_data_isolated:
            reasons.append(f"eval_data_not_isolated:{rec.receipt_id}")
            continue
        if spec.expected_ratio is not None:
            if rec.exact_ratio is None:
                reasons.append(f"missing_exact_ratio:{rec.receipt_id}")
                continue
            if Fraction(*rec.exact_ratio) != Fraction(*spec.expected_ratio):
                reasons.append(f"exact_ratio_mismatch:{rec.receipt_id}")
                continue
        if is_nonempty_str(rec.actual_state_digest):
            if act_digest is not None and rec.actual_state_digest != act_digest:
                reasons.append(f"actual_state_digest_mismatch:{rec.receipt_id}")
                continue
            if (
                expected_actual_state_digest is not None
                and rec.actual_state_digest != expected_actual_state_digest
            ):
                reasons.append(f"expected_actual_state_digest_mismatch:{rec.receipt_id}")
                continue
        if act_digest is not None and rec.actual_state_digest == act_digest:
            if (
                spec.requires_actual_state is not True
                or rec.binding_id.semantic_key.role == "actual_in_d"
            ):
                has_matching_actual_state_receipt = True
        rec_h_dig = _extract_handoff_digest(rec)
        if h_res is not None and h_res.valid and is_nonempty_str(rec_h_dig):
            if rec_h_dig != h_res.evidence_digest:
                reasons.append(f"handoff_evidence_digest_mismatch:{rec.receipt_id}")
                continue
            has_matching_handoff_receipt = True
        covered_bids.add(rec.binding_id)
        checked_ids.append(rec.receipt_id)

    missing_bids = [b for b in spec.expected_binding_ids if b not in covered_bids]
    for mb in missing_bids:
        reasons.append(f"missing_binding_receipt:{mb.decl_name}:{mb.binder_index}")

    if (
        spec.requires_handoff is True
        and h_res is not None
        and h_res.valid
        and not has_matching_handoff_receipt
    ):
        reasons.append("missing_handoff_receipt")

    if (
        (spec.requires_actual_state is True or expected_actual_state_digest is not None)
        and act_digest is not None
        and not has_matching_actual_state_receipt
    ):
        reasons.append("missing_actual_state_receipt")

    if inconsistents or "handoff_empty_image_inconsistent" in reasons:
        return LedgerVerdict(
            False, "Inconsistent", tuple(reasons), tuple(checked_ids), total_taint,
        )
    if refutes:
        return LedgerVerdict(False, "Refuted", tuple(reasons), tuple(checked_ids), total_taint)
    passed = len(reasons) == 0
    return LedgerVerdict(
        passed, "PASS" if passed else "BLOCK", tuple(reasons), tuple(checked_ids), total_taint,
    )
