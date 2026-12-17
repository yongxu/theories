"""Strong non-strawman D-Ledger baseline for Exp B2 (symmetric Lean-native parity).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from common import (
    BindingId,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    check_exec_governance,
    compute_type_digest,
    eval_handoff_table,
    is_nonempty_str,
    is_strict_int,
    run_phi_export,
    validate_receipt_strict,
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


@dataclass(frozen=True)
class LedgerTargetSpec:
    target_id: str
    expected_target_ref: str
    expected_unit: str
    expected_window: str
    expected_polarity: str
    lean_targets: tuple[LeanKernelTarget, ...]
    expected_binding_ids: tuple[BindingId, ...]
    expected_ratio: tuple[int, int] | None = None
    min_post_stock: int | None = None


@dataclass(frozen=True)
class LedgerVerdict:
    passed: bool
    verdict: str
    reasons: tuple[str, ...]
    checked_receipt_ids: tuple[str, ...]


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
    if match.get("declKind") != target.decl_kind:
        return (False, [f"decl_kind_mismatch:{target.decl_name}"], match)
    axioms = match.get("axioms")
    if not isinstance(axioms, list) or len(axioms) != 0:
        return (False, [f"nonzero_axioms:{target.decl_name}:{axioms}"], match)
    binders = match.get("binders")
    if not isinstance(binders, list) or len(binders) != target.expected_binder_count:
        return (False, [f"binder_count_mismatch:{target.decl_name}"], match)
    if target.expected_type_head is not None and match.get("typeHead") != target.expected_type_head:
        return (False, [f"type_head_mismatch:{target.decl_name}"], match)
    if target.expected_type_digest is not None:
        if compute_type_digest(match) != target.expected_type_digest:
            return (False, [f"type_digest_mismatch:{target.decl_name}"], match)
    return (True, [], match)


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

    reasons.extend(check_exec_governance(req, norms, brakes))

    if handoff_table is not None:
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

    if not spec.expected_binding_ids:
        reasons.append("missing_expected_binding_ids")

    seen_seqs: set[int] = set()
    visible: list[ReceiptRecord] = []
    for rec in receipts:
        lt_pair = decl_map.get(rec.binding_id.decl_name)
        exp_bc = lt_pair[0].expected_binder_count if lt_pair else None
        exp_sd = lt_pair[0].source_digest if lt_pair else None
        exp_td = compute_type_digest(lt_pair[1]) if lt_pair else None
        type_errs = validate_receipt_strict(
            rec,
            expected_binder_count=exp_bc,
            expected_source_digest=exp_sd,
            expected_type_digest=exp_td,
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
    inconsistents = [r for r in relevant if r.polarity == "inconsistent"]
    refutes = [r for r in relevant if r.polarity == "refute"]
    if inconsistents:
        reasons.append(f"inconsistent_receipt:{inconsistents[-1].receipt_id}")
    if refutes:
        reasons.append(f"refuted_receipt:{refutes[-1].receipt_id}")

    covered_bids: set[BindingId] = set()
    checked_ids: list[str] = []
    for rec in relevant:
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
        covered_bids.add(rec.binding_id)
        checked_ids.append(rec.receipt_id)

    missing_bids = [b for b in spec.expected_binding_ids if b not in covered_bids]
    for mb in missing_bids:
        reasons.append(f"missing_binding_receipt:{mb.decl_name}:{mb.binder_index}")

    if actual_state is not None and not is_nonempty_str(spec.expected_target_ref):
        reasons.append("invalid_expected_target_ref")

    if inconsistents or any("handoff_empty_image_inconsistent" == r for r in reasons):
        return LedgerVerdict(False, "Inconsistent", tuple(reasons), tuple(checked_ids))
    if refutes:
        return LedgerVerdict(False, "Refuted", tuple(reasons), tuple(checked_ids))
    passed = len(reasons) == 0
    return LedgerVerdict(passed, "PASS" if passed else "BLOCK", tuple(reasons), tuple(checked_ids))
