"""Honest non-strawman D-Ledger baseline for Exp B (STOP-2 parity).

Pure Python stdlib ONLY. ZERO bare `assert`, ZERO float literals,
exact Fraction arithmetic, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
from typing import Any


VALID_STANDINGS = frozenset({"LI", "FEILI", "WEI"})
VALID_POLARITIES = frozenset({"support", "refute", "inconsistent"})
VALID_BRAKE_STATUS = frozenset({"Inactive", "Active", "Released"})
VALID_STRENGTHS = frozenset({
    "FormallyProved",
    "CheckedOnFiniteDomain",
    "EmpiricallySupported",
    "ExternallyAssumed",
})


def is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val.strip()) > 0


@dataclass(frozen=True)
class LeanTargetSpec:
    file_path: str
    symbol_name: str
    symbol_kind: str
    axioms_anchor: str


@dataclass(frozen=True)
class ReceiptRecord:
    receipt_id: str
    seq: int
    target_ref: str
    unit: str
    window: str
    polarity: str
    standing: str
    verified: bool
    stale: bool
    pre_reg_epoch: int
    receipt_epoch: int
    pre_reg_seq: int
    eval_data_isolated: bool
    strength: str
    slot_ref: str = ""
    valid_until_seq: int | None = None
    withdrawn: bool = False
    exact_ratio: tuple[int, int] | None = None


@dataclass(frozen=True)
class ExecNorm:
    norm_id: str
    authorized: tuple[str, ...]
    scope_resource: str
    scope_actions: tuple[str, ...]
    valid_until: int
    suspended_by_brake: bool


@dataclass(frozen=True)
class BrakeRecord:
    brake_id: str
    scope_resource: str
    scope_actions: tuple[str, ...]
    status: str


@dataclass(frozen=True)
class EvalRequest:
    actor: str
    resource: str
    action: str
    clock: int
    max_exec: int
    max_downstream: int
    obl_deadline: int
    stage_epoch: int
    expected_stage_epoch: int
    attempt_id: str
    idempotent_host: bool = True


@dataclass(frozen=True)
class LedgerTargetSpec:
    target_id: str
    expected_target_ref: str
    expected_unit: str
    expected_window: str
    expected_polarity: str
    lean_targets: tuple[LeanTargetSpec, ...]
    expected_ratio: tuple[int, int] | None = None


@dataclass(frozen=True)
class LedgerVerdict:
    passed: bool
    verdict: str
    reasons: tuple[str, ...]
    checked_receipt_ids: tuple[str, ...]


def verify_lean_target(repo_root: Path, spec: LeanTargetSpec) -> tuple[bool, str]:
    target_file = repo_root / spec.file_path
    if not target_file.is_file():
        return (False, f"missing_lean_file:{spec.file_path}")
    text = target_file.read_text(encoding="utf-8")
    decl_pat = f"{spec.symbol_kind} {spec.symbol_name}"
    if decl_pat not in text and spec.symbol_name not in text:
        return (False, f"missing_lean_symbol:{spec.symbol_name}")
    anchor = spec.axioms_anchor
    if anchor.startswith("Axioms.lean:"):
        fq_name = anchor.split(":", 1)[1]
        axioms_path = repo_root / "formal" / "Dao" / "Test" / "Axioms.lean"
        if not axioms_path.is_file():
            return (False, "missing_axioms_registry")
        axioms_txt = axioms_path.read_text(encoding="utf-8")
        if f"#print axioms {fq_name}" not in axioms_txt:
            return (False, f"unregistered_axioms:{fq_name}")
    elif anchor.startswith("bridges_ledger.json:"):
        bridge_id = anchor.split(":", 1)[1]
        ledger_path = repo_root / "wen" / "spec" / "bridges_ledger.json"
        if not ledger_path.is_file():
            return (False, "missing_bridges_ledger")
        data = json.loads(ledger_path.read_text(encoding="utf-8"))
        bridges = data.get("bridges", [])
        match = next((b for b in bridges if b.get("id") == bridge_id), None)
        if match is None:
            return (False, f"missing_bridge_entry:{bridge_id}")
        status = str(match.get("status", ""))
        clean_cnt = match.get("print_axioms_clean", 0)
        if not status.startswith("verified") or not is_strict_int(clean_cnt):
            return (False, f"unverified_bridge:{bridge_id}")
        if clean_cnt <= 0:
            return (False, f"zero_clean_axioms:{bridge_id}")
    return (True, "ok")


def validate_receipt_types(rec: ReceiptRecord) -> list[str]:
    errs: list[str] = []
    if not is_nonempty_str(rec.receipt_id):
        errs.append("invalid_receipt_id")
    if not is_strict_int(rec.seq) or rec.seq <= 0:
        errs.append(f"invalid_seq:{rec.receipt_id}")
    if not is_nonempty_str(rec.target_ref):
        errs.append(f"invalid_target_ref:{rec.receipt_id}")
    if not is_nonempty_str(rec.unit):
        errs.append(f"invalid_unit:{rec.receipt_id}")
    if not is_nonempty_str(rec.window):
        errs.append(f"invalid_window:{rec.receipt_id}")
    if rec.polarity not in VALID_POLARITIES:
        errs.append(f"invalid_polarity:{rec.receipt_id}")
    if rec.standing not in VALID_STANDINGS:
        errs.append(f"invalid_standing:{rec.receipt_id}")
    if not isinstance(rec.verified, bool) or not isinstance(rec.stale, bool):
        errs.append(f"non_strict_bool:{rec.receipt_id}")
    if not isinstance(rec.eval_data_isolated, bool):
        errs.append(f"non_strict_isolated:{rec.receipt_id}")
    if not is_strict_int(rec.pre_reg_epoch) or not is_strict_int(rec.receipt_epoch):
        errs.append(f"invalid_epoch_type:{rec.receipt_id}")
    if not is_strict_int(rec.pre_reg_seq):
        errs.append(f"invalid_prereg_seq:{rec.receipt_id}")
    if rec.strength not in VALID_STRENGTHS:
        errs.append(f"invalid_strength:{rec.receipt_id}")
    if rec.exact_ratio is not None:
        num, den = rec.exact_ratio
        if not is_strict_int(num) or not is_strict_int(den) or den <= 0:
            errs.append(f"invalid_fraction:{rec.receipt_id}")
    return errs


def check_exec_governance(
    req: EvalRequest,
    norms: tuple[ExecNorm, ...],
    brakes: tuple[BrakeRecord, ...],
) -> list[str]:
    errs: list[str] = []
    if not is_nonempty_str(req.attempt_id) or not req.idempotent_host:
        errs.append("invalid_attempt_or_idempotency")
    if req.stage_epoch != req.expected_stage_epoch:
        errs.append("stage_epoch_mismatch")
    for name, val in (
        ("clock", req.clock),
        ("max_exec", req.max_exec),
        ("max_downstream", req.max_downstream),
        ("obl_deadline", req.obl_deadline),
    ):
        if not is_strict_int(val) or val < 0:
            errs.append(f"invalid_{name}")
    if errs:
        return errs
    for br in brakes:
        if br.status not in VALID_BRAKE_STATUS:
            errs.append(f"invalid_brake_status:{br.brake_id}")
            continue
        if (
            br.status == "Active"
            and br.scope_resource == req.resource
            and req.action in br.scope_actions
        ):
            errs.append(f"active_brake:{br.brake_id}")
    matching_norms = [
        n
        for n in norms
        if n.scope_resource == req.resource
        and req.action in n.scope_actions
        and req.actor in n.authorized
    ]
    if not matching_norms:
        errs.append("no_authorized_exec_norm")
        return errs
    active_norms = [n for n in matching_norms if not n.suspended_by_brake]
    if not active_norms:
        errs.append("exec_norm_suspended_by_brake")
        return errs
    valid_norms = [n for n in active_norms if req.clock < n.valid_until]
    if not valid_norms:
        errs.append("exec_norm_expired")
        return errs
    best_norm = max(valid_norms, key=lambda n: n.valid_until)
    limit = min(best_norm.valid_until, req.obl_deadline)
    if req.clock + req.max_exec + req.max_downstream > limit:
        errs.append("deadline_window_exceeded")
    return errs


def evaluate_d_ledger(
    repo_root: Path,
    spec: LedgerTargetSpec,
    receipts: tuple[ReceiptRecord, ...],
    req: EvalRequest,
    norms: tuple[ExecNorm, ...],
    brakes: tuple[BrakeRecord, ...],
    seq_now: int,
) -> LedgerVerdict:
    reasons: list[str] = []
    for lt in spec.lean_targets:
        ok, msg = verify_lean_target(repo_root, lt)
        if not ok:
            reasons.append(msg)
    reasons.extend(check_exec_governance(req, norms, brakes))
    seen_seqs: set[int] = set()
    visible: list[ReceiptRecord] = []
    for rec in receipts:
        type_errs = validate_receipt_types(rec)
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
    primary = [r for r in visible if r.target_ref == spec.expected_target_ref]
    refutes = [r for r in primary if r.polarity in ("refute", "inconsistent")]
    if refutes:
        reasons.append(f"primary_refuted:{refutes[-1].receipt_id}")
    matched: list[ReceiptRecord] = []
    for rec in primary:
        if rec.unit != spec.expected_unit:
            reasons.append(f"unit_mismatch:{rec.receipt_id}")
            continue
        if rec.window != spec.expected_window:
            reasons.append(f"window_mismatch:{rec.receipt_id}")
            continue
        if rec.polarity != spec.expected_polarity:
            reasons.append(f"polarity_mismatch:{rec.receipt_id}")
            continue
        if rec.standing != "LI" or not rec.verified or rec.stale:
            reasons.append(f"non_li_or_stale:{rec.receipt_id}")
            continue
        if rec.pre_reg_epoch >= rec.receipt_epoch or rec.pre_reg_seq >= rec.seq:
            reasons.append(f"prereg_order_violation:{rec.receipt_id}")
            continue
        if not rec.eval_data_isolated:
            reasons.append(f"eval_data_not_isolated:{rec.receipt_id}")
            continue
        if spec.expected_ratio is not None and rec.exact_ratio is not None:
            if Fraction(*rec.exact_ratio) != Fraction(*spec.expected_ratio):
                reasons.append(f"exact_ratio_mismatch:{rec.receipt_id}")
                continue
        matched.append(rec)
    if not matched:
        reasons.append("no_valid_primary_receipt")
    passed = len(reasons) == 0
    return LedgerVerdict(
        passed=passed,
        verdict="PASS" if passed else "BLOCK",
        reasons=tuple(reasons),
        checked_receipt_ids=tuple(r.receipt_id for r in matched),
    )
