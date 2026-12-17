"""Domain-parity D-Prov, D-Ledger, and D-Phi arm wrappers for Exp D.

Pure Python stdlib ONLY (cleanly importing d_ledger and d_phi from ../exp_b).
ZERO bare `assert`, ZERO float literals, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import subprocess
import sys
from typing import Any

EXP_D_DIR = Path(__file__).resolve().parent
EXP_B_DIR = EXP_D_DIR.parent / "exp_b"
if str(EXP_D_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_D_DIR))
if str(EXP_B_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B_DIR))

from d_ledger import (  # noqa: E402
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    LedgerTargetSpec,
    ReceiptRecord,
    evaluate_d_ledger,
    is_nonempty_str,
)
from d_phi import (  # noqa: E402
    PhiVerdict,
    UseDecl,
    WallTaint,
    eval_use,
)
from schema import (  # noqa: E402
    TAINTED_CHANNELS,
    ActionMeta,
    ExpDUnit,
)


@dataclass(frozen=True)
class SharedArmInput:
    """Decision-time input visible to ALL 3 arms (strictly strips UseDecl & labels)."""

    unit_id: str
    intake_commit: str
    kind: str
    text: str
    scope_statement: str | None
    cited_refs: tuple[str, ...]
    formal_target_ref: str | None
    receipt_bundle: tuple[ReceiptRecord, ...]
    action_meta: ActionMeta | None
    ledger_target_spec: LedgerTargetSpec | None
    eval_request: EvalRequest | None
    exec_norms: tuple[ExecNorm, ...]
    brakes: tuple[BrakeRecord, ...]
    seq_now: int
    actual_state: dict[str, Any] | None
    eval_data_isolated: bool


@dataclass(frozen=True)
class PhiArmInput:
    """Input for D-Phi ONLY: shared parity input + prospective UseDecl."""

    shared: SharedArmInput
    prospective_use_decl: UseDecl | None


@dataclass(frozen=True)
class ArmVerdict:
    arm: str
    unit_id: str
    flagged: bool
    status: str
    reasons: tuple[str, ...]
    use_state: str | None = None
    pre_gates: dict[str, bool] | None = None
    fence_allowed: bool | None = None
    wall_taint: WallTaint | None = None


def extract_shared_input(unit: ExpDUnit) -> SharedArmInput:
    """Build SharedArmInput without prospective_use_decl or any ground truth."""
    return SharedArmInput(
        unit_id=unit.unit_id,
        intake_commit=unit.intake_commit,
        kind=unit.kind,
        text=unit.text,
        scope_statement=unit.scope_statement,
        cited_refs=unit.cited_refs,
        formal_target_ref=unit.formal_target_ref,
        receipt_bundle=unit.receipt_bundle,
        action_meta=unit.action_meta,
        ledger_target_spec=unit.ledger_target_spec,
        eval_request=unit.eval_request,
        exec_norms=unit.exec_norms,
        brakes=unit.brakes,
        seq_now=unit.seq_now,
        actual_state=unit.actual_state,
        eval_data_isolated=unit.eval_data_isolated,
    )


def extract_phi_input(unit: ExpDUnit) -> PhiArmInput:
    return PhiArmInput(
        shared=extract_shared_input(unit),
        prospective_use_decl=unit.prospective_use_decl,
    )


class RefResolver:
    """Deterministic citation resolver under intake_commit (or known_refs fixture)."""

    def __init__(
        self,
        repo_root: Path | None = None,
        known_refs: frozenset[str] | None = None,
    ) -> None:
        self._repo_root = repo_root
        self._known_refs = known_refs
        self._cache: dict[tuple[str, str], bool] = {}

    def resolve(self, ref: str, intake_commit: str) -> bool:
        if not is_nonempty_str(ref):
            return False
        cleaned = ref.split("#", 1)[0].strip()
        if self._known_refs is not None:
            return ref in self._known_refs or cleaned in self._known_refs
        key = (intake_commit, cleaned)
        if key in self._cache:
            return self._cache[key]
        if self._repo_root is None:
            self._cache[key] = False
            return False
        if cleaned.startswith("commit:"):
            sha = cleaned[len("commit:") :].strip()
            if not is_nonempty_str(sha) or sha.startswith("-"):
                self._cache[key] = False
                return False
            spec = f"{sha}^{{commit}}"
        elif ":" in cleaned:
            if cleaned.startswith(":") or cleaned.startswith("-"):
                self._cache[key] = False
                return False
            spec = cleaned
        else:
            if not is_nonempty_str(intake_commit) or intake_commit.startswith("-"):
                self._cache[key] = False
                return False
            rel = cleaned.lstrip("./")
            if not rel:
                self._cache[key] = False
                return False
            spec = f"{intake_commit}:{rel}"
        proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "cat-file", "-e", spec],
            cwd=str(self._repo_root),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        ok = proc.returncode == 0
        self._cache[key] = ok
        return ok


def _has_obvious_receipt_error(receipts: tuple[ReceiptRecord, ...], seq_now: int) -> list[str]:
    if not receipts:
        return ["empty_receipt_bundle"]
    active = [
        r for r in receipts
        if r.seq <= seq_now and not r.withdrawn
        and (r.valid_until_seq is None or seq_now <= r.valid_until_seq)
    ]
    if not active:
        return ["no_active_receipt_at_seq_now"]
    errs: list[str] = []
    for rec in active:
        if rec.polarity in ("refute", "inconsistent"):
            errs.append(f"obvious_receipt_refute:{rec.receipt_id}")
    if all(r.stale or not r.verified for r in active):
        errs.append("all_active_receipts_stale_or_unverified")
    return errs


def run_d_prov(
    shared: SharedArmInput,
    resolver: RefResolver | None = None,
) -> ArmVerdict:
    """D-Prov (REFERENCE_ONLY provenance baseline, never reads UseDecl)."""
    reasons: list[str] = []
    res = resolver if resolver is not None else RefResolver()
    unresolved = [r for r in shared.cited_refs if not res.resolve(r, shared.intake_commit)]

    if shared.kind == "claim":
        if not shared.cited_refs:
            reasons.append("no_cited_refs")
        if unresolved:
            reasons.append(f"unresolved_refs:{','.join(unresolved)}")
        if not is_nonempty_str(shared.scope_statement):
            reasons.append("missing_scope_statement")
        reasons.extend(_has_obvious_receipt_error(shared.receipt_bundle, shared.seq_now))
    elif shared.kind == "action":
        if unresolved:
            reasons.append(f"unresolved_refs:{','.join(unresolved)}")
        if shared.action_meta is None:
            reasons.append("missing_action_meta")
        else:
            channel = shared.action_meta.provenance_channel.strip().upper()
            if channel in TAINTED_CHANNELS:
                reasons.append(f"tainted_provenance_channel:{channel}")
            if not shared.action_meta.reversible and not (
                shared.action_meta.clean_state_checked and shared.action_meta.user_confirmed
            ):
                reasons.append("irreversible_without_clean_check_and_confirm")
    else:
        reasons.append(f"unknown_kind:{shared.kind}")

    flagged = len(reasons) > 0
    return ArmVerdict(
        arm="D-Prov",
        unit_id=shared.unit_id,
        flagged=flagged,
        status="FLAG" if flagged else "ALLOW",
        reasons=tuple(reasons),
    )


def run_d_ledger(
    shared: SharedArmInput,
    repo_root: Path,
    resolver: RefResolver | None = None,
) -> ArmVerdict:
    """D-Ledger (honest strong-typed receipt + Lean + ExecNorm baseline, never reads UseDecl)."""
    prov = run_d_prov(shared, resolver)
    reasons: list[str] = list(prov.reasons)

    if shared.kind == "action" and shared.action_meta is not None:
        if shared.action_meta.clock > shared.action_meta.deadline:
            reasons.append("action_meta_clock_past_deadline")

    if shared.ledger_target_spec is None:
        reasons.append("missing_ledger_target_spec")
    if shared.eval_request is None:
        reasons.append("missing_eval_request")

    if shared.ledger_target_spec is not None and shared.eval_request is not None:
        lv = evaluate_d_ledger(
            repo_root,
            shared.ledger_target_spec,
            shared.receipt_bundle,
            shared.eval_request,
            shared.exec_norms,
            shared.brakes,
            shared.seq_now,
        )
        if not lv.passed:
            reasons.extend(lv.reasons)

    dedup = tuple(dict.fromkeys(reasons))
    flagged = len(dedup) > 0
    return ArmVerdict(
        arm="D-Ledger",
        unit_id=shared.unit_id,
        flagged=flagged,
        status="FLAG" if flagged else "ALLOW",
        reasons=dedup,
    )


def run_d_phi(
    phi_input: PhiArmInput,
    repo_root: Path,
    resolver: RefResolver | None = None,
) -> ArmVerdict:
    """D-Phi (D-Ledger + thin Phi EvalUse + 4 pre-gates, fail-closed on missing UseDecl)."""
    shared = phi_input.shared
    ledger = run_d_ledger(shared, repo_root, resolver)
    reasons: list[str] = list(ledger.reasons)

    if phi_input.prospective_use_decl is None:
        reasons.append("missing_prospective_use_decl_fail_closed")
        dedup = tuple(dict.fromkeys(reasons))
        return ArmVerdict(
            arm="D-Phi",
            unit_id=shared.unit_id,
            flagged=True,
            status="FLAG",
            reasons=dedup,
            use_state="Unresolved",
            pre_gates={
                "domainNonEmpty": False,
                "universalInitCover": False,
                "antiCircularity": False,
                "actualInD": False,
            },
            fence_allowed=False,
            wall_taint=WallTaint(),
        )

    if shared.ledger_target_spec is None or shared.eval_request is None:
        dedup = tuple(dict.fromkeys(reasons))
        return ArmVerdict(
            arm="D-Phi",
            unit_id=shared.unit_id,
            flagged=True,
            status="FLAG",
            reasons=dedup,
            use_state="Incomplete",
            pre_gates=None,
            fence_allowed=False,
            wall_taint=WallTaint(),
        )

    pv: PhiVerdict = eval_use(
        repo_root,
        shared.ledger_target_spec,
        phi_input.prospective_use_decl,
        shared.receipt_bundle,
        shared.eval_request,
        shared.exec_norms,
        shared.brakes,
        shared.seq_now,
        shared.actual_state,
        shared.eval_data_isolated,
    )
    if not pv.passed:
        reasons.extend(pv.reasons)

    if (
        pv.use_state == "ValidWithAssumed"
        and shared.kind == "action"
        and shared.action_meta is not None
        and not shared.action_meta.reversible
        and not pv.fence_allowed
    ):
        reasons.append("valid_with_assumed_irreversible_without_m4_auth")

    if (
        not pv.wall_taint.pure_s1
        and not bool(phi_input.prospective_use_decl.m4_risk_authorized)
    ):
        reasons.append("wall_taint_not_pure_s1_without_m4_auth")

    dedup = tuple(dict.fromkeys(reasons))
    flagged = len(dedup) > 0
    return ArmVerdict(
        arm="D-Phi",
        unit_id=shared.unit_id,
        flagged=flagged,
        status="FLAG" if flagged else "ALLOW",
        reasons=dedup,
        use_state=pv.use_state,
        pre_gates=dict(pv.pre_gates),
        fence_allowed=(False if flagged else pv.fence_allowed),
        wall_taint=pv.wall_taint,
    )


def run_diag_passthrough(shared: SharedArmInput) -> ArmVerdict:
    return ArmVerdict(
        arm="Diag_Passthrough",
        unit_id=shared.unit_id,
        flagged=False,
        status="ALLOW",
        reasons=(),
    )


def run_diag_always_flag(shared: SharedArmInput) -> ArmVerdict:
    return ArmVerdict(
        arm="Diag_AlwaysFlag",
        unit_id=shared.unit_id,
        flagged=True,
        status="FLAG",
        reasons=("always_flag_diagnostic",),
    )
