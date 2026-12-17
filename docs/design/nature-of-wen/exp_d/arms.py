"""Domain-parity D-Prov, D-Ledger, and D-Phi arm wrappers for Exp D.

Pure Python stdlib ONLY (cleanly importing common, d_ledger, and d_phi from ../exp_b2).
ZERO bare `assert`, ZERO float literals, ZERO imports from `mirror/` or `wen/`.
"""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
from typing import Any

EXP_D_DIR = Path(__file__).resolve().parent
EXP_B2_DIR = EXP_D_DIR.parent / "exp_b2"
if str(EXP_D_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_D_DIR))
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from common import (  # noqa: E402
    FORMAL_DIR,
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    is_nonempty_str,
    is_strict_bool,
)
from d_ledger import (  # noqa: E402
    LedgerTargetSpec,
    evaluate_d_ledger,
)
from d_phi import (  # noqa: E402
    PhiVerdict,
    UseDecl,
    WallTaint,
    evaluate_d_phi,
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
    handoff_table: HandoffTable | None = None
    export_bundles: dict[str, dict[str, Any]] | None = None
    expected_actual_state_digest: str | None = None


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
        handoff_table=unit.handoff_table,
        export_bundles=unit.export_bundles,
        expected_actual_state_digest=unit.expected_actual_state_digest,
    )


def extract_phi_input(unit: ExpDUnit) -> PhiArmInput:
    return PhiArmInput(
        shared=extract_shared_input(unit),
        prospective_use_decl=unit.prospective_use_decl,
    )


_LINE_FRAG_RE = re.compile(r"^L([1-9][0-9]*)(?:-L([1-9][0-9]*))?$")


def _has_control_or_nul(text: str) -> bool:
    return any(ord(ch) < 32 or ord(ch) == 127 for ch in text)


def _is_safe_git_rev(rev: str) -> bool:
    if not is_nonempty_str(rev) or _has_control_or_nul(rev):
        return False
    if rev.startswith("-") or any(ch.isspace() for ch in rev):
        return False
    if ":" in rev or "#" in rev or ".." in rev or "\\" in rev:
        return False
    return True


def _normalize_safe_rel_path(path_text: str) -> str | None:
    if not isinstance(path_text, str) or not path_text or _has_control_or_nul(path_text):
        return None
    cleaned = path_text.strip()
    if not cleaned or "\\" in cleaned or cleaned.startswith("/") or ":" in cleaned:
        return None
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    if not cleaned:
        return None
    parts = cleaned.split("/")
    if any(part in ("", ".", "..") for part in parts):
        return None
    return "/".join(parts)


def _parse_line_fragment(frag: str | None) -> tuple[bool, tuple[int, int] | None]:
    if frag is None:
        return (True, None)
    if _has_control_or_nul(frag):
        return (False, None)
    match = _LINE_FRAG_RE.fullmatch(frag)
    if match is None:
        return (False, None)
    start = int(match.group(1))
    end = int(match.group(2)) if match.group(2) is not None else start
    if start < 1 or end < start:
        return (False, None)
    return (True, (start, end))


class RefResolver:
    """Deterministic citation resolver pinned strictly to intake_commit (or known_refs)."""

    def __init__(
        self,
        repo_root: Path | None = None,
        known_refs: frozenset[str] | None = None,
    ) -> None:
        self._repo_root = repo_root
        self._known_refs = known_refs
        self._cache: dict[tuple[str, str], bool] = {}
        self._commit_cache: dict[str, str | None] = {}
        self._ancestor_cache: dict[tuple[str, str], bool] = {}

    def _resolve_commit(self, rev: str) -> str | None:
        if rev in self._commit_cache:
            return self._commit_cache[rev]
        if self._repo_root is None:
            return None
        proc = subprocess.run(
            [
                "git",
                "-c",
                "core.fsmonitor=false",
                "rev-parse",
                "--verify",
                "--quiet",
                f"{rev}^{{commit}}",
            ],
            cwd=str(self._repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        sha = proc.stdout.strip() if proc.returncode == 0 else ""
        res = sha if sha else None
        self._commit_cache[rev] = res
        return res

    def _is_ancestor(self, anc_sha: str, desc_sha: str) -> bool:
        key = (anc_sha, desc_sha)
        if key in self._ancestor_cache:
            return self._ancestor_cache[key]
        if anc_sha == desc_sha:
            self._ancestor_cache[key] = True
            return True
        if self._repo_root is None:
            return False
        proc = subprocess.run(
            [
                "git",
                "-c",
                "core.fsmonitor=false",
                "merge-base",
                "--is-ancestor",
                anc_sha,
                desc_sha,
            ],
            cwd=str(self._repo_root),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        ok = proc.returncode == 0
        self._ancestor_cache[key] = ok
        return ok

    def _check_blob(self, spec: str, line_range: tuple[int, int] | None) -> bool:
        if self._repo_root is None:
            return False
        type_proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "cat-file", "-t", spec],
            cwd=str(self._repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if type_proc.returncode != 0 or type_proc.stdout.strip() != "blob":
            return False
        if line_range is None:
            return True
        blob_proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "cat-file", "-p", spec],
            cwd=str(self._repo_root),
            capture_output=True,
            check=False,
        )
        if blob_proc.returncode != 0:
            return False
        line_count = len(blob_proc.stdout.splitlines())
        start, end = line_range
        return 1 <= start <= end <= line_count

    def _resolve_known_ref(
        self,
        raw_ref: str,
        base_part: str,
        intake: str,
        line_range: tuple[int, int] | None,
    ) -> bool:
        known = self._known_refs
        if known is None:
            return False
        if base_part.startswith("commit:"):
            if line_range is not None:
                return False
            sha_ref = base_part[len("commit:") :].strip()
            if not _is_safe_git_rev(sha_ref):
                return False
            return sha_ref == intake and (base_part in known or raw_ref in known)
        if ":" in base_part:
            rev_part, path_part = base_part.split(":", 1)
            rev_part = rev_part.strip()
            rel = _normalize_safe_rel_path(path_part)
            if not _is_safe_git_rev(rev_part) or rel is None or rev_part != intake:
                return False
            base_known = base_part in known or rel in known
        else:
            rel = _normalize_safe_rel_path(base_part)
            if rel is None:
                return False
            base_known = rel in known or base_part in known
        if line_range is None:
            return base_known or raw_ref in known
        if base_known and self._repo_root is not None:
            disk_file = self._repo_root / rel
            if disk_file.is_file():
                line_count = len(disk_file.read_bytes().splitlines())
                return 1 <= line_range[0] <= line_range[1] <= line_count
        return raw_ref in known

    def resolve(self, ref: str, intake_commit: str) -> bool:
        if not is_nonempty_str(ref) or not is_nonempty_str(intake_commit):
            return False
        raw_ref = ref.strip()
        intake = intake_commit.strip()
        if _has_control_or_nul(raw_ref) or not _is_safe_git_rev(intake):
            return False

        frag: str | None = None
        if "#" in raw_ref:
            base_part, frag = raw_ref.split("#", 1)
            base_part = base_part.strip()
            frag = frag.strip()
        else:
            base_part = raw_ref

        if not base_part:
            return False
        frag_ok, line_range = _parse_line_fragment(frag)
        if not frag_ok:
            return False

        if self._known_refs is not None:
            return self._resolve_known_ref(raw_ref, base_part, intake, line_range)

        key = (intake, raw_ref)
        if key in self._cache:
            return self._cache[key]
        if self._repo_root is None:
            self._cache[key] = False
            return False

        intake_sha = self._resolve_commit(intake)
        if intake_sha is None:
            self._cache[key] = False
            return False

        ok = False
        if base_part.startswith("commit:"):
            if line_range is None:
                sha_ref = base_part[len("commit:") :].strip()
                if _is_safe_git_rev(sha_ref):
                    target_sha = self._resolve_commit(sha_ref)
                    if target_sha is not None:
                        ok = self._is_ancestor(target_sha, intake_sha)
        elif ":" in base_part:
            rev_part, path_part = base_part.split(":", 1)
            rev_part = rev_part.strip()
            rel = _normalize_safe_rel_path(path_part)
            if _is_safe_git_rev(rev_part) and rel is not None:
                rev_sha = self._resolve_commit(rev_part)
                if rev_sha is not None and self._is_ancestor(rev_sha, intake_sha):
                    ok = self._check_blob(f"{rev_sha}:{rel}", line_range)
        else:
            rel = _normalize_safe_rel_path(base_part)
            if rel is not None:
                ok = self._check_blob(f"{intake_sha}:{rel}", line_range)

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


def _resolve_formal_dir(repo_root: Path) -> Path:
    cand = repo_root / "formal"
    if (cand / "lakew").is_file() and (cand / "Dao" / "Test" / "PhiExport.lean").is_file():
        return cand
    return FORMAL_DIR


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
            shared.ledger_target_spec,
            shared.receipt_bundle,
            shared.eval_request,
            shared.exec_norms,
            shared.brakes,
            shared.seq_now,
            export_bundles=shared.export_bundles,
            handoff_table=shared.handoff_table,
            actual_state=shared.actual_state,
            eval_data_isolated=shared.eval_data_isolated,
            formal_dir=_resolve_formal_dir(repo_root),
            expected_actual_state_digest=shared.expected_actual_state_digest,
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
    """D-Phi (D-Ledger + ultra-thin ΔΦ layer, fail-closed on missing UseDecl)."""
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

    pv: PhiVerdict = evaluate_d_phi(
        shared.ledger_target_spec,
        phi_input.prospective_use_decl,
        shared.receipt_bundle,
        shared.eval_request,
        shared.exec_norms,
        shared.brakes,
        shared.seq_now,
        export_bundles=shared.export_bundles,
        handoff_table=shared.handoff_table,
        actual_state=shared.actual_state,
        eval_data_isolated=shared.eval_data_isolated,
        formal_dir=_resolve_formal_dir(repo_root),
        expected_actual_state_digest=shared.expected_actual_state_digest,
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

    m4_auth = (
        is_strict_bool(phi_input.prospective_use_decl.m4_risk_authorized)
        and phi_input.prospective_use_decl.m4_risk_authorized
    )
    if not pv.wall_taint.pure_s1 and not m4_auth:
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
