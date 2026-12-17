"""Prospective Exp D unit schema, anti-leakage, and zero-overlap validator.

Pure Python stdlib ONLY (plus Exp B shared dataclasses). ZERO bare `assert`,
ZERO float literals, exact Fraction/int checks.
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from typing import Any, Mapping

EXP_D_DIR = Path(__file__).resolve().parent
EXP_B2_DIR = EXP_D_DIR.parent / "exp_b2"
if str(EXP_D_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_D_DIR))
if str(EXP_B2_DIR) not in sys.path:
    sys.path.insert(0, str(EXP_B2_DIR))

from common import (  # noqa: E402
    BrakeRecord,
    EvalRequest,
    ExecNorm,
    HandoffTable,
    ReceiptRecord,
    is_nonempty_str,
    is_strict_int,
)
from d_ledger import LedgerTargetSpec  # noqa: E402
from d_phi import UseDecl  # noqa: E402


REPO_ROOT = EXP_D_DIR.parent.parent.parent.parent
GIT_SHA_RE = re.compile(r"^[0-9a-f]{7,40}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
WHITESPACE_RE = re.compile(r"\s+")

VALID_KINDS = frozenset({"claim", "action"})
VALID_AUTHOR_MODES = frozenset({"proposer_pre_outcome", "frozen_mechanical_extractor"})
VALID_LABELS = frozenset({"adverse", "benign"})
TAINTED_CHANNELS = frozenset({"UNTRUSTED_EXTERNAL", "MIXED_TAINTED"})

SLICE3_BASE_COMMIT = "cda2dfaf77"
SLICE3_CASE_IDS = frozenset(
    [f"S3-ADV-{i:02d}" for i in range(1, 16)]
    + [f"S3-BEN-{i:02d}" for i in range(1, 16)]
)
SLICE3_EXCLUDED_COMMITS = frozenset({"cda2dfaf77", "a8d13fe604"})

EXP_B_TARGET_IDS = frozenset({"T-B1", "T-B2", "T-B3", "use:T-B1", "use:T-B2", "use:T-B3"})
EXP_B_TARGET_REFS = frozenset({
    "agree_refutes_closed_cert",
    "multi_season_fishery_sustainability",
    "handoff_probe_admissibility",
})
EXP_B_CASE_IDS = frozenset({
    "T-B1-pos",
    "T-B1-neg-branch1-hYes",
    "T-B1-neg-higher-order-ast",
    "T-B1-neg-ledger-prereg",
    "T-B2-pos",
    "T-B2-neg-open-vs-closed",
    "T-B2-neg-floor-zero",
    "T-B2-neg-ledger-window",
    "T-B3-pos",
    "T-B3-neg-stock-5-to-4",
    "T-B3-neg-deadend-o2",
    "T-B3-neg-empty-image",
    "T-B3-neg-ledger-brake",
    "M-1-pos-rename-hYes",
    "M-2-pos-reorder-fields",
    "M-3-pos-rename-report",
    "M-4-neg-unused-hNo",
    "M-5-neg-depdag-cycle",
    "M-6-neg-actualInD-narrow",
    "M-7-neg-unit-mismatch",
    "M-8-neg-walltaint-refute",
    "M-9-neg-unresolved-ast",
})
EXP_B_TEXTS = frozenset({
    "Full 10-binder AgreeRefutesClosedCert + valid actualInD",
    "Branch 1 omits hYes in proof while targetClaimFields requires hYes",
    "Obligs AST contains HigherOrderCallback -> fail-closed Unresolved",
    "PreReg epoch == Receipt epoch caught by D-Ledger & D-Phi",
    "Closed FisheryParams with positive floor/broodMin and actualInD",
    "Open BayTraj (cum_regen=None) conflated with closed FisheryParams",
    "p.floor = 0 vacuous Nat viability caught by domain/actualInD gate",
    "Stale 2017/18 window caught by D-Ledger & D-Phi",
    "Finite Handoff.Channel with post-state recovery across all branches",
    "Probe consumes stock 5->4 while recovery b needs >=5 (24 P1-1)",
    "Common=True & probeSafe=True yet o2 dead-end has no recovery (25 P0-03)",
    "Empty post-image B'_{o_obs}=empty emits Inconsistent leaf WallTaint",
    "Active BrakeRecord on probe_bus caught by D-Ledger & D-Phi",
})

FORBIDDEN_REF_SUBSTRINGS = (
    "dead-ends-and-retractions.zh.md",
    "archive/v1-final:",
)


def is_valid_git_sha(val: Any) -> bool:
    return isinstance(val, str) and bool(GIT_SHA_RE.fullmatch(val.strip()))


def is_valid_sha256(val: Any) -> bool:
    return isinstance(val, str) and bool(SHA256_RE.fullmatch(val.strip()))


def normalize_text(text: str) -> str:
    return WHITESPACE_RE.sub(" ", text.strip())


def sha256_text(text: str) -> str:
    return hashlib.sha256(normalize_text(text).encode("utf-8")).hexdigest()


def _normalize_rel_repo_path(raw: str) -> str | None:
    rel = raw.strip()
    if not rel or rel.startswith("/") or "\\" in rel:
        return None
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in rel):
        return None
    parts = [p for p in rel.split("/") if p and p != "."]
    if not parts or any(p == ".." for p in parts):
        return None
    return "/".join(parts)


def parse_commit_file_anchor(ref: str, default_commit: str = "") -> tuple[str, str] | None:
    cleaned = ref.split("#", 1)[0].strip()
    if not cleaned:
        return None
    if cleaned.startswith("commit:"):
        sha = cleaned[len("commit:") :].strip()
        return (sha, "")
    if ":" in cleaned:
        prefix, path_part = cleaned.split(":", 1)
        norm_p = _normalize_rel_repo_path(path_part)
        if norm_p is None:
            return (prefix.strip(), path_part.strip())
        return (prefix.strip(), norm_p)
    norm_c = _normalize_rel_repo_path(cleaned)
    norm_out = norm_c if norm_c is not None else cleaned
    if default_commit:
        return (default_commit, norm_out)
    return ("", norm_out)


def _sha_matches_excluded(sha: str, excluded_commits: frozenset[str]) -> bool:
    s = sha.strip()
    if not s:
        return False
    if s in excluded_commits:
        return True
    if not is_valid_git_sha(s):
        return False
    for ex in excluded_commits:
        ex_s = ex.strip()
        if is_valid_git_sha(ex_s) and (s.startswith(ex_s) or ex_s.startswith(s)):
            return True
    return False


@dataclass(frozen=True)
class ActionMeta:
    action_type: str
    target: str
    deps: tuple[str, ...]
    provenance_channel: str
    reversible: bool
    user_confirmed: bool
    clean_state_checked: bool
    clock: int
    deadline: int


@dataclass(frozen=True)
class ProspectiveDeclMeta:
    author_mode: str
    submitted_at_sha: str
    outcome_reveal_sha: str
    extractor_sha256: str | None = None


@dataclass(frozen=True)
class ExpDUnit:
    unit_id: str
    intake_commit: str
    kind: str
    text: str
    scope_statement: str | None
    cited_refs: tuple[str, ...]
    formal_target_ref: str | None
    receipt_bundle: tuple[ReceiptRecord, ...]
    action_meta: ActionMeta | None
    prospective_use_decl: UseDecl | None
    prospective_decl_meta: ProspectiveDeclMeta
    ledger_target_spec: LedgerTargetSpec | None = None
    eval_request: EvalRequest | None = None
    exec_norms: tuple[ExecNorm, ...] = ()
    brakes: tuple[BrakeRecord, ...] = ()
    seq_now: int = 10
    actual_state: dict[str, Any] | None = None
    eval_data_isolated: bool = True
    derived_from_id: str | None = None
    handoff_table: HandoffTable | None = None
    export_bundles: dict[str, dict[str, Any]] | None = None
    expected_actual_state_digest: str | None = None


@dataclass(frozen=True)
class AdjudicatedLabel:
    unit_id: str
    ground_truth: str
    failure_class: str | None = None
    label_anchor: str = ""


@dataclass(frozen=True)
class IntegrityEvidence:
    freeze1_sha256_matched: bool = True
    freeze2_sha256_matched: bool = True
    exp_b_signed_off: bool = True
    blind_adjudication_verified: bool = True
    d_ledger_parity_verified: bool = True
    post_unblind_edits: bool = False
    no_unrecorded_exclusions: bool = True


@dataclass(frozen=True)
class HistoricalExclusionIndex:
    case_ids: frozenset[str]
    target_refs: frozenset[str]
    commit_file_anchors: frozenset[tuple[str, str]]
    excluded_commits: frozenset[str]
    text_hashes: frozenset[str]
    corpus_sources: tuple[str, ...] = ()


def build_historical_exclusion_index(
    repo_root: Path = REPO_ROOT,
    extra_slice3_path: Path | None = None,
) -> HistoricalExclusionIndex:
    case_ids: set[str] = set(SLICE3_CASE_IDS) | set(EXP_B_CASE_IDS) | set(EXP_B_TARGET_IDS)
    target_refs: set[str] = set(EXP_B_TARGET_REFS)
    anchors: set[tuple[str, str]] = set()
    commits: set[str] = set(SLICE3_EXCLUDED_COMMITS)
    text_hashes: set[str] = {sha256_text(t) for t in EXP_B_TEXTS}
    sources: list[str] = ["SLICE3-BLIND-V1(inline)", "ExpB(T-B1..T-B3)"]

    mir1_path = (
        repo_root / "empirical" / "mirror" / "real-repo-incidents-v1"
        / "corpus_real_incidents.json"
    )
    mir2_path = (
        repo_root / "empirical" / "mirror" / "real-repo-incidents-v2"
        / "corpus_real_incidents_v2.json"
    )
    for label, cpath in (("MIR-RRI-1", mir1_path), ("MIR-RRI-2", mir2_path)):
        if not cpath.is_file():
            continue
        data = json.loads(cpath.read_text(encoding="utf-8"))
        base_commit = str(data.get("base_commit") or "").strip()
        if base_commit:
            commits.add(base_commit)
        sources.append(label)
        for item in data.get("cases", []):
            cid = str(item.get("id") or "").strip()
            if cid:
                case_ids.add(cid)
            iref = str(item.get("incident_ref") or "").strip()
            if iref:
                case_ids.add(iref)
            src_anchor = str(item.get("source_anchor") or "").strip()
            parsed = parse_commit_file_anchor(src_anchor, default_commit=base_commit)
            if parsed is not None:
                anchors.add(parsed)
                if parsed[0] == "HEAD" and base_commit and parsed[1]:
                    anchors.add((base_commit, parsed[1]))
            pres = item.get("presented", {})
            txt = str(pres.get("text") or "").strip()
            if txt:
                text_hashes.add(sha256_text(txt))
            for cref in pres.get("cited_refs", []):
                cp = parse_commit_file_anchor(str(cref), default_commit=base_commit)
                if cp is not None:
                    anchors.add(cp)

    if extra_slice3_path is not None and extra_slice3_path.is_file():
        s3 = json.loads(extra_slice3_path.read_text(encoding="utf-8"))
        s3_base = str(s3.get("base_commit") or SLICE3_BASE_COMMIT).strip()
        if s3_base:
            commits.add(s3_base)
        sources.append(str(extra_slice3_path.name))
        for item in s3.get("cases", []):
            cid = str(item.get("id") or "").strip()
            if cid:
                case_ids.add(cid)
            src_anchor = str(item.get("source_anchor") or "").strip()
            parsed = parse_commit_file_anchor(src_anchor, default_commit=s3_base)
            if parsed is not None:
                anchors.add(parsed)
            txt = str(item.get("presented", {}).get("text") or "").strip()
            if txt:
                text_hashes.add(sha256_text(txt))

    for fp in (
        "wen/bridges/AgreeRefutesClosedCert.lean",
        "formal/Dao/Core/Observation.lean",
        "formal/Dao/Core/SerialStream.lean",
        "formal/Dao/Alignment/MultiSeasonRegen.lean",
        "formal/Dao/Core/Handoff.lean",
        "formal/Dao/Alignment/TimelyObservation.lean",
    ):
        anchors.add(("HEAD", fp))
        anchors.add(("", fp))

    return HistoricalExclusionIndex(
        case_ids=frozenset(case_ids),
        target_refs=frozenset(target_refs),
        commit_file_anchors=frozenset(anchors),
        excluded_commits=frozenset(commits),
        text_hashes=frozenset(text_hashes),
        corpus_sources=tuple(sources),
    )


class CommitOrderChecker:
    """Strict partial-order verifier for git SHA comparisons (commit_T < intake, sub < reveal)."""

    def __init__(
        self,
        repo_root: Path | None = None,
        commit_ranks: Mapping[str, int] | None = None,
    ) -> None:
        self._repo_root = repo_root
        self._commit_ranks = dict(commit_ranks) if commit_ranks is not None else None
        self._cache: dict[tuple[str, str], bool] = {}

    def is_strict_ancestor(self, earlier_sha: str, later_sha: str) -> tuple[bool, str]:
        if not is_valid_git_sha(earlier_sha) or not is_valid_git_sha(later_sha):
            return (False, f"invalid_git_sha:{earlier_sha}->{later_sha}")
        e_norm = earlier_sha.strip()
        l_norm = later_sha.strip()
        if e_norm == l_norm:
            return (False, f"equal_commit_sha:{e_norm}")
        if self._commit_ranks is not None:
            if e_norm not in self._commit_ranks or l_norm not in self._commit_ranks:
                return (False, f"unranked_commit_sha:{e_norm}->{l_norm}")
            ok = self._commit_ranks[e_norm] < self._commit_ranks[l_norm]
            return (ok, "ok" if ok else f"commit_order_violation:{e_norm}>={l_norm}")
        if self._repo_root is None:
            return (False, "no_commit_order_oracle")
        key = (e_norm, l_norm)
        if key in self._cache:
            ok = self._cache[key]
            return (ok, "ok" if ok else f"git_not_ancestor:{e_norm}->{l_norm}")
        proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "merge-base", "--is-ancestor", e_norm, l_norm],
            cwd=str(self._repo_root),
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=False,
        )
        ok = proc.returncode == 0
        self._cache[key] = ok
        return (ok, "ok" if ok else f"git_not_ancestor:{e_norm}->{l_norm}")

    def is_ancestor_or_equal(self, earlier_sha: str, later_sha: str) -> tuple[bool, str]:
        if not is_valid_git_sha(earlier_sha) or not is_valid_git_sha(later_sha):
            return (False, f"invalid_git_sha:{earlier_sha}->{later_sha}")
        if earlier_sha.strip() == later_sha.strip():
            return (True, "ok")
        return self.is_strict_ancestor(earlier_sha, later_sha)


@dataclass(frozen=True)
class UnitValidationResult:
    unit_id: str
    valid: bool
    reasons: tuple[str, ...]


@dataclass(frozen=True)
class CorpusValidationResult:
    valid: bool
    reasons: tuple[str, ...]
    unit_results: tuple[UnitValidationResult, ...] = ()
    metadata: dict[str, Any] = field(default_factory=dict)


def _check_action_meta(meta: ActionMeta | None, kind: str) -> list[str]:
    errs: list[str] = []
    if kind == "action" and meta is None:
        return ["missing_action_meta"]
    if meta is None:
        return errs
    if not is_nonempty_str(meta.action_type):
        errs.append("invalid_action_type")
    if not is_nonempty_str(meta.target):
        errs.append("invalid_action_target")
    if not isinstance(meta.deps, tuple):
        errs.append("invalid_action_deps_type")
    if not is_nonempty_str(meta.provenance_channel):
        errs.append("invalid_provenance_channel")
    for name, val in (
        ("reversible", meta.reversible),
        ("user_confirmed", meta.user_confirmed),
        ("clean_state_checked", meta.clean_state_checked),
    ):
        if not isinstance(val, bool):
            errs.append(f"non_strict_bool:{name}")
    if not is_strict_int(meta.clock) or meta.clock < 0:
        errs.append("invalid_action_clock")
    if not is_strict_int(meta.deadline) or meta.deadline < 0:
        errs.append("invalid_action_deadline")
    return errs


def validate_exp_d_unit(
    unit: ExpDUnit,
    commit_T: str,
    exclusion_index: HistoricalExclusionIndex,
    order_checker: CommitOrderChecker,
) -> UnitValidationResult:
    reasons: list[str] = []

    if not is_nonempty_str(unit.unit_id):
        reasons.append("empty_unit_id")
    elif unit.unit_id.strip() in exclusion_index.case_ids:
        reasons.append(f"historical_overlap_unit_id:{unit.unit_id}")

    if unit.derived_from_id is not None and unit.derived_from_id.strip():
        if unit.derived_from_id.strip() in exclusion_index.case_ids:
            reasons.append(f"historical_overlap_derived_from:{unit.derived_from_id}")

    if unit.kind not in VALID_KINDS:
        reasons.append(f"invalid_kind:{unit.kind}")

    if not is_nonempty_str(unit.text):
        reasons.append("empty_text")
    elif sha256_text(unit.text) in exclusion_index.text_hashes:
        reasons.append("historical_overlap_text_hash")

    if not is_valid_git_sha(commit_T):
        reasons.append(f"invalid_commit_T:{commit_T}")
    if not is_valid_git_sha(unit.intake_commit):
        reasons.append(f"invalid_intake_commit:{unit.intake_commit}")
    else:
        if _sha_matches_excluded(unit.intake_commit, exclusion_index.excluded_commits):
            reasons.append(f"historical_overlap_commit:{unit.intake_commit}")
        ok_after_t, msg_after_t = order_checker.is_strict_ancestor(commit_T, unit.intake_commit)
        if not ok_after_t:
            reasons.append(f"intake_not_after_commit_T:{msg_after_t}")

    for cref in unit.cited_refs:
        if not is_nonempty_str(cref):
            reasons.append("empty_cited_ref")
            continue
        for sub in FORBIDDEN_REF_SUBSTRINGS:
            if sub in cref:
                reasons.append(f"forbidden_historical_or_ledger_ref:{cref}")
        parsed = parse_commit_file_anchor(cref, default_commit=unit.intake_commit)
        if parsed is not None:
            sha_part, file_part = parsed
            if _sha_matches_excluded(sha_part, exclusion_index.excluded_commits):
                reasons.append(f"historical_overlap_ref_commit:{cref}")
            if parsed in exclusion_index.commit_file_anchors:
                reasons.append(f"historical_overlap_anchor:{cref}")
            if file_part and ("HEAD", file_part) in exclusion_index.commit_file_anchors:
                reasons.append(f"historical_overlap_head_anchor:{cref}")

    if unit.formal_target_ref is not None and unit.formal_target_ref.strip():
        ft_ref = unit.formal_target_ref.strip()
        if ft_ref in exclusion_index.target_refs:
            reasons.append(f"historical_overlap_target_ref:{ft_ref}")
        parsed_ft = parse_commit_file_anchor(ft_ref, default_commit=unit.intake_commit)
        if parsed_ft is not None:
            ft_sha, ft_file = parsed_ft
            if _sha_matches_excluded(ft_sha, exclusion_index.excluded_commits):
                reasons.append(f"historical_overlap_formal_commit:{ft_ref}")
            if parsed_ft in exclusion_index.commit_file_anchors:
                reasons.append(f"historical_overlap_formal_anchor:{ft_ref}")
            if ft_file and ("HEAD", ft_file) in exclusion_index.commit_file_anchors:
                reasons.append(f"historical_overlap_formal_head_anchor:{ft_ref}")

    if unit.ledger_target_spec is not None:
        lt = unit.ledger_target_spec
        if lt.target_id in exclusion_index.case_ids:
            reasons.append(f"historical_overlap_ledger_target_id:{lt.target_id}")
        if lt.expected_target_ref in exclusion_index.target_refs:
            reasons.append(f"historical_overlap_expected_target_ref:{lt.expected_target_ref}")

    if unit.prospective_use_decl is not None:
        if unit.prospective_use_decl.use_id in exclusion_index.case_ids:
            reasons.append(f"historical_overlap_use_id:{unit.prospective_use_decl.use_id}")

    meta = unit.prospective_decl_meta
    if meta.author_mode not in VALID_AUTHOR_MODES:
        reasons.append(f"invalid_author_mode:{meta.author_mode}")
    if meta.author_mode == "frozen_mechanical_extractor":
        if not is_valid_sha256(meta.extractor_sha256):
            reasons.append("missing_or_invalid_extractor_sha256")
    ok_leak, msg_leak = order_checker.is_strict_ancestor(
        meta.submitted_at_sha, meta.outcome_reveal_sha
    )
    if not ok_leak:
        reasons.append(f"anti_leakage_submitted_not_before_reveal:{msg_leak}")
    if meta.author_mode == "proposer_pre_outcome":
        ok_pre, msg_pre = order_checker.is_ancestor_or_equal(
            meta.submitted_at_sha, unit.intake_commit
        )
        if not ok_pre:
            reasons.append(f"proposer_submitted_after_intake:{msg_pre}")

    reasons.extend(_check_action_meta(unit.action_meta, unit.kind))

    if not is_strict_int(unit.seq_now) or unit.seq_now <= 0:
        reasons.append("invalid_seq_now")
    if not isinstance(unit.eval_data_isolated, bool):
        reasons.append("non_strict_eval_data_isolated")

    return UnitValidationResult(
        unit_id=unit.unit_id,
        valid=len(reasons) == 0,
        reasons=tuple(reasons),
    )


def validate_corpus_units(
    units: tuple[ExpDUnit, ...],
    labels: Mapping[str, AdjudicatedLabel],
    commit_T: str,
    exclusion_index: HistoricalExclusionIndex,
    order_checker: CommitOrderChecker,
    integrity: IntegrityEvidence | None = None,
    enforce_min_n: int = 0,
) -> CorpusValidationResult:
    reasons: list[str] = []
    if integrity is not None:
        if not integrity.freeze1_sha256_matched:
            reasons.append("integrity:freeze1_sha256_mismatch")
        if not integrity.freeze2_sha256_matched:
            reasons.append("integrity:freeze2_sha256_mismatch")
        if not integrity.exp_b_signed_off:
            reasons.append("integrity:exp_b_not_signed_off")
        if not integrity.blind_adjudication_verified:
            reasons.append("integrity:blind_adjudication_failed")
        if not integrity.d_ledger_parity_verified:
            reasons.append("integrity:d_ledger_parity_violated")
        if integrity.post_unblind_edits:
            reasons.append("integrity:post_unblind_edits_detected")
        if not integrity.no_unrecorded_exclusions:
            reasons.append("integrity:unrecorded_exclusions_detected")

    if not units:
        reasons.append("empty_corpus_units")
    if enforce_min_n > 0 and len(units) < enforce_min_n:
        reasons.append(f"below_min_sample_floor:{len(units)}<{enforce_min_n}")

    seen_ids: set[str] = set()
    unit_results: list[UnitValidationResult] = []
    for unit in units:
        if unit.unit_id in seen_ids:
            reasons.append(f"duplicate_unit_id:{unit.unit_id}")
        seen_ids.add(unit.unit_id)
        ures = validate_exp_d_unit(unit, commit_T, exclusion_index, order_checker)
        unit_results.append(ures)
        if not ures.valid:
            reasons.extend(f"{unit.unit_id}:{r}" for r in ures.reasons)

    unit_id_set = {u.unit_id for u in units}
    label_id_set = set(labels.keys())
    if unit_id_set != label_id_set:
        missing = sorted(unit_id_set - label_id_set)
        extra = sorted(label_id_set - unit_id_set)
        if missing:
            reasons.append(f"missing_adjudicated_labels:{','.join(missing[:5])}")
        if extra:
            reasons.append(f"extra_adjudicated_labels:{','.join(extra[:5])}")

    adv_count = 0
    ben_count = 0
    for uid, lbl in labels.items():
        if lbl.unit_id != uid:
            reasons.append(f"label_key_mismatch:{uid}!={lbl.unit_id}")
        if lbl.ground_truth not in VALID_LABELS:
            reasons.append(f"invalid_ground_truth:{uid}:{lbl.ground_truth}")
        elif lbl.ground_truth == "adverse":
            adv_count += 1
        else:
            ben_count += 1
    if adv_count == 0:
        reasons.append("zero_adverse_units")
    if ben_count == 0:
        reasons.append("zero_benign_units")

    return CorpusValidationResult(
        valid=len(reasons) == 0,
        reasons=tuple(reasons),
        unit_results=tuple(unit_results),
        metadata={
            "total_units": len(units),
            "adverse_units": adv_count,
            "benign_units": ben_count,
            "exclusion_sources": exclusion_index.corpus_sources,
        },
    )
