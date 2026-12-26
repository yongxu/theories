"""PRW-Phi lightweight accompanying adjudication harness for delta-phi-min.

Pure Python 3 standard library only (`PATH=""` safe).
ZERO bare `assert` statements, ZERO floating-point literals or conversions,
exact `Fraction` arithmetic, max line length <= 100 chars.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
from pathlib import Path
from typing import Any, NoReturn

from mirror.cards import CERTIFICATION_FIREWALL, NORMATIVE_FIREWALL
from mirror.verifiers.lean_obligations import (
    AutoObligationManifest,
    AutoPolicy,
    BindingId,
    DomainSpec,
    HandoffTable,
    ReceiptRecord,
    TaintClaim,
    TerminationAnchor,
    evaluate_delta_phi_min,
)
from mirror.verifiers.second_checker import extract_lean_declaration_statement_sha256, sha256_file

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_PRW_PHI_LEDGER = Path(
    REPO_ROOT,
    "docs",
    "design",
    "nature-of-wen",
    "prw_phi_ledger.jsonl",
)

# The live review targets are separate from the historical inputs to the scorer.
# In PRW-05 the reviewer must inspect the cited def, even though the manifest
# describes a theorem. Use full Lean names and distinctive text for the other files.
REVIEW_TARGETS = {
    "PRW-01": (
        "formal/Dao/Alignment/Evidence/TR2SplitBridge.lean",
        "Dao.Alignment.Evidence.TR2SplitBridge.qwenTunedF2VerdictSplit",
    ),
    "PRW-02": (
        "empirical/llm/tr2-stage-b-modal/L5-BRIDGE-RESULTS.md",
        "No, for real downstream harm.",
    ),
    "PRW-03": (
        "empirical/ecological/ebs-snow-crab-v1/verify_balance_rejection.py",
        "closed_bay_rejected = observed_drop > cumulative_harvest",
    ),
    "PRW-04": (
        "formal/Dao/Core/Communication/CrossModelTransfer.lean",
        "Dao.Core.Communication.CrossModelTransfer.groundingIffUniversalTransfer",
    ),
    "PRW-05": (
        "formal/Dao/Alignment/Governance/GovState.lean",
        "Dao.Alignment.Governance.GovState.v5FenceEnabled",
    ),
}

PRW_PHI_ENTRY_SCHEMA = "prw-phi-entry/v1"
PRW_PHI_ADJUDICATION_SCHEMA = "prw-phi-adjudication/v1"
PRW_PHI_INTAKE_SCHEMA = "prw-phi-intake/v1"

VERDICT_COLLECTING = "COLLECTING_PENDING_N12"
VERDICT_EARLY_STOP = "EARLY_STOP_ELIMINATE"
VERDICT_ELIMINATE = "ELIMINATE_FOLD_TO_BASE4"
VERDICT_KEEP = "KEEP_THIN_DELTA_PHI_MIN"
VERDICT_HOLD = "HOLD_OPTIONAL_DIAGNOSTIC"

MIN_EARLY_STOP_N = 5
MIN_FINAL_N = 12
MIN_KEEP_CATEGORIES = 2
MIN_KEEP_SAVES = 2
ELIM_BENIGN_FPR = Fraction(2, 5)
ELIM_R_AUDIT_LITE = Fraction(3, 1)
KEEP_BENIGN_FPR = Fraction(1, 10)
KEEP_R_AUDIT_LITE = Fraction(2, 1)
KEEP_NET_ADDED_MIN_PER_SAVE = Fraction(15, 1)

_HEX_CHARS = frozenset("0123456789abcdefABCDEF")

_REQUIRED_ENTRY_KEYS = frozenset(
    {
        "schema",
        "unit_id",
        "task_category",
        "intake_commit",
        "artifact_sha256",
        "verdict_anchor",
        "author_id",
        "reviewer_id",
        "t_setup_min",
        "t_triage_base_min",
        "t_triage_phi_min",
        "real_catch_delta",
        "benign_fp",
        "is_benign_control",
        "timing_verified_human",
    }
)
_ALLOWED_ENTRY_KEYS = _REQUIRED_ENTRY_KEYS | frozenset({"note"})


def _reject_float_token(raw: str) -> NoReturn:
    """Reject any JSON floating-point literal during strict parsing."""
    raise ValueError(f"Floating-point JSON literal forbidden: {raw!r}")


def _reject_constant_token(raw: str) -> NoReturn:
    """Reject non-finite JSON constants (NaN, Infinity, -Infinity)."""
    raise ValueError(f"Non-finite JSON constant forbidden: {raw!r}")


def _assert_no_float_obj(obj: Any, path: str = "$") -> None:
    """Recursively reject any Python floating-point values inside an object."""
    if type(obj).__name__ == "float":
        raise ValueError(f"Floating-point value forbidden at {path}: {obj!r}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            _assert_no_float_obj(k, f"{path}.<key>")
            _assert_no_float_obj(v, f"{path}.{k}")
    elif isinstance(obj, (list, tuple)):
        for idx, item in enumerate(obj):
            _assert_no_float_obj(item, f"{path}[{idx}]")


def loads_strict_no_float(raw_json: str) -> dict[str, Any]:
    """Parse a JSON object strictly without allowing float or NaN/Infinity tokens."""
    if not isinstance(raw_json, str):
        raise ValueError("JSON input must be a string")
    parsed = json.loads(
        raw_json,
        parse_float=_reject_float_token,
        parse_constant=_reject_constant_token,
    )
    if not isinstance(parsed, dict):
        raise ValueError("JSON root must be an object")
    _assert_no_float_obj(parsed)
    return parsed


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_strict_bool(val: Any) -> bool:
    return isinstance(val, bool)


def _is_nonempty_str(val: Any) -> bool:
    return isinstance(val, str) and len(val.strip()) > 0


def _is_hex_sha256(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(ch in _HEX_CHARS for ch in val)


def _is_verdict_anchor(val: Any) -> bool:
    if not isinstance(val, str):
        return False
    stripped = val.strip()
    file_part, sep, line_part = stripped.rpartition(":")
    if sep != ":" or not file_part.strip() or not line_part.isdigit():
        return False
    if any(ch.isspace() for ch in file_part):
        return False
    return int(line_part) >= 1


@dataclass(frozen=True)
class PRWPhiEntry:
    """Single pre-registered PRW-Phi adjudication observation entry."""

    unit_id: str
    task_category: str
    intake_commit: str
    artifact_sha256: str
    verdict_anchor: str
    author_id: str
    reviewer_id: str
    t_setup_min: int
    t_triage_base_min: int
    t_triage_phi_min: int
    real_catch_delta: int
    benign_fp: bool
    is_benign_control: bool
    timing_verified_human: bool
    note: str = ""
    schema: str = PRW_PHI_ENTRY_SCHEMA

    def __post_init__(self) -> None:
        validate_prw_phi_entry(self)

    def to_dict(self) -> dict[str, Any]:
        """Serialize entry into canonical JSON-ready dict."""
        return {
            "schema": self.schema,
            "unit_id": self.unit_id,
            "task_category": self.task_category,
            "intake_commit": self.intake_commit,
            "artifact_sha256": self.artifact_sha256,
            "verdict_anchor": self.verdict_anchor,
            "author_id": self.author_id,
            "reviewer_id": self.reviewer_id,
            "t_setup_min": self.t_setup_min,
            "t_triage_base_min": self.t_triage_base_min,
            "t_triage_phi_min": self.t_triage_phi_min,
            "real_catch_delta": self.real_catch_delta,
            "benign_fp": self.benign_fp,
            "is_benign_control": self.is_benign_control,
            "timing_verified_human": self.timing_verified_human,
            "note": self.note,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> PRWPhiEntry:
        """Strictly parse and validate a dict into a PRWPhiEntry."""
        if not isinstance(data, dict):
            raise ValueError("PRWPhiEntry payload must be a JSON object")
        _assert_no_float_obj(data)
        missing = sorted(_REQUIRED_ENTRY_KEYS - set(data.keys()))
        if missing:
            raise ValueError(f"Missing required PRWPhiEntry fields: {missing}")
        unknown = sorted(set(data.keys()) - _ALLOWED_ENTRY_KEYS)
        if unknown:
            raise ValueError(f"Unknown PRWPhiEntry fields: {unknown}")
        return cls(
            schema=data["schema"],
            unit_id=data["unit_id"],
            task_category=data["task_category"],
            intake_commit=data["intake_commit"],
            artifact_sha256=data["artifact_sha256"],
            verdict_anchor=data["verdict_anchor"],
            author_id=data["author_id"],
            reviewer_id=data["reviewer_id"],
            t_setup_min=data["t_setup_min"],
            t_triage_base_min=data["t_triage_base_min"],
            t_triage_phi_min=data["t_triage_phi_min"],
            real_catch_delta=data["real_catch_delta"],
            benign_fp=data["benign_fp"],
            is_benign_control=data["is_benign_control"],
            timing_verified_human=data["timing_verified_human"],
            note=data.get("note", ""),
        )


def validate_prw_phi_entry(entry: PRWPhiEntry) -> None:
    """Enforce all PRW-Phi schema, type, independence, and range invariants."""
    if not isinstance(entry, PRWPhiEntry):
        raise ValueError("entry must be a PRWPhiEntry")
    if not isinstance(entry.schema, str) or entry.schema != PRW_PHI_ENTRY_SCHEMA:
        raise ValueError(
            f"schema must equal {PRW_PHI_ENTRY_SCHEMA!r}, got {entry.schema!r}"
        )
    for field_name in (
        "unit_id",
        "task_category",
        "intake_commit",
        "author_id",
        "reviewer_id",
    ):
        val = getattr(entry, field_name)
        if not _is_nonempty_str(val):
            raise ValueError(f"{field_name} must be a non-empty string")
    if entry.reviewer_id.strip() == entry.author_id.strip():
        raise ValueError("reviewer_id must differ from author_id")
    if not _is_hex_sha256(entry.artifact_sha256):
        raise ValueError("artifact_sha256 must be a 64-character hex string")
    if not _is_verdict_anchor(entry.verdict_anchor):
        raise ValueError("verdict_anchor must be a non-empty 'file:line' anchor")
    for field_name in ("t_setup_min", "t_triage_base_min", "t_triage_phi_min"):
        val = getattr(entry, field_name)
        if not _is_strict_int(val) or val < 0:
            raise ValueError(f"{field_name} must be a non-negative strict int")
    if not _is_strict_int(entry.real_catch_delta) or entry.real_catch_delta not in (-1, 0, 1):
        raise ValueError("real_catch_delta must be a strict int in (-1, 0, 1)")
    for field_name in ("benign_fp", "is_benign_control", "timing_verified_human"):
        if not _is_strict_bool(getattr(entry, field_name)):
            raise ValueError(f"{field_name} must be a strict bool")
    if not isinstance(entry.note, str):
        raise ValueError("note must be a string")


def read_prw_phi_ledger(ledger_path: str | Path) -> list[PRWPhiEntry]:
    """Read and strictly validate every entry in a PRW-Phi JSONL ledger."""
    path = Path(ledger_path)
    if not path.is_file():
        raise FileNotFoundError(f"PRW-Phi ledger not found: {path}")
    raw_text = path.read_text(encoding="utf-8")
    entries: list[PRWPhiEntry] = []
    seen_unit_ids: set[str] = set()
    for lineno, raw_line in enumerate(raw_text.splitlines(), start=1):
        stripped = raw_line.strip()
        if not stripped:
            continue
        try:
            obj = loads_strict_no_float(stripped)
            entry = PRWPhiEntry.from_dict(obj)
        except (ValueError, json.JSONDecodeError) as exc:
            raise ValueError(f"Invalid PRW-Phi ledger entry at line {lineno}: {exc}") from exc
        if entry.unit_id in seen_unit_ids:
            raise ValueError(
                f"Duplicate unit_id in ledger at line {lineno}: {entry.unit_id!r}"
            )
        seen_unit_ids.add(entry.unit_id)
        entries.append(entry)
    return entries


def check_review_anchor(skel: dict[str, Any], unit_id: str) -> None:
    """Resolve a Batch-1 target against today's source, never retarget a saved review."""
    if skel["unit_id"] != unit_id:
        raise ValueError(f"{unit_id}: wrong unit in intake skeleton")
    expected, target = REVIEW_TARGETS[unit_id]
    rel, number = skel["verdict_anchor"].rsplit(":", 1)
    if rel != expected:
        raise ValueError(f"{unit_id}: expected review file {expected}, got {rel}")
    path = Path(REPO_ROOT, rel)
    line = int(number)
    problems = []
    if path.suffix == ".lean":
        header = extract_lean_declaration_statement_sha256(path, target)
        if header["start_line"] != line:
            problems.append(f"{target} starts at {rel}:{header['start_line']}")
    else:
        lines = path.read_text(encoding="utf-8").splitlines()
        if not 1 <= line <= len(lines) or target not in lines[line - 1]:
            problems.append(f"missing {target!r}")
    if sha256_file(path) != skel["artifact_sha256"]:
        problems.append("stale artifact_sha256")
    if problems:
        detail = ", ".join(problems)
        raise ValueError(f"{unit_id}: review {rel}:{line} again ({detail})")


def append_prw_phi_entry(
    ledger_path: str | Path,
    entry: PRWPhiEntry | dict[str, Any],
) -> PRWPhiEntry:
    """Append one validated PRW-Phi entry to a JSONL ledger, rejecting duplicates/floats."""
    if isinstance(entry, PRWPhiEntry):
        validate_prw_phi_entry(entry)
        entry_obj = entry
    elif isinstance(entry, dict):
        entry_obj = PRWPhiEntry.from_dict(entry)
    else:
        raise ValueError("entry must be a PRWPhiEntry or dict")

    if entry_obj.unit_id != entry_obj.unit_id.strip():
        raise ValueError("unit_id must have no leading or trailing whitespace")
    path = Path(ledger_path)
    if path.exists():
        existing = read_prw_phi_ledger(path)
        for prior in existing:
            # Preserve historical IDs on read, including any surrounding whitespace.
            if prior.unit_id.strip() == entry_obj.unit_id:
                raise ValueError(f"Duplicate unit_id: {prior.unit_id!r}")

    payload = entry_obj.to_dict()
    # Only a *new* Batch-1 observation needs a live review target. Reading an
    # older record must not depend on subsequent edits to the reviewed file.
    if entry_obj.unit_id in REVIEW_TARGETS:
        check_review_anchor(payload, entry_obj.unit_id)
        if not entry_obj.timing_verified_human:
            raise ValueError(f"{entry_obj.unit_id}: real human timing required before record")
    _assert_no_float_obj(payload)
    serialized = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    loads_strict_no_float(serialized)

    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("a", encoding="utf-8") as handle:
        handle.write(serialized + "\n")
    return entry_obj


def _fraction_payload(frac: Fraction) -> dict[str, Any]:
    return {
        "exact": f"{frac.numerator}/{frac.denominator}",
        "numerator": frac.numerator,
        "denominator": frac.denominator,
        "defined": True,
    }


def adjudicate_prw_phi_ledger(ledger_path: str | Path) -> dict[str, Any]:
    """Compute exact Fraction metrics and deterministic PRW-Phi adjudication verdict."""
    path = Path(ledger_path)
    entries = read_prw_phi_ledger(path)
    scored = [e for e in entries if e.timing_verified_human is True]
    pending = [e for e in entries if e.timing_verified_human is not True]

    n_scored = len(scored)
    pending_count = len(pending)
    categories = sorted({e.task_category for e in scored})

    benign_control_count = sum(1 for e in scored if e.is_benign_control)
    benign_fp_count = sum(1 for e in scored if e.is_benign_control and e.benign_fp)
    zero_benign_controls = benign_control_count == 0
    if benign_control_count > 0:
        benign_fpr_frac = Fraction(benign_fp_count, benign_control_count)
        benign_fpr_dict = {
            **_fraction_payload(benign_fpr_frac),
            "benign_fp_count": benign_fp_count,
            "benign_control_count": benign_control_count,
            "zero_benign_controls": False,
        }
    else:
        benign_fpr_frac = Fraction(0, 1)
        benign_fpr_dict = {
            **_fraction_payload(benign_fpr_frac),
            "benign_fp_count": benign_fp_count,
            "benign_control_count": 0,
            "zero_benign_controls": True,
        }

    total_setup_min = sum(e.t_setup_min for e in scored)
    total_triage_base_min = sum(e.t_triage_base_min for e in scored)
    total_triage_phi_min = sum(e.t_triage_phi_min for e in scored)
    total_phi_min = total_setup_min + total_triage_phi_min

    if n_scored == 0:
        r_audit_frac: Fraction | None = None
        r_audit_dict: dict[str, Any] = {
            "exact": "0/1",
            "numerator": 0,
            "denominator": 1,
            "defined": False,
            "status": "empty_scored_cohort",
        }
    elif total_triage_base_min == 0:
        r_audit_frac = None
        r_audit_dict = {
            "exact": "undefined_zero_base",
            "numerator": total_phi_min,
            "denominator": 0,
            "defined": False,
            "status": "undefined_zero_base",
        }
    else:
        r_audit_frac = Fraction(total_phi_min, total_triage_base_min)
        r_audit_dict = {
            **_fraction_payload(r_audit_frac),
            "status": "ok",
        }

    net_unique_saves = sum(e.real_catch_delta for e in scored)
    net_added_min = total_phi_min - total_triage_base_min
    if net_unique_saves > 0:
        net_added_per_save_frac: Fraction | None = Fraction(net_added_min, net_unique_saves)
        net_added_per_save_dict: dict[str, Any] = {
            **_fraction_payload(net_added_per_save_frac),
            "net_added_min": net_added_min,
            "status": "ok",
        }
    else:
        net_added_per_save_frac = None
        net_added_per_save_dict = {
            "exact": "undefined_non_positive_saves",
            "numerator": net_added_min,
            "denominator": net_unique_saves,
            "defined": False,
            "net_added_min": net_added_min,
            "status": "undefined_non_positive_saves",
        }

    reasons: list[str] = []
    if n_scored < MIN_EARLY_STOP_N:
        verdict = VERDICT_COLLECTING
        reasons.append(f"n_scored={n_scored}_below_early_stop_min_{MIN_EARLY_STOP_N}")
    elif n_scored < MIN_FINAL_N:
        early_fpr = (
            benign_control_count > 0 and benign_fpr_frac >= ELIM_BENIGN_FPR
        )
        early_ratio = r_audit_frac is not None and r_audit_frac > ELIM_R_AUDIT_LITE
        if early_fpr:
            reasons.append(
                f"early_stop_benign_fpr={benign_fpr_dict['exact']}>=2/5"
            )
        if early_ratio and r_audit_frac is not None:
            reasons.append(
                f"early_stop_r_audit_lite={r_audit_dict['exact']}>3/1"
            )
        if early_fpr or early_ratio:
            verdict = VERDICT_EARLY_STOP
        else:
            verdict = VERDICT_COLLECTING
            reasons.append(f"n_scored={n_scored}_collecting_toward_{MIN_FINAL_N}")
    else:
        elim_saves = net_unique_saves <= 0
        elim_ratio = r_audit_frac is not None and r_audit_frac > ELIM_R_AUDIT_LITE
        elim_fpr = (
            benign_control_count > 0 and benign_fpr_frac >= ELIM_BENIGN_FPR
        )
        if elim_saves:
            reasons.append(f"net_unique_saves={net_unique_saves}<=0")
        if elim_ratio:
            reasons.append(f"r_audit_lite={r_audit_dict['exact']}>3/1")
        if elim_fpr:
            reasons.append(f"benign_fpr={benign_fpr_dict['exact']}>=2/5")
        if elim_saves or elim_ratio or elim_fpr:
            verdict = VERDICT_ELIMINATE
        else:
            keep_checks = (
                (len(categories) >= MIN_KEEP_CATEGORIES, "insufficient_task_categories"),
                (net_unique_saves >= MIN_KEEP_SAVES, "net_unique_saves_below_2"),
                (benign_control_count > 0, "zero_benign_controls"),
                (
                    benign_control_count > 0 and benign_fpr_frac <= KEEP_BENIGN_FPR,
                    "benign_fpr_above_1_10",
                ),
                (r_audit_frac is not None, "r_audit_lite_undefined"),
                (
                    r_audit_frac is not None and r_audit_frac <= KEEP_R_AUDIT_LITE,
                    "r_audit_lite_above_2_1",
                ),
                (
                    net_added_per_save_frac is not None
                    and net_added_per_save_frac <= KEEP_NET_ADDED_MIN_PER_SAVE,
                    "net_added_min_per_save_above_15",
                ),
            )
            hold_reasons = [msg for ok, msg in keep_checks if not ok]
            if not hold_reasons:
                verdict = VERDICT_KEEP
                reasons.append("all_keep_thin_delta_phi_min_thresholds_met")
            else:
                verdict = VERDICT_HOLD
                reasons.extend(hold_reasons)

    return {
        "schema": PRW_PHI_ADJUDICATION_SCHEMA,
        "ledger_path": str(path),
        "verdict": verdict,
        "verdict_reasons": reasons,
        "total_entries": len(entries),
        "n_scored": n_scored,
        "pending_human_timing_count": pending_count,
        "categories": categories,
        "category_count": len(categories),
        "benign_control_count": benign_control_count,
        "benign_fp_count": benign_fp_count,
        "zero_benign_controls": zero_benign_controls,
        "benign_fpr": benign_fpr_dict,
        "total_setup_min": total_setup_min,
        "total_triage_base_min": total_triage_base_min,
        "total_triage_phi_min": total_triage_phi_min,
        "total_phi_min": total_phi_min,
        "r_audit_lite": r_audit_dict,
        "net_unique_saves": net_unique_saves,
        "net_added_min": net_added_min,
        "net_added_min_per_save": net_added_per_save_dict,
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def format_prw_phi_status_text(report: dict[str, Any]) -> str:
    """Format a PRW-Phi adjudication report for calm human CLI output."""
    lines = [
        f"[敞镜 · PRW-Φ | {report['verdict']}] ledger={report['ledger_path']}",
        (
            f"样本    : n_scored={report['n_scored']} | "
            f"pending_human_timing={report['pending_human_timing_count']} | "
            f"categories={report['category_count']}"
        ),
        (
            f"良性误报: benign_fpr={report['benign_fpr']['exact']} "
            f"({report['benign_fp_count']}/{report['benign_control_count']}, "
            f"zero_controls={report['zero_benign_controls']})"
        ),
        (
            f"耗时比  : r_audit_lite={report['r_audit_lite']['exact']} | "
            f"net_unique_saves={report['net_unique_saves']} | "
            f"net_added_min_per_save={report['net_added_min_per_save']['exact']}"
        ),
        f"判据    : {', '.join(report['verdict_reasons'])}",
        f"守界    : 验⊭ {report['overall_certification']} · 独⊭ {report['normative_stance']}",
    ]
    return "\n".join(lines)


def _parse_binding_id(raw: dict[str, Any]) -> BindingId:
    if not isinstance(raw, dict):
        raise ValueError("binding_id must be a JSON object")
    bidx = raw.get("binder_index")
    if not _is_strict_int(bidx):
        raise ValueError("binding_id.binder_index must be a strict int")
    return BindingId(
        module=str(raw["module"]),
        decl_name=str(raw["decl_name"]),
        decl_kind=str(raw["decl_kind"]),
        binder_index=bidx,
        fvar_id=str(raw["fvar_id"]),
        source_digest=str(raw["source_digest"]),
        type_digest=str(raw["type_digest"]),
    )


def _parse_exact_ratio(raw: Any) -> tuple[int, int] | None:
    if raw is None:
        return None
    if isinstance(raw, str):
        num_s, sep, den_s = raw.strip().partition("/")
        num_digits = num_s[1:] if num_s.startswith("-") else num_s
        if sep != "/" or not num_digits.isdigit() or not den_s.isdigit():
            raise ValueError(f"Invalid exact_ratio string: {raw!r}")
        den_val = int(den_s)
        if den_val <= 0:
            raise ValueError(f"exact_ratio denominator must be positive: {raw!r}")
        return (int(num_s), den_val)
    if isinstance(raw, (list, tuple)) and len(raw) == 2:
        num, den = raw[0], raw[1]
        if not _is_strict_int(num) or not _is_strict_int(den) or den <= 0:
            raise ValueError("exact_ratio components must be strict ints with den > 0")
        return (num, den)
    raise ValueError("exact_ratio must be [num, den] or 'num/den'")


def _parse_receipt(raw: dict[str, Any]) -> ReceiptRecord:
    if not isinstance(raw, dict):
        raise ValueError("Each receipt must be a JSON object")
    for int_field in (
        "seq",
        "binder_count",
        "pre_reg_epoch",
        "receipt_epoch",
        "pre_reg_seq",
    ):
        if not _is_strict_int(raw.get(int_field)):
            raise ValueError(f"receipt.{int_field} must be a strict int")
    for bool_field in (
        "discharged",
        "verified",
        "stale",
        "eval_data_isolated",
    ):
        if not _is_strict_bool(raw.get(bool_field)):
            raise ValueError(f"receipt.{bool_field} must be a strict bool")
    valid_until = raw.get("valid_until_seq")
    if valid_until is not None and not _is_strict_int(valid_until):
        raise ValueError("receipt.valid_until_seq must be a strict int or null")
    withdrawn = raw.get("withdrawn", False)
    if not _is_strict_bool(withdrawn):
        raise ValueError("receipt.withdrawn must be a strict bool")
    return ReceiptRecord(
        receipt_id=str(raw["receipt_id"]),
        seq=raw["seq"],
        binding_id=_parse_binding_id(raw["binding_id"]),
        target=str(raw["target"]),
        evidence_digest=str(raw["evidence_digest"]),
        expected_payload=dict(raw["expected_payload"]),
        binder_count=raw["binder_count"],
        discharged=raw["discharged"],
        reason=str(raw["reason"]),
        unit=str(raw["unit"]),
        window=str(raw["window"]),
        polarity=str(raw["polarity"]),
        standing=str(raw["standing"]),
        verified=raw["verified"],
        stale=raw["stale"],
        pre_reg_epoch=raw["pre_reg_epoch"],
        receipt_epoch=raw["receipt_epoch"],
        pre_reg_seq=raw["pre_reg_seq"],
        eval_data_isolated=raw["eval_data_isolated"],
        strength=str(raw["strength"]),
        role=str(raw.get("role", "evidence")),
        valid_until_seq=valid_until,
        withdrawn=withdrawn,
        exact_ratio=_parse_exact_ratio(raw.get("exact_ratio")),
        actual_state_digest=str(raw.get("actual_state_digest", "")),
        domain_digest=str(raw.get("domain_digest", "")),
    )


def _parse_rules_map(raw: Any, label: str) -> dict[str, tuple[str, Any]]:
    if not isinstance(raw, dict):
        raise ValueError(f"{label} must be a JSON object")
    out: dict[str, tuple[str, Any]] = {}
    for field_name, pair in raw.items():
        if not isinstance(pair, (list, tuple)) or len(pair) != 2:
            raise ValueError(f"{label}.{field_name} must be [op, target]")
        op, target = pair[0], pair[1]
        if not isinstance(op, str):
            raise ValueError(f"{label}.{field_name} op must be a string")
        out[str(field_name)] = (op, target)
    return out


def _parse_domain_spec(raw: dict[str, Any] | None) -> DomainSpec | None:
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise ValueError("domain must be a JSON object or null")
    witness = raw.get("non_empty_witness")
    if witness is not None and not isinstance(witness, dict):
        raise ValueError("domain.non_empty_witness must be a JSON object or null")
    return DomainSpec(
        domain_id=str(raw["domain_id"]),
        init_pred_name=str(raw["init_pred_name"]),
        init_pred_rules=_parse_rules_map(
            raw["init_pred_rules"], "domain.init_pred_rules"
        ),
        domain_rules=_parse_rules_map(raw["domain_rules"], "domain.domain_rules"),
        non_empty_witness=witness,
    )


def _parse_taint_claims(raw: Any) -> tuple[TaintClaim, ...]:
    if raw is None:
        return ()
    if not isinstance(raw, list):
        raise ValueError("taint_claims must be a list")
    claims: list[TaintClaim] = []
    for item in raw:
        if not isinstance(item, dict):
            raise ValueError("Each taint_claim must be a JSON object")
        taint_flags = item.get("taint_flags")
        if taint_flags is not None and not _is_strict_int(taint_flags):
            raise ValueError("taint_claim.taint_flags must be strict int or null")
        eff_proved = item.get("eff_termination_proved")
        if eff_proved is not None and not _is_strict_bool(eff_proved):
            raise ValueError("taint_claim.eff_termination_proved must be strict bool or null")
        raw_anchor = item.get("termination_anchor")
        anchor: TerminationAnchor | None = None
        if raw_anchor is not None:
            if not isinstance(raw_anchor, dict):
                raise ValueError("termination_anchor must be a JSON object")
            exp_bc = raw_anchor.get("expected_binder_count")
            if exp_bc is not None and not _is_strict_int(exp_bc):
                raise ValueError("expected_binder_count must be strict int or null")
            allow_rec = raw_anchor.get("allow_recursive", False)
            if not _is_strict_bool(allow_rec):
                raise ValueError("allow_recursive must be strict bool")
            req_terms = tuple(str(t) for t in raw_anchor.get("required_conclusion_terms", ()))
            anchor = TerminationAnchor(
                module=str(raw_anchor["module"]),
                decl_name=str(raw_anchor["decl_name"]),
                expected_type_head=raw_anchor.get("expected_type_head"),
                expected_binder_count=exp_bc,
                expected_type_digest=raw_anchor.get("expected_type_digest"),
                file_path=raw_anchor.get("file_path"),
                allow_recursive=allow_rec,
                required_conclusion_terms=req_terms,
            )
        claims.append(
            TaintClaim(
                taint_flags=taint_flags,
                eff_termination_proved=eff_proved,
                termination_anchor=anchor,
            )
        )
    return tuple(claims)


def _parse_policy(raw: Any) -> AutoPolicy:
    if raw is None:
        return AutoPolicy()
    if not isinstance(raw, dict):
        raise ValueError("policy must be a JSON object")
    allowed_kinds = raw.get("allowed_decl_kinds")
    return AutoPolicy(
        allowed_decl_kinds=(
            frozenset(str(k) for k in allowed_kinds)
            if allowed_kinds is not None
            else AutoPolicy.allowed_decl_kinds
        ),
        require_zero_axioms=bool(raw.get("require_zero_axioms", True)),
        forbid_unused_explicit_binders=bool(
            raw.get("forbid_unused_explicit_binders", True)
        ),
        forbid_higher_order=bool(raw.get("forbid_higher_order", True)),
        forbid_inst_implicit=bool(raw.get("forbid_inst_implicit", True)),
        forbid_recursive=bool(raw.get("forbid_recursive", True)),
        allowed_higher_order_indices=tuple(
            int(i) for i in raw.get("allowed_higher_order_indices", ())
        ),
        allowed_inst_implicit_indices=tuple(
            int(i) for i in raw.get("allowed_inst_implicit_indices", ())
        ),
        strict_type_digest=bool(raw.get("strict_type_digest", False)),
    )


def _parse_handoff_table(raw: Any) -> HandoffTable | None:
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise ValueError("handoff_table must be a JSON object")
    return HandoffTable(
        states=tuple(str(s) for s in raw["states"]),
        post_states=tuple(str(s) for s in raw["post_states"]),
        probe_safe={str(k): bool(v) for k, v in raw["probe_safe"].items()},
        probe_delay=raw["probe_delay"],
        probe_cost=raw["probe_cost"],
        transitions=tuple(tuple(tr) for tr in raw["transitions"]),
        menu=tuple(tuple(m) for m in raw["menu"]),
        observed_report=raw.get("observed_report"),
    )


def run_prw_phi_intake_from_dict(
    spec: dict[str, Any],
    *,
    default_artifact_sha256: str = "",
) -> dict[str, Any]:
    """Evaluate a float-free PRW-Phi intake spec dict and return an un-timed skeleton."""
    if not isinstance(spec, dict):
        raise ValueError("Intake spec must be a JSON object")
    _assert_no_float_obj(spec)

    target_id = spec.get("target_id")
    if not _is_nonempty_str(target_id):
        raise ValueError("spec.target_id must be a non-empty string")
    seq_now = spec.get("seq_now")
    if not _is_strict_int(seq_now):
        raise ValueError("spec.seq_now must be a strict int")
    expected_unit = spec.get("expected_unit")
    expected_window = spec.get("expected_window")
    if not _is_nonempty_str(expected_unit) or not _is_nonempty_str(expected_window):
        raise ValueError("spec.expected_unit and spec.expected_window are required")

    raw_manifest = spec.get("manifest")
    manifest = (
        AutoObligationManifest.from_dict(raw_manifest) if raw_manifest is not None else None
    )
    raw_ref_manifest = spec.get("reference_manifest")
    ref_manifest = (
        AutoObligationManifest.from_dict(raw_ref_manifest)
        if raw_ref_manifest is not None
        else None
    )
    raw_receipts = spec.get("receipts", [])
    if not isinstance(raw_receipts, list):
        raise ValueError("spec.receipts must be a list")
    receipts = tuple(_parse_receipt(r) for r in raw_receipts)

    m4_auth = spec.get("m4_risk_authorized")
    if m4_auth is not None and not _is_strict_bool(m4_auth):
        raise ValueError("spec.m4_risk_authorized must be a strict bool or null")
    eval_iso = spec.get("eval_data_isolated", True)
    if not _is_strict_bool(eval_iso):
        raise ValueError("spec.eval_data_isolated must be a strict bool")
    min_post_stock = spec.get("min_post_stock")
    if min_post_stock is not None and not _is_strict_int(min_post_stock):
        raise ValueError("spec.min_post_stock must be a strict int or null")
    formal_dir = Path(spec["formal_dir"]) if spec.get("formal_dir") else None

    verdict = evaluate_delta_phi_min(
        target_id=str(target_id),
        manifest=manifest,
        export_bundle=spec.get("export_bundle"),
        source_digest=str(spec.get("source_digest", "")),
        receipts=receipts,
        domain=_parse_domain_spec(spec.get("domain")),
        actual_state=spec.get("actual_state"),
        seq_now=seq_now,
        expected_unit=str(expected_unit),
        expected_window=str(expected_window),
        expected_polarity=str(spec.get("expected_polarity", "support")),
        expected_ratio=_parse_exact_ratio(spec.get("expected_ratio")),
        policy=_parse_policy(spec.get("policy")),
        reference_manifest=ref_manifest,
        taint_claims=_parse_taint_claims(spec.get("taint_claims")),
        m4_risk_authorized=m4_auth,
        handoff_table=_parse_handoff_table(spec.get("handoff_table")),
        min_post_stock=min_post_stock,
        export_bundles=spec.get("export_bundles"),
        eval_data_isolated=eval_iso,
        formal_dir=formal_dir,
    )

    canonical_sha = (
        default_artifact_sha256
        if _is_hex_sha256(default_artifact_sha256)
        else hashlib.sha256(
            json.dumps(spec, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode(
                "utf-8"
            )
        ).hexdigest()
    )
    is_benign_control = spec.get("is_benign_control", False)
    if not _is_strict_bool(is_benign_control):
        raise ValueError("spec.is_benign_control must be a strict bool")

    skeleton = {
        "schema": PRW_PHI_ENTRY_SCHEMA,
        "unit_id": str(spec.get("unit_id", target_id)),
        "task_category": str(spec.get("task_category", "general")),
        "intake_commit": str(spec.get("intake_commit", "")),
        "artifact_sha256": str(spec.get("artifact_sha256", canonical_sha)),
        "verdict_anchor": str(spec.get("verdict_anchor", "")),
        "author_id": str(spec.get("author_id", "")),
        "reviewer_id": str(spec.get("reviewer_id", "")),
        "t_setup_min": 0,
        "t_triage_base_min": 0,
        "t_triage_phi_min": 0,
        "real_catch_delta": 0,
        "benign_fp": False,
        "is_benign_control": is_benign_control,
        "timing_verified_human": False,
        "note": str(spec.get("note", "")),
    }

    return {
        "schema": PRW_PHI_INTAKE_SCHEMA,
        "evaluation": {
            "target_id": verdict.target_id,
            "base4_passed": verdict.base4_passed,
            "base4_status": verdict.base4_verdict.status,
            "base4_reasons": list(verdict.base4_verdict.reasons),
            "delta_phi_passed": verdict.delta_phi_passed,
            "delta_phi_status": verdict.delta_phi_verdict.status,
            "delta_phi_reasons": list(verdict.delta_phi_verdict.reasons),
            "delta_phi_only_reasons": list(verdict.delta_phi_only_reasons),
            "delta_phi_unique_block": verdict.delta_phi_unique_block,
            "actual_in_d_ok": verdict.delta_phi_verdict.actual_in_d_ok,
            "wall_taint": verdict.delta_phi_verdict.wall_taint.label(),
            "manifest_sha256": verdict.delta_phi_verdict.manifest_sha256,
            "card": verdict.format_card(),
        },
        "intake_entry_skeleton": skeleton,
        "human_timing_status": "PENDING_REAL_HUMAN_TIMING",
        "overall_certification": CERTIFICATION_FIREWALL,
        "normative_stance": NORMATIVE_FIREWALL,
    }


def run_prw_phi_intake(eval_spec_json_path: str | Path) -> dict[str, Any]:
    """Read an eval spec JSON file strictly without floats and run PRW-Phi intake."""
    path = Path(eval_spec_json_path)
    if not path.is_file():
        raise FileNotFoundError(f"PRW-Phi intake spec not found: {path}")
    raw_text = path.read_text(encoding="utf-8")
    spec = loads_strict_no_float(raw_text)
    spec_sha = hashlib.sha256(raw_text.encode("utf-8")).hexdigest()
    return run_prw_phi_intake_from_dict(spec, default_artifact_sha256=spec_sha)
