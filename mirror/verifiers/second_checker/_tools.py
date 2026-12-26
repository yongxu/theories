"""Independent second-kernel Lean 4 checker runner & receipt verifier for Open Mirror.

Runs and verifies genuinely independent external Lean 4 proof checkers (such as
`nanoda_bin` consuming `lean4export` NDJSON v3.1.0 proof-term exports) with strict
target, source SHA-256, export SHA-256, axiom-contract, and canonical receipt-digest
binding.

Honest trust classification:
- `leanchecker` / `lean4checker` / `lean` / `lake` / `self` are Lean's own C++ kernel
  family and MUST NEVER qualify as `INDEPENDENT_DUAL_KERNEL` (`SINGLE_KERNEL_CHECKED` only).
- `nanoda_bin` / `nanoda` / `comparator` are independent external implementations and
  qualify ONLY when backed by a verified, untampered, fresh receipt with zero `sorryAx`
  and only explicitly permitted standard axioms.

Pure Python 3 standard library only. Zero bare `assert` statements; zero float literals.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, replace
from datetime import datetime, timezone
from enum import Enum
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any, Sequence

from mirror.cards import (
    CERTIFICATION_FIREWALL,
    NORMATIVE_FIREWALL,
    SURFACE_INNER_SPLIT,
    ClaimAuditResult,
    ClaimClassification,
    OmissionItem,
    WenMirrorFrame,
    _short_phrase,
)

SECOND_CHECKER_RECEIPT_SCHEMA = "open-mirror-second-checker-receipt/v1"
STATEMENT_REVIEW_RECEIPT_SCHEMA = "open-mirror-statement-review-receipt/v1"
EXPECTED_EXPORT_FORMAT_MAJOR_MINOR = "3.1."

# 4-state verdict axis (bijective to daoli_wen_dong::Verdict: 定/缺/悖/未)
VERDICT_STATES: tuple[str, ...] = ("DING", "QUE", "BEI", "WEI")
OVERALL_STATUS_TO_VERDICT: dict[str, str] = {
    "GROUNDED": "DING",
    "OBSTRUCTED": "BEI",
    "OPEN_LOCUS": "WEI",
}

# 4-bit orthogonal wall lattice (bit-identical to daoli_wen_ti::Wall & Lean WallTaint):
# 0=理 (pure formal), 1<<0=验 (S2 empirical), 1<<1=愿 (S3 normative),
# 1<<2=闻 (U hearsay/unverified prose), 1<<3=运 (Eff runtime execution)
WALL_BIT_LI: int = 0x00
WALL_BIT_YAN: int = 0x01
WALL_BIT_YUAN: int = 0x02
WALL_BIT_WEN: int = 0x04
WALL_BIT_YUN: int = 0x08
WALL_MASK: int = 0x0F
WALL_LABELS_ZH: dict[int, str] = {
    WALL_BIT_LI: "理",
    WALL_BIT_YAN: "验",
    WALL_BIT_YUAN: "愿",
    WALL_BIT_WEN: "闻",
    WALL_BIT_YUN: "运",
}
_WALL_BIT_NAMES: tuple[tuple[int, str], ...] = (
    (WALL_BIT_YAN, "YAN"),
    (WALL_BIT_YUAN, "YUAN"),
    (WALL_BIT_WEN, "WEN"),
    (WALL_BIT_YUN, "YUN"),
)


class ReceiptKind(str, Enum):
    """Typed receipt categories separating formal dual-kernel proof from non-theorem replay."""

    LEAN_DUAL_KERNEL_RECEIPT = "LEAN_DUAL_KERNEL_RECEIPT"
    LEAN_SINGLE_KERNEL_BUILD = "LEAN_SINGLE_KERNEL_BUILD"
    NON_THEOREM_DETERMINISTIC_REPLAY = "NON_THEOREM_DETERMINISTIC_REPLAY"
    UNVERIFIED_OR_SELF_REPORT = "UNVERIFIED_OR_SELF_REPORT"


PROOF_OBJECT_DUAL_KERNEL_VERIFIED = "DUAL_KERNEL_VERIFIED"
PROOF_OBJECT_SINGLE_KERNEL_ONLY = "SINGLE_KERNEL_ONLY"
PROOF_OBJECT_NON_THEOREM_REPLAY_OK = "NON_THEOREM_REPLAY_OK"
PROOF_OBJECT_TAMPERED_OR_REFUTED = "TAMPERED_OR_REFUTED"
PROOF_OBJECT_UNVERIFIED = "UNVERIFIED"

STATEMENT_FIDELITY_UNREVIEWED = "UNREVIEWED_PROSE_VS_STATEMENT"
STATEMENT_FIDELITY_REVIEWED_MATCH = "REVIEWED_PROSE_MATCH"
STATEMENT_FIDELITY_REVIEWED_OVERCLAIM = "REVIEWED_OVERCLAIM_OBSTRUCTED"
STATEMENT_FIDELITY_NOT_APPLICABLE = "NOT_APPLICABLE_NON_THEOREM"

ALLOWED_STATEMENT_REVIEW_VERDICTS: frozenset[str] = frozenset({"MATCH", "OVERCLAIM", "AMBIGUOUS"})
_PLACEHOLDER_REVIEW_MEDIUMS: frozenset[str] = frozenset(
    {"", "none", "null", "nil", "n/a", "na", "unknown", "unspecified", "false", "0"}
)
_PLACEHOLDER_REVIEWERS: frozenset[str] = frozenset(
    {
        "",
        "none",
        "null",
        "nil",
        "n/a",
        "na",
        "unknown",
        "unspecified",
        "self",
        "self_report",
        "self-report",
        "author",
        "false",
        "0",
    }
)
_DUAL_KERNEL_HINT_KINDS: frozenset[str] = frozenset(
    {
        "lean_dual_kernel",
        "lean_dual_kernel_receipt",
        "second_checker",
        "second_checker_receipt",
        "dual_kernel",
        "nanoda",
        "nanoda_bin",
        "comparator",
    }
)
_SINGLE_KERNEL_HINT_KINDS: frozenset[str] = frozenset(
    {
        "lean_build",
        "lean_single_kernel",
        "lean_single_kernel_build",
        "lake_build",
        "leanchecker",
        "lean4checker",
    }
)
_NON_THEOREM_REPLAY_HINT_KINDS: frozenset[str] = frozenset(
    {
        "offline_replay",
        "ledger_audit",
        "deterministic_replay",
        "non_theorem_deterministic_replay",
        "wasm_replay",
        "doc_audit",
    }
)
_HARD_TAMPER_OR_REFUTE_CODES: frozenset[str] = frozenset(
    {
        "RECEIPT_DIGEST_TAMPERED",
        "INVALID_DIGEST_FORMAT",
        "STDOUT_COUNT_MISMATCH",
        "EXPORT_SHA_MISMATCH_ON_DISK",
        "FORBIDDEN_SORRY_AXIOM",
        "SORRY_AXIOM_PRESENT",
        "UNPERMITTED_OBSERVED_AXIOM",
        "NON_STANDARD_PERMITTED_AXIOM",
        "UNPERMITTED_AXIOMS_SKIPPED",
        "AXIOMS_NOT_EMPTY",
        "TARGET_MISMATCH",
        "EXPECTED_SOURCE_SHA_MISMATCH",
        "EXPECTED_EXPORT_SHA_MISMATCH",
    }
)

INDEPENDENT_LEAN_CHECKERS: frozenset[str] = frozenset({"nanoda_bin", "nanoda", "comparator"})
INDEPENDENT_NON_LEAN_CHECKERS: frozenset[str] = frozenset(
    {"dual_wasm", "daoli-wen-kernel-b", "wen_witness_replay.py"}
)
INDEPENDENT_CHECKER_ALLOWLIST: frozenset[str] = INDEPENDENT_LEAN_CHECKERS | INDEPENDENT_NON_LEAN_CHECKERS

NON_INDEPENDENT_CHECKERS: frozenset[str] = frozenset(
    {
        "",
        "none",
        "null",
        "nil",
        "false",
        "0",
        "no",
        "n/a",
        "na",
        "absent",
        "not_installed",
        "not installed",
        "missing",
        "unavailable",
        "self",
        "self_report",
        "self_report_only",
        "single_kernel",
        "single-kernel",
        "same_kernel",
        "lean",
        "lean4",
        "lean_only",
        "lean-only",
        "leanchecker",
        "lean4checker",
        "lake",
        "lake_build",
        "lake build",
    }
)

STANDARD_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Classical.choice", "Quot.sound"})
FORBIDDEN_AXIOMS: frozenset[str] = frozenset({"sorryAx"})

_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")
_MODULE_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$")
_NANODA_SUCCESS_RE = re.compile(r"Checked\s+(\d+)\s+declarations\s+with\s+no\s+errors\b")
_NANODA_SKIPPED_RE = re.compile(r"skipping exported but unpermitted axioms", re.IGNORECASE)
_NON_THEOREM_LEAN_REF_RE = re.compile(
    r"(?<![a-z0-9])lean(?=(?:[ \t_-]+(?:declaration[ \t_-]+)?)?"
    r"(?:anchors?|links?|refs?|references?|citations?|cross-references?)\b)",
    re.IGNORECASE,
)
_NON_THEOREM_WASM_REF_RE = re.compile(r"wasm", re.IGNORECASE)
_FORMAL_LEAN_THEOREM_CLAIM_RE = re.compile(
    r"(?<![a-z0-9])(?:"
    r"theorems?|lemmas?|proves?|proved|typechecks?|type-checks?|typechecked|"
    r"zero[- ]sorry|0[- ]sorry|zero[- ]axioms?|0[- ]axioms?|sorry[- ]free|axiom[- ]free|"
    r"lean\s*4|lean4|lean\s+(?:modules?|builds?|proofs?|theorems?|lemmas?|files?|formalizations?)|"
    r"\.lean(?![a-z0-9_])|formal\s+proofs?|formalizes?|formally\s+proves?|formally\s+verified|"
    r"dao\.[a-z][a-z0-9_.]*|dual[-_]wasm"
    r")(?![a-z0-9])|定理|引理|形式化证明|零公理|无\s*sorry",
    re.IGNORECASE,
)
_LEAN_BUILD_EVIDENCE_RE = re.compile(
    r"(?<![a-z0-9])(?:"
    r"lean\s*4\s+(?:local\s+)?builds?|lean4\s+(?:local\s+)?builds?|lake\s+(?:env\s+)?(?:build|lean|leanchecker)|"
    r"leanchecker|lean4checker|\.olean|0[- ]sorry|0[- ]axioms?|mathlib\s+axioms?|"
    r"sorry_count|lean_check"
    r")(?![a-z0-9])",
    re.IGNORECASE,
)
_DETERMINISTIC_REPLAY_EVIDENCE_RE = re.compile(
    r"(?<![a-z0-9])(?:"
    r"sha-?256|checksum|replay\s+passed|audit\s+passed|verification\s+script(?:\s+passed)?|"
    r"deterministic|exit\s+0|returncode\s*=?\s*0|golden\s+vector|recomputed|frozen|freeze"
    r")(?![a-z0-9])",
    re.IGNORECASE,
)
_LEAN_NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
_LEAN_MASK_TOKEN_RE = re.compile(
    r'/-|--[^\n]*|@\[|\[|\]|'                  # comments and attribute brackets
    r"""(?<![\w'])'(?:[^\\'\n]|\\.)'|"""        # character literal, not a name suffix
    r'r(?P<hashes>#+)".*?"(?P=hashes)|'         # raw string
    r'"(?:[^"\\]|\\.)*"|"',                     # string or unmatched opening quote
    re.DOTALL,
)
_LEAN_BLOCK_TOKEN_RE = re.compile(r"/-|-/")
_LEAN_SCOPE_RE = re.compile(
    r"(?:(?:public|noncomputable|meta)\s+)*(namespace|section|mutual|end)(?:\s+(.+))?"
)
_DECL_HEADER_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|partial|unsafe|public|nonrec|local|scoped|meta)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|inductive|class(?:\s+inductive)?|instance)\s+"
    rf"({_LEAN_NAME})"
    r"(?=\.\{|\s|[:({\[⦃]|$)"
)
_LEAN_HEADER_TOKEN_RE = re.compile(
    r":=|(?<!\S)where(?=\s*$)|[()[\]{}⦃⦄]|"
    r"(?<![\w'.!?])(?P<binding>letI?|haveI?|let_(?:fun|λ|tmp|delayed))(?![\w'!?])"
)


@dataclass(frozen=True)
class SecondCheckerTools:
    """Resolved external second-checker binaries and formal workspace."""

    nanoda_bin: Path | None
    lean4export_bin: Path | None
    lake_bin: Path | None
    formal_dir: Path | None
    available: bool
    reason: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "nanoda_bin": str(self.nanoda_bin) if self.nanoda_bin is not None else None,
            "lean4export_bin": str(self.lean4export_bin) if self.lean4export_bin is not None else None,
            "lake_bin": str(self.lake_bin) if self.lake_bin is not None else None,
            "formal_dir": str(self.formal_dir) if self.formal_dir is not None else None,
            "available": self.available,
            "reason": self.reason,
        }


@dataclass(frozen=True)
class SecondCheckerVerification:
    """Structured result of verifying a second-checker receipt."""

    valid: bool
    tampered: bool
    stale: bool
    mismatched: bool
    independent: bool
    checker: str
    checker_version: str
    target: str
    source_path: str
    source_sha256: str
    export_sha256: str
    receipt_digest_sha256: str
    declarations: tuple[str, ...]
    checked_declarations_count: int
    axioms_observed: tuple[str, ...]
    permitted_axioms: tuple[str, ...]
    sorry_count: int
    error_code: str
    note: str

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data["declarations"] = list(self.declarations)
        data["axioms_observed"] = list(self.axioms_observed)
        data["permitted_axioms"] = list(self.permitted_axioms)
        return data


def _is_strict_int(val: Any) -> bool:
    return isinstance(val, int) and not isinstance(val, bool)


def _is_sha256_hex(val: Any) -> bool:
    return isinstance(val, str) and bool(_SHA256_HEX_RE.fullmatch(val))


def validate_wall_bits(wall_bits: int) -> int:
    """Validate 4-bit wall mask (0x00..0x0F) strictly fail-closed."""
    if not _is_strict_int(wall_bits) or wall_bits < 0 or wall_bits > WALL_MASK:
        raise ValueError(
            f"wall_bits must be an int in 0x00..0x{WALL_MASK:02X}, got {wall_bits!r}"
        )
    return wall_bits


def wall_names_from_bits(wall_bits: int) -> list[str]:
    """Return ordered wall names (`['LI']` when 0, else active bits among YAN/YUAN/WEN/YUN)."""
    bits = validate_wall_bits(wall_bits)
    if bits == WALL_BIT_LI:
        return ["LI"]
    return [name for bit, name in _WALL_BIT_NAMES if bits & bit]


def sha256_file(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest of a file in fixed chunks."""
    digest = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            digest.update(chunk)
    return digest.hexdigest()


def is_non_independent_checker(name: str | None) -> bool:
    """Return True for absent, failing, or single-kernel checkers (`leanchecker`, `lean`, `self`)."""
    if name is None:
        return True
    cleaned = str(name).strip().lower()
    if cleaned in NON_INDEPENDENT_CHECKERS:
        return True
    # Any bare reference to leanchecker / lean4checker / single-kernel without an allowlisted external kernel
    if "leanchecker" in cleaned or "lean4checker" in cleaned:
        return True
    return False


def is_independent_lean_checker(name: str | None) -> bool:
    """Return True iff `name` identifies a genuinely independent external Lean proof checker."""
    if name is None:
        return False
    cleaned = str(name).strip().lower()
    return cleaned in INDEPENDENT_LEAN_CHECKERS


def _canonical_receipt_payload(receipt: dict[str, Any]) -> dict[str, Any]:
    payload = {
        "schema": receipt.get("schema"),
        "checker": receipt.get("checker"),
        "checker_version": receipt.get("checker_version"),
        "exporter": receipt.get("exporter"),
        "exporter_version": receipt.get("exporter_version"),
        "format_version": receipt.get("format_version"),
        "lean_version": receipt.get("lean_version"),
        "target": receipt.get("target"),
        "source_path": receipt.get("source_path"),
        "source_sha256": receipt.get("source_sha256"),
        "export_sha256": receipt.get("export_sha256"),
        "declarations": list(receipt.get("declarations") or []),
        "checked_declarations_count": receipt.get("checked_declarations_count"),
        "permitted_axioms": list(receipt.get("permitted_axioms") or []),
        "axioms_observed": list(receipt.get("axioms_observed") or []),
        "sorry_count": receipt.get("sorry_count"),
        "returncode": receipt.get("returncode"),
        "stdout_summary": receipt.get("stdout_summary"),
    }
    # Old v1 receipts bind the target file alone. Never infer a closure for them.
    if "current_tree_inputs" in receipt:
        payload["current_tree_inputs"] = receipt["current_tree_inputs"]
    return payload


def compute_receipt_digest(receipt: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest binding target, digests, axioms, and checker output."""
    payload = _canonical_receipt_payload(receipt)
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _resolve_repo_root(repo_root: Path | None) -> Path:
    if repo_root is not None:
        return Path(repo_root).resolve()
    from mirror._shared import REPO_ROOT
    return REPO_ROOT


def _resolve_formal_dir(repo_root: Path, formal_dir: str | Path | None = None) -> Path | None:
    if formal_dir is not None:
        cand = Path(formal_dir).resolve()
        return cand if (cand / ".lake" / "build" / "lib" / "lean" / "Dao").is_dir() else None
    local_formal = repo_root / "formal"
    if (local_formal / ".lake" / "build" / "lib" / "lean" / "Dao").is_dir():
        return local_formal
    try:
        proc = subprocess.run(
            ["git", "-c", "core.fsmonitor=false", "rev-parse", "--path-format=absolute", "--git-common-dir"],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0 and proc.stdout.strip():
            common_formal = Path(proc.stdout.strip()).parent / "formal"
            if (common_formal / ".lake" / "build" / "lib" / "lean" / "Dao").is_dir():
                return common_formal
    except OSError:
        pass
    return None


def _is_executable_file(path: Path) -> bool:
    return path.is_file() and os.access(path, os.X_OK)


def find_second_checker_tools(
    repo_root: Path | None = None,
    *,
    nanoda_bin: str | Path | None = None,
    lean4export_bin: str | Path | None = None,
    formal_dir: str | Path | None = None,
) -> SecondCheckerTools:
    """Locate `nanoda_bin`, `lean4export`, `lake`, and a built `formal/` directory without mutating repo."""
    root = _resolve_repo_root(repo_root)

    def _pick_bin(explicit: str | Path | None, env_key: str, cmd_name: str, fallbacks: tuple[Path, ...]) -> Path | None:
        if explicit is not None:
            p = Path(explicit).expanduser().resolve()
            return p if _is_executable_file(p) else None
        env_val = os.environ.get(env_key, "").strip()
        if env_val:
            p = Path(env_val).expanduser().resolve()
            return p if _is_executable_file(p) else None
        which_val = shutil.which(cmd_name)
        if which_val:
            p = Path(which_val).resolve()
            if _is_executable_file(p):
                return p
        for cand in fallbacks:
            if _is_executable_file(cand):
                return cand
        return None

    nanoda_path = _pick_bin(
        nanoda_bin,
        "OPEN_MIRROR_NANODA_BIN",
        "nanoda_bin",
        (Path("/tmp/l10-checker-probe/nanoda_lib/target/release/nanoda_bin"),),
    )
    export_path = _pick_bin(
        lean4export_bin,
        "OPEN_MIRROR_LEAN4EXPORT_BIN",
        "lean4export",
        (Path("/tmp/l10-checker-probe/lean4export-v430/.lake/build/bin/lean4export"),),
    )
    lake_path = _pick_bin(
        None,
        "OPEN_MIRROR_LAKE_BIN",
        "lake",
        (Path.home() / ".elan" / "bin" / "lake",),
    )
    resolved_formal = _resolve_formal_dir(root, formal_dir)

    missing: list[str] = []
    if nanoda_path is None:
        missing.append("nanoda_bin")
    if export_path is None:
        missing.append("lean4export")
    if lake_path is None:
        missing.append("lake")
    if resolved_formal is None:
        missing.append("built formal/.lake/build/lib/lean/Dao")

    available = not missing
    reason = "ok" if available else ("missing: " + ", ".join(missing))
    return SecondCheckerTools(
        nanoda_bin=nanoda_path,
        lean4export_bin=export_path,
        lake_bin=lake_path,
        formal_dir=resolved_formal,
        available=available,
        reason=reason,
    )


def inspect_ndjson_export(
    ndjson_path: Path, *, required_declarations: Sequence[str] = (),
) -> dict[str, Any]:
    """Require actual theorem/definition records for any requested ordinary Lean names."""
    names: dict[int, str] = {0: ""}
    missing = set(required_declarations)
    meta: dict[str, Any] = {}
    axioms_observed: set[str] = set()
    sorry_in_names = False
    decl_count = 0
    line_count = 0

    with ndjson_path.open("r", encoding="utf-8") as fh:
        for raw_line in fh:
            line = raw_line.strip()
            if not line:
                continue
            line_count += 1
            obj = json.loads(line)
            if not isinstance(obj, dict):
                raise ValueError(f"NDJSON line {line_count} is not a JSON object")
            if "meta" in obj and isinstance(obj["meta"], dict):
                meta = obj["meta"]
                continue
            if "in" in obj and isinstance(obj["in"], int):
                idx = obj["in"]
                if required_declarations:
                    part = obj.get("str", obj.get("num"))
                    pre = part.get("pre") if isinstance(part, dict) else None
                    if (len(obj) != 2 or not _is_strict_int(idx) or idx <= 0 or idx in names
                            or not _is_strict_int(pre) or pre not in names
                            or ("str" in obj and not isinstance(part.get("str"), str))
                            or ("num" in obj and not _is_strict_int(part.get("i")))):
                        raise ValueError(f"Invalid export name index on line {line_count}")
                if "str" in obj and isinstance(obj["str"], dict):
                    pre_idx = obj["str"].get("pre", 0)
                    seg = str(obj["str"].get("str", ""))
                    # A single quoted component «A.b» is distinct from A.b.
                    if required_declarations and ("." in seg or not seg):
                        seg = f"«{seg}»"
                    prefix = names.get(pre_idx, "")
                    full_name = f"{prefix}.{seg}" if prefix else seg
                    names[idx] = full_name
                    if full_name == "sorryAx" or seg == "sorryAx":
                        sorry_in_names = True
                elif "num" in obj and isinstance(obj["num"], dict):
                    pre_idx = obj["num"].get("pre", 0)
                    num_val = obj["num"].get("i", 0)
                    prefix = names.get(pre_idx, "")
                    names[idx] = f"{prefix}.{num_val}" if prefix else str(num_val)
                continue
            if "axiom" in obj and isinstance(obj["axiom"], dict):
                decl_count += 1
                ax_name_idx = obj["axiom"].get("name")
                ax_name = names.get(ax_name_idx, f"<unknown_name:{ax_name_idx}>")
                axioms_observed.add(ax_name)
            elif any(k in obj for k in ("def", "thm", "opaque", "quot")):
                decl_count += 1
                decl = obj.get("thm", obj.get("def"))
                if len(obj) == 1 and isinstance(decl, dict) and _is_strict_int(decl.get("name")):
                    missing.discard(names.get(decl["name"], ""))
            elif "inductive" in obj and isinstance(obj["inductive"], dict):
                ind = obj["inductive"]
                decl_count += len(ind.get("types") or [])
                decl_count += len(ind.get("ctors") or [])
                decl_count += len(ind.get("recs") or [])

    if missing:
        raise ValueError(f"Missing theorem/definition in export: {sorted(missing)}")
    return {
        "meta": meta,
        "line_count": line_count,
        "declaration_blocks": decl_count,
        "axioms_observed": sorted(axioms_observed),
        "sorry_in_names": sorry_in_names,
    }


def _module_source_rel(module_name: str) -> str:
    return "formal/" + "/".join(module_name.split(".")) + ".lean"


def _current_tree_inputs(root: Path, module: str, declarations: Sequence[str]) -> dict[str, str]:
    """Portable SHA-256 map for ordinary Dao imports, checked against Lake at export time."""
    # The optional live check uses the same static reader as the architecture check.
    # A receipt from another checkout never determines which Python code to load.
    from formal.scripts.lean_source import dao_imports

    if not declarations or not module.startswith("Dao.") or not _MODULE_NAME_RE.fullmatch(module):
        raise ValueError("Current-tree checks require a Dao module and explicit declarations")
    files = {
        f"formal/{name}": sha256_file(root / "formal" / name)
        for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
    }
    todo = [module]
    while todo:
        name = todo.pop()
        rel = _module_source_rel(name)
        if rel in files:
            continue
        src = root / rel
        if src.resolve() != src:
            raise ValueError(f"Expected a local source: {rel}")
        data = src.read_bytes()
        files[rel] = hashlib.sha256(data).hexdigest()
        source = data.decode("utf-8")
        if name == module:
            lines = _lean_code_lines(source)
            for decl in declarations:
                if "." not in decl or not re.fullmatch(_LEAN_NAME, decl):
                    raise ValueError(f"Expected a qualified declaration name: {decl!r}")
                _lean_declaration_start(lines, decl, src)
        for dependency in dao_imports(source):
            if not _MODULE_NAME_RE.fullmatch(dependency):
                raise ValueError(f"Unsupported Dao module: {dependency}")
            todo.append(dependency)
    return files


def _check_current_build(
    formal: Path, module: str, inputs: dict[str, str], lake: Path, timeout_s: int,
) -> dict[str, str]:
    from formal.scripts.lean_build import checked_dao_env

    closure = (".".join(Path(rel).relative_to("formal").with_suffix("").parts)
               for rel in inputs if rel.endswith(".lean"))
    return checked_dao_env(
        formal, module, closure, lake=lake, timeout_s=timeout_s,
        toolchain=(formal / "lean-toolchain").read_text(encoding="utf-8").strip(),
    )


def _validate_permitted_axioms(permitted_axioms: Sequence[str]) -> tuple[str, ...]:
    out: list[str] = []
    for raw in permitted_axioms:
        ax = str(raw).strip()
        if not ax:
            continue
        if ax in FORBIDDEN_AXIOMS:
            raise ValueError(f"Forbidden axiom {ax!r} cannot be placed in permitted_axioms")
        if ax not in STANDARD_LEAN_AXIOMS:
            raise ValueError(f"Non-standard axiom {ax!r} is not permitted by second_checker policy")
        if ax not in out:
            out.append(ax)
    return tuple(out)


def _list_module_declarations(
    lake_bin: Path,
    formal_dir: Path,
    module_name: str,
    *,
    timeout_s: int = 120,
    export_env: dict[str, str] | None = None,
) -> list[str]:
    """List names owned by the module, including when a namespace spans files."""
    lean_src = (
        "import Lean\n"
        "open Lean\n"
        "def main (args : List String) : IO Unit := do\n"
        "  initSearchPath (← findSysroot)\n"
        "  let modName := Syntax.decodeNameLit (\"`\" ++ args[0]!) |>.get!\n"
        "  let env ← importModules #[{ module := modName }] {}\n"
        "  let modIdx := env.getModuleIdx? modName |>.get!\n"
        "  let mut names : Array Name := #[]\n"
        "  for (n, _) in env.constants do\n"
        "    if env.getModuleIdxFor? n == some modIdx then\n"
        "      if !n.isInternal && !n.toString.endsWith \"._unsafe_rec\" then\n"
        "        names := names.push n\n"
        "  for n in names.qsort (·.toString < ·.toString) do\n"
        "    IO.println n\n"
    )
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(lean_src)
        script_path = Path(tf.name)
    try:
        # Current-tree exports run with only the verified local library on LEAN_PATH.
        # Lake's default environment can add other libraries ahead of that path.
        lean = ([str(lake_bin.with_name("lean"))] if export_env is not None
                else [str(lake_bin), "env", "lean"])
        proc = subprocess.run(
            [*lean, "--run", str(script_path), module_name],
            cwd=str(formal_dir),
            env=export_env,
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Failed to list declarations for {module_name}: rc={proc.returncode} stderr={proc.stderr.strip()}"
            )
        return [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    finally:
        try:
            script_path.unlink()
        except OSError:
            pass


def _probe_nanoda_version(nanoda_bin: Path) -> str:
    try:
        proc = subprocess.run(
            [str(nanoda_bin), "--help"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
        first = (proc.stdout or proc.stderr or "").splitlines()
        if first:
            return first[0].strip()
    except (OSError, subprocess.SubprocessError):
        pass
    return "nanoda_bin"


def _lean_code_lines(source: str) -> list[str]:
    """Mask comments, strings and attributes, retaining source coordinates for slicing."""
    chars = list(source)
    pos = block = attribute = 0
    while pos < len(source):
        # Only nested block delimiters matter inside a comment, even after '--' or '"'.
        pattern = _LEAN_BLOCK_TOKEN_RE if block else _LEAN_MASK_TOKEN_RE
        match = pattern.search(source, pos)
        if match is None:
            break
        start = pos if block or attribute else match.start()
        pos = match.end()
        token = match.group()
        if token == "/-":
            block += 1
        elif token == "-/":
            block -= 1
        elif token == "@[":
            attribute += 1
        elif token in ("[", "]"):
            if not attribute:
                continue
            attribute += 1 if token == "[" else -1
        elif token == '"':
            raise ValueError("Unterminated Lean string")
        chars[start:pos] = re.sub(r"[^\n]", " ", source[start:pos])
    if block or attribute:
        raise ValueError("Unterminated Lean comment or attribute")
    return "".join(chars).split("\n")


def _lean_declaration_start(code: list[str], name: str, path: Path) -> tuple[int, int]:
    scopes: list[tuple[str, bool]] = []
    matches: list[tuple[int, int]] = []
    target = name.removeprefix("_root_.")
    for idx, line in enumerate(code):
        if scope := _LEAN_SCOPE_RE.fullmatch(line.strip()):
            kind, label = scope.groups()
            if (kind == "namespace" and not label) or (label and not re.fullmatch(_LEAN_NAME, label)):
                raise ValueError(f"Unsupported Lean scope in {path}:{idx + 1}")
            parts = (label or "").split(".")
            if kind == "end":
                for part in reversed(parts):
                    if not scopes or scopes.pop()[0] != part:
                        raise ValueError(f"Unmatched Lean end in {path}:{idx + 1}")
            else:
                # Named sections participate in 'end', but never in declaration names.
                scopes.extend((part, kind == "namespace") for part in parts)
            continue

        if decl := _DECL_HEADER_RE.match(line.lstrip()):
            raw = decl.group(1)
            if raw.startswith("_root_."):
                full = raw.removeprefix("_root_.")
            else:
                namespace = [part for part, is_namespace in scopes if is_namespace]
                full = ".".join([*namespace, raw])
            candidate = full if "." in name else full.rsplit(".", 1)[-1]
            if candidate == target:
                matches.append((idx, len(line) - len(line.lstrip())))
    if not matches:
        raise ValueError(f"Declaration {name!r} not found in {path}")
    if len(matches) != 1:
        raise ValueError(f"Declaration {name!r} is ambiguous in {path}")
    return matches[0]


def _lean_header_end(code: list[str], start: int, path: Path) -> tuple[int, int]:
    """Skip bracketed assignments and the ':=' of each ordinary local binding."""
    depth = 0
    pending_binding = False
    for idx in range(start, len(code)):
        line = code[idx]
        if idx > start and (
            _DECL_HEADER_RE.match(line.lstrip())
            or _LEAN_SCOPE_RE.fullmatch(line.strip())
            or line.lstrip().startswith("example ")
        ):
            break
        for token in _LEAN_HEADER_TOKEN_RE.finditer(line):
            value = token.group()
            if value in "([{⦃":
                depth += 1
            elif value in ")]}⦄":
                depth -= 1
            elif depth == 0 and token.lastgroup == "binding":
                if pending_binding or re.match(r"\s+rec\b", line[token.end():]):
                    raise ValueError(f"Unsupported Lean local binding in {path}:{idx + 1}")
                pending_binding = True
            elif depth == 0 and pending_binding:
                if value != ":=":
                    raise ValueError(f"Missing Lean binding assignment in {path}:{idx + 1}")
                pending_binding = False
            elif depth == 0:
                return idx, token.start() if value == ":=" else token.end()
    raise ValueError(f"Incomplete Lean header in {path}:{start + 1}")

