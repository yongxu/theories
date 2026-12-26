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
    return Path(__file__).resolve().parents[2]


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


def run_second_checker(
    module_name: str,
    declarations: Sequence[str] | None = None,
    *,
    repo_root: Path | None = None,
    formal_dir: str | Path | None = None,
    nanoda_bin: str | Path | None = None,
    lean4export_bin: str | Path | None = None,
    permitted_axioms: Sequence[str] = (),
    num_threads: int = 4,
    stack_size_bytes: int = 67108864,
    timeout_s: int = 180,
    require_current_tree: bool = False,
    save_export: Path | None = None,
) -> dict[str, Any]:
    """Run lean4export + nanoda. Current-tree mode needs named zero-axiom Dao
    targets and a prior local Lake build. It refuses mismatches with ValueError.
    Pass a new save_export path to retain the checked proof stream for replay.
    """
    mod = str(module_name).strip()
    if not mod or not _MODULE_NAME_RE.fullmatch(mod):
        raise ValueError(f"Invalid Lean module name: {module_name!r}")
    if not _is_strict_int(num_threads) or num_threads <= 0:
        raise ValueError("num_threads must be a positive int")
    if not _is_strict_int(stack_size_bytes) or stack_size_bytes <= 0:
        raise ValueError("stack_size_bytes must be a positive int")
    if not _is_strict_int(timeout_s) or timeout_s <= 0:
        raise ValueError("timeout_s must be a positive int")

    permitted = _validate_permitted_axioms(permitted_axioms)
    root = _resolve_repo_root(repo_root)
    source_rel = _module_source_rel(mod)
    source_file = root / source_rel
    if not source_file.is_file():
        raise FileNotFoundError(f"Lean source file not found: {source_file}")
    source_sha = sha256_file(source_file)

    if require_current_tree:
        if (permitted or not declarations or isinstance(declarations, str)
                or any(not isinstance(d, str) or not d.strip() for d in declarations)):
            raise ValueError("Current-tree checks require explicit declarations and no permitted axioms")
        if formal_dir is not None and Path(formal_dir).resolve() != root / "formal":
            raise ValueError("Current-tree checks cannot use another formal_dir")
        formal_dir = root / "formal"  # Disable the automatic main-worktree fallback.

    tools = find_second_checker_tools(
        root,
        nanoda_bin=nanoda_bin,
        lean4export_bin=lean4export_bin,
        formal_dir=formal_dir,
    )
    if not tools.available or tools.nanoda_bin is None or tools.lean4export_bin is None or tools.lake_bin is None or tools.formal_dir is None:
        return {
            "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
            "checker": "nanoda_bin",
            "checker_version": "unavailable",
            "exporter": "lean4export",
            "exporter_version": "unavailable",
            "format_version": "",
            "lean_version": "",
            "target": mod,
            "source_path": source_rel,
            "source_sha256": source_sha,
            "export_sha256": "",
            "declarations": list(declarations) if declarations else [],
            "checked_declarations_count": 0,
            "permitted_axioms": list(permitted),
            "axioms_observed": [],
            "sorry_count": 0,
            "returncode": -1,
            "stdout_summary": "",
            "stderr_summary": tools.reason,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "receipt_digest_sha256": "",
        }

    # Verify source parity if formal_dir lives in another checkout (e.g. main worktree).
    formal_source = tools.formal_dir.parent / source_rel
    if not formal_source.is_file() or sha256_file(formal_source) != source_sha:
        return {
            "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
            "checker": "nanoda_bin",
            "checker_version": _probe_nanoda_version(tools.nanoda_bin),
            "exporter": "lean4export",
            "exporter_version": "",
            "format_version": "",
            "lean_version": "",
            "target": mod,
            "source_path": source_rel,
            "source_sha256": source_sha,
            "export_sha256": "",
            "declarations": list(declarations) if declarations else [],
            "checked_declarations_count": 0,
            "permitted_axioms": list(permitted),
            "axioms_observed": [],
            "sorry_count": 0,
            "returncode": -1,
            "stdout_summary": "",
            "stderr_summary": f"formal_dir source mismatch against {source_rel}",
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "receipt_digest_sha256": "",
        }

    if declarations is not None:
        decl_list = [str(d).strip() for d in declarations if str(d).strip()]
    else:
        decl_list = _list_module_declarations(tools.lake_bin, tools.formal_dir, mod, timeout_s=timeout_s)
    if not decl_list:
        raise ValueError(f"No declarations resolved for module {mod!r}")

    export_env = None
    if require_current_tree:
        inputs = _current_tree_inputs(root, mod, decl_list)
        export_env = _check_current_build(tools.formal_dir, mod, inputs, tools.lake_bin, timeout_s)
        # Source text and an export can both mention an imported declaration.
        # Check actual ownership in the exact environment used for export.
        owned = _list_module_declarations(
            tools.lake_bin, tools.formal_dir, mod, timeout_s=timeout_s, export_env=export_env,
        )
        missing = sorted(set(decl_list).difference(owned))
        if missing:
            raise ValueError(f"Declarations not owned by compiled module {mod}: {missing}")

    with tempfile.TemporaryDirectory(prefix="open_mirror_nanoda_") as tmpdir:
        tmp = Path(tmpdir)
        ndjson_path = tmp / "export.ndjson"
        cfg_path = tmp / "nanoda.json"

        exp_cmd = [str(tools.lean4export_bin), mod, "--", *decl_list]
        if not require_current_tree:
            exp_cmd = [str(tools.lake_bin), "env", *exp_cmd]
        with ndjson_path.open("wb") as out_fh:
            exp_proc = subprocess.run(
                exp_cmd,
                cwd=str(tools.formal_dir),
                env=export_env,
                stdout=out_fh,
                stderr=subprocess.PIPE,
                timeout=timeout_s,
                check=False,
            )
        if exp_proc.returncode != 0:
            err_txt = exp_proc.stderr.decode("utf-8", errors="replace").strip()
            return {
                "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
                "checker": "nanoda_bin",
                "checker_version": _probe_nanoda_version(tools.nanoda_bin),
                "exporter": "lean4export",
                "exporter_version": "",
                "format_version": "",
                "lean_version": "",
                "target": mod,
                "source_path": source_rel,
                "source_sha256": source_sha,
                "export_sha256": "",
                "declarations": decl_list,
                "checked_declarations_count": 0,
                "permitted_axioms": list(permitted),
                "axioms_observed": [],
                "sorry_count": 0,
                "returncode": exp_proc.returncode,
                "stdout_summary": "",
                "stderr_summary": f"lean4export failed: {err_txt}",
                "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                "receipt_digest_sha256": "",
            }

        export_sha = sha256_file(ndjson_path)
        inspected = inspect_ndjson_export(
            ndjson_path, required_declarations=decl_list if require_current_tree else (),
        )
        meta = inspected["meta"]
        exporter_meta = meta.get("exporter") if isinstance(meta.get("exporter"), dict) else {}
        format_meta = meta.get("format") if isinstance(meta.get("format"), dict) else {}
        lean_meta = meta.get("lean") if isinstance(meta.get("lean"), dict) else {}
        if export_env is not None and (
            export_env["ELAN_TOOLCHAIN"] != f"leanprover/lean4:v{lean_meta.get('version')}"
            or not str(format_meta.get("version")).startswith(EXPECTED_EXPORT_FORMAT_MAJOR_MINOR)
        ):
            raise ValueError("Export format or Lean toolchain differs from current-tree requirements")

        cfg_payload = {
            "export_file_path": str(ndjson_path),
            "use_stdin": False,
            "num_threads": num_threads,
            "stack_size_bytes": stack_size_bytes,
            "permitted_axioms": list(permitted),
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": False,
            "print_axioms": False,
            "print_success_message": True,
        }
        cfg_path.write_text(json.dumps(cfg_payload, indent=2), encoding="utf-8")

        nan_proc = subprocess.run(
            [str(tools.nanoda_bin), str(cfg_path)],
            capture_output=True,
            text=True,
            timeout=timeout_s,
            check=False,
        )
        stdout_s = (nan_proc.stdout or "").strip()
        stderr_s = (nan_proc.stderr or "").strip()
        match = _NANODA_SUCCESS_RE.search(stdout_s)
        checked_count = int(match.group(1)) if match else 0
        axioms_obs = list(inspected["axioms_observed"])
        sorry_count = 1 if ("sorryAx" in axioms_obs or inspected["sorry_in_names"]) else 0

        receipt: dict[str, Any] = {
            "schema": SECOND_CHECKER_RECEIPT_SCHEMA,
            "checker": "nanoda_bin",
            "checker_version": _probe_nanoda_version(tools.nanoda_bin),
            "exporter": str(exporter_meta.get("name") or "lean4export"),
            "exporter_version": str(exporter_meta.get("version") or ""),
            "format_version": str(format_meta.get("version") or ""),
            "lean_version": str(lean_meta.get("version") or ""),
            "target": mod,
            "source_path": source_rel,
            "source_sha256": source_sha,
            "export_sha256": export_sha,
            "declarations": decl_list,
            "checked_declarations_count": checked_count,
            "permitted_axioms": list(permitted),
            "axioms_observed": axioms_obs,
            "sorry_count": sorry_count,
            "returncode": nan_proc.returncode,
            "stdout_summary": stdout_s,
            "stderr_summary": stderr_s,
            "timestamp_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        if require_current_tree:
            if inputs != _current_tree_inputs(root, mod, decl_list) or inputs[source_rel] != source_sha:
                raise ValueError("Current-tree inputs changed during export")
            if nan_proc.returncode == 0 and checked_count != inspected["declaration_blocks"]:
                raise ValueError("nanoda checked count differs from exported declaration count")
            receipt["current_tree_inputs"] = inputs
        if save_export is not None and nan_proc.returncode == 0:
            with ndjson_path.open("rb") as stream, save_export.open("xb") as output:
                shutil.copyfileobj(stream, output)
        receipt["receipt_digest_sha256"] = compute_receipt_digest(receipt)
        return receipt


def _target_matches(receipt_target: str, declarations: tuple[str, ...], expected_target: str) -> bool:
    exp = expected_target.strip()
    if not exp or exp == "unspecified":
        return False
    return receipt_target == exp or exp in declarations


def verify_second_checker_receipt(
    receipt: dict[str, Any],
    *,
    repo_root: Path | None = None,
    expected_target: str | None = None,
    expected_source_sha256: str | None = None,
    expected_export_sha256: str | None = None,
    require_zero_axioms: bool = False,
    ndjson_path: Path | None = None,
    require_current_tree: bool = False,
) -> SecondCheckerVerification:
    """Check the receipt. require_current_tree also needs repo_root and the live runner's
    closure binding. Pass ndjson_path to independently re-check the exported declarations.
    """
    if not isinstance(receipt, dict):
        return SecondCheckerVerification(
            valid=False,
            tampered=True,
            stale=False,
            mismatched=True,
            independent=False,
            checker="unknown",
            checker_version="",
            target="",
            source_path="",
            source_sha256="",
            export_sha256="",
            receipt_digest_sha256="",
            declarations=(),
            checked_declarations_count=0,
            axioms_observed=(),
            permitted_axioms=(),
            sorry_count=0,
            error_code="INVALID_RECEIPT_TYPE",
            note="Second-checker receipt must be a JSON object.",
        )

    checker_raw = str(receipt.get("checker") or "").strip()
    checker_norm = checker_raw.lower()
    checker_version = str(receipt.get("checker_version") or "").strip()
    target = str(receipt.get("target") or "").strip()
    source_path = str(receipt.get("source_path") or "").strip()
    source_sha = str(receipt.get("source_sha256") or "").strip()
    export_sha = str(receipt.get("export_sha256") or "").strip()
    rec_digest = str(receipt.get("receipt_digest_sha256") or "").strip()
    stdout_summary = str(receipt.get("stdout_summary") or "").strip()

    raw_decls = receipt.get("declarations")
    declarations = (
        tuple(str(d).strip() for d in raw_decls if isinstance(d, str) and d.strip())
        if isinstance(raw_decls, list)
        else ()
    )
    raw_perm = receipt.get("permitted_axioms")
    permitted = (
        tuple(str(a).strip() for a in raw_perm if isinstance(a, str) and a.strip())
        if isinstance(raw_perm, list)
        else ()
    )
    raw_obs = receipt.get("axioms_observed")
    observed = (
        tuple(str(a).strip() for a in raw_obs if isinstance(a, str) and a.strip())
        if isinstance(raw_obs, list)
        else ()
    )
    checked_count = receipt.get("checked_declarations_count")
    sorry_count = receipt.get("sorry_count")
    returncode = receipt.get("returncode")

    def _fail(
        code: str,
        note: str,
        *,
        tampered: bool = False,
        stale: bool = False,
        mismatched: bool = False,
        independent: bool = False,
    ) -> SecondCheckerVerification:
        return SecondCheckerVerification(
            valid=False,
            tampered=tampered,
            stale=stale,
            mismatched=mismatched,
            independent=independent,
            checker=checker_raw or "none",
            checker_version=checker_version,
            target=target,
            source_path=source_path,
            source_sha256=source_sha,
            export_sha256=export_sha,
            receipt_digest_sha256=rec_digest,
            declarations=declarations,
            checked_declarations_count=checked_count if _is_strict_int(checked_count) else 0,
            axioms_observed=observed,
            permitted_axioms=permitted,
            sorry_count=sorry_count if _is_strict_int(sorry_count) else 0,
            error_code=code,
            note=note,
        )

    if receipt.get("schema") != SECOND_CHECKER_RECEIPT_SCHEMA:
        return _fail("INVALID_SCHEMA", "Unexpected or missing second-checker receipt schema.", mismatched=True)

    if is_non_independent_checker(checker_norm) or not is_independent_lean_checker(checker_norm):
        return _fail(
            "NON_INDEPENDENT_CHECKER",
            f"Checker {checker_raw!r} is not an independent external Lean proof kernel.",
            mismatched=True,
            independent=False,
        )

    if not target or not source_path:
        return _fail("MISSING_TARGET_OR_SOURCE", "Receipt missing target or source_path.", mismatched=True, independent=True)

    if not _is_sha256_hex(source_sha) or not _is_sha256_hex(export_sha) or not _is_sha256_hex(rec_digest):
        return _fail(
            "INVALID_DIGEST_FORMAT",
            "source_sha256, export_sha256, and receipt_digest_sha256 must be 64-char hex SHA-256.",
            tampered=True,
            mismatched=True,
            independent=True,
        )

    if not isinstance(raw_decls, list) or not declarations or len(declarations) != len(raw_decls):
        return _fail("MISSING_DECLARATIONS", "Receipt must bind a non-empty list of checked declarations.", mismatched=True, independent=True)

    if not isinstance(raw_perm, list) or not isinstance(raw_obs, list):
        return _fail("INVALID_AXIOM_LISTS", "permitted_axioms and axioms_observed must be lists.", mismatched=True, independent=True)

    if not _is_strict_int(checked_count) or checked_count <= 0:
        return _fail("INVALID_CHECKED_COUNT", "checked_declarations_count must be a positive int.", mismatched=True, independent=True)

    if not _is_strict_int(sorry_count) or sorry_count != 0:
        return _fail("SORRY_AXIOM_PRESENT", f"Receipt reports non-zero sorry_count={sorry_count!r}.", mismatched=True, independent=True)

    if not _is_strict_int(returncode) or returncode != 0:
        return _fail("CHECKER_FAILED", f"Second checker exited with returncode={returncode!r}.", mismatched=True, independent=True)

    expected_digest = compute_receipt_digest(receipt)
    if rec_digest != expected_digest:
        return _fail(
            "RECEIPT_DIGEST_TAMPERED",
            "Canonical receipt_digest_sha256 mismatch (receipt payload was modified).",
            tampered=True,
            mismatched=True,
            independent=True,
        )

    if _NANODA_SKIPPED_RE.search(stdout_summary):
        return _fail(
            "UNPERMITTED_AXIOMS_SKIPPED",
            "Checker output reports skipped unpermitted axioms.",
            mismatched=True,
            independent=True,
        )

    if checker_norm in ("nanoda_bin", "nanoda"):
        match = _NANODA_SUCCESS_RE.search(stdout_summary)
        if not match or int(match.group(1)) != checked_count:
            return _fail(
                "STDOUT_COUNT_MISMATCH",
                "nanoda_bin stdout summary missing or disagrees with checked_declarations_count.",
                tampered=True,
                mismatched=True,
                independent=True,
            )

    if any(ax in FORBIDDEN_AXIOMS for ax in observed) or any(ax in FORBIDDEN_AXIOMS for ax in permitted):
        return _fail(
            "FORBIDDEN_SORRY_AXIOM",
            "sorryAx is forbidden in permitted_axioms and axioms_observed.",
            mismatched=True,
            independent=True,
        )

    for ax in permitted:
        if ax not in STANDARD_LEAN_AXIOMS:
            return _fail(
                "NON_STANDARD_PERMITTED_AXIOM",
                f"Non-standard axiom {ax!r} in permitted_axioms.",
                mismatched=True,
                independent=True,
            )

    for ax in observed:
        if ax not in STANDARD_LEAN_AXIOMS or ax not in permitted:
            return _fail(
                "UNPERMITTED_OBSERVED_AXIOM",
                f"Observed axiom {ax!r} is not standard and explicitly permitted.",
                mismatched=True,
                independent=True,
            )

    bound = "current_tree_inputs" in receipt
    if (require_current_tree and not bound) or (bound and repo_root is None):
        return _fail("MISSING_CURRENT_TREE", "Need repo_root and a current-tree receipt.",
                     mismatched=True, independent=True)
    if (require_zero_axioms and (observed or permitted)) or (bound and (raw_obs or raw_perm)):
        return _fail(
            "AXIOMS_NOT_EMPTY",
            f"Zero-axiom contract violated: observed={list(observed)}, permitted={list(permitted)}.",
            mismatched=True,
            independent=True,
        )

    # Named checks are a subset. They cannot certify their entire parent module.
    if expected_target is not None and (
        not _target_matches(target, declarations, expected_target)
        or (bound and expected_target.strip() not in declarations)
    ):
        return _fail(
            "TARGET_MISMATCH",
            f"Receipt target {target!r} / declarations do not match expected target {expected_target!r}.",
            mismatched=True,
            independent=True,
        )

    if expected_source_sha256 is not None and source_sha != expected_source_sha256.strip():
        return _fail(
            "EXPECTED_SOURCE_SHA_MISMATCH",
            "Receipt source_sha256 does not match expected_source_sha256.",
            mismatched=True,
            independent=True,
        )

    if expected_export_sha256 is not None and export_sha != expected_export_sha256.strip():
        return _fail(
            "EXPECTED_EXPORT_SHA_MISMATCH",
            "Receipt export_sha256 does not match expected_export_sha256.",
            mismatched=True,
            independent=True,
        )

    if repo_root is not None:
        root = Path(repo_root).resolve()
        if bound:
            try:
                inputs = _current_tree_inputs(root, target, declarations)
                toolchain = (root / "formal/lean-toolchain").read_text(encoding="utf-8").strip()
                if (source_path != _module_source_rel(target) or inputs != receipt["current_tree_inputs"]
                        or toolchain != f"leanprover/lean4:v{receipt.get('lean_version')}"
                        or not str(receipt.get("format_version")).startswith(EXPECTED_EXPORT_FORMAT_MAJOR_MINOR)):
                    raise ValueError("Dao source closure or toolchain inputs differ")
            except (OSError, ValueError) as exc:
                return _fail("CURRENT_TREE_MISMATCH", str(exc), stale=True, independent=True)
        disk_source = root / source_path
        if not disk_source.is_file():
            return _fail(
                "SOURCE_MISSING_ON_DISK",
                f"Source file {source_path!r} does not exist on disk.",
                stale=True,
                independent=True,
            )
        if sha256_file(disk_source) != source_sha:
            return _fail(
                "SOURCE_STALE_ON_DISK",
                f"Source file {source_path!r} on disk changed since receipt generation.",
                stale=True,
                independent=True,
            )

    if ndjson_path is not None:
        if not ndjson_path.is_file():
            return _fail(
                "EXPORT_MISSING_ON_DISK",
                f"NDJSON export file {ndjson_path} does not exist on disk.",
                stale=True,
                independent=True,
            )
        if sha256_file(ndjson_path) != export_sha:
            return _fail(
                "EXPORT_SHA_MISMATCH_ON_DISK",
                f"NDJSON export file {ndjson_path} SHA-256 differs from receipt export_sha256.",
                tampered=True,
                mismatched=True,
                independent=True,
            )
        if bound:
            try:
                inspected = inspect_ndjson_export(ndjson_path, required_declarations=declarations)
                meta = inspected["meta"]
                if (meta["lean"]["version"] != receipt.get("lean_version")
                        or meta["format"]["version"] != receipt.get("format_version")
                        or inspected["declaration_blocks"] != checked_count
                        or inspected["axioms_observed"] or inspected["sorry_in_names"]):
                    raise ValueError("Export metadata, declaration count or axioms differ from receipt")
            except (OSError, ValueError, TypeError, KeyError) as exc:
                return _fail("EXPORT_CONTENT_MISMATCH", str(exc), mismatched=True, independent=True)

    return SecondCheckerVerification(
        valid=True,
        tampered=False,
        stale=False,
        mismatched=False,
        independent=True,
        checker=checker_raw,
        checker_version=checker_version,
        target=target,
        source_path=source_path,
        source_sha256=source_sha,
        export_sha256=export_sha,
        receipt_digest_sha256=rec_digest,
        declarations=declarations,
        checked_declarations_count=checked_count,
        axioms_observed=observed,
        permitted_axioms=permitted,
        sorry_count=0,
        error_code="OK",
        note=f"Verified {checked_count} declarations via independent checker {checker_raw} ({checker_version}).",
    )


def _extract_structured_receipt(
    independent_checker: str | bool | dict[str, Any] | None,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
    explicit_receipt: dict[str, Any] | None,
) -> dict[str, Any] | None:
    if isinstance(explicit_receipt, dict):
        return explicit_receipt
    if isinstance(independent_checker, dict):
        if independent_checker.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
            return independent_checker
        nested = independent_checker.get("receipt")
        if isinstance(nested, dict) and nested.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
            return nested
    if isinstance(evidence, dict):
        if evidence.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
            return evidence
        for key in ("second_checker_receipt", "receipt"):
            cand = evidence.get(key)
            if isinstance(cand, dict) and cand.get("schema") == SECOND_CHECKER_RECEIPT_SCHEMA:
                return cand
    return None


def _sanitize_non_theorem_lean_refs(
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> str | dict[str, Any] | list[str] | tuple[str, ...] | None:
    """Neutralize non-theorem doc anchor phrases ('Lean anchors', 'Lean links') in evidence."""
    if isinstance(evidence, str):
        return _NON_THEOREM_LEAN_REF_RE.sub("doc", evidence)
    if isinstance(evidence, list):
        return [_NON_THEOREM_LEAN_REF_RE.sub("doc", str(x)) if isinstance(x, str) else x for x in evidence]
    if isinstance(evidence, tuple):
        return tuple(_NON_THEOREM_LEAN_REF_RE.sub("doc", str(x)) if isinstance(x, str) else x for x in evidence)
    if isinstance(evidence, dict):
        cleaned: dict[str, Any] = {}
        for k, v in evidence.items():
            cleaned[k] = _NON_THEOREM_LEAN_REF_RE.sub("doc", v) if isinstance(v, str) else v
        return cleaned
    return evidence


def _sanitize_checker_arg(
    independent_checker: str | bool | dict[str, Any] | None,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> tuple[str | bool | dict[str, Any] | None, str | None]:
    """Reject single-kernel/C++-family checkers (`leanchecker`, `lean`, `self`) before audit_ai_claim."""
    raw = independent_checker
    if raw is None and isinstance(evidence, dict):
        raw = evidence.get("independent_checker")
        if raw is None:
            raw = evidence.get("external_checker")
    if isinstance(raw, dict):
        filtered = {
            k: v
            for k, v in raw.items()
            if not is_non_independent_checker(str(k)) and not is_non_independent_checker(str(v))
        }
        if not filtered:
            return "none", "leanchecker" if any("leanchecker" in str(k).lower() for k in raw) else "none"
        return filtered, None
    if isinstance(raw, str) and is_non_independent_checker(raw):
        return "none", raw.strip() or "none"
    return independent_checker, None


def audit_claim_with_second_checker(
    claim: str,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    sorry_count: int | None = None,
    line_count: int | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    physical_scope: str | dict[str, Any] | None = None,
    mode: str = "compact",
    *,
    second_checker_receipt: dict[str, Any] | None = None,
    repo_root: Path | None = None,
    expected_target: str | None = None,
    require_zero_axioms: bool = False,
) -> ClaimAuditResult:
    """Audit a formal or empirical claim using verified second-kernel Lean receipts.

    Wraps `mirror_core.audit_ai_claim` without mutating frozen `mirror_core.py`:
    - Verifies `open-mirror-second-checker-receipt/v1` receipts cryptographically (and
      optionally against `repo_root` on-disk source SHA-256 and `expected_target`).
    - Rejects `leanchecker` / `lean4checker` / `lean` / `self` (stays `SINGLE_KERNEL_TRUST_BOUNDARY`).
    - Fails closed (`OBSTRUCTED`) on tampered receipts or `sorryAx` / unpermitted axioms.
    - Neutralizes non-theorem doc-anchor cues (`"Lean anchors"`, `"Lean links"`) in receipts.
    """
    from mirror.legacy.mirror_core import audit_ai_claim  # noqa: PLC0415

    receipt_obj = _extract_structured_receipt(independent_checker, evidence, second_checker_receipt)
    if receipt_obj is None:
        sanitized_checker, rejected_label = _sanitize_checker_arg(independent_checker, evidence)
        sanitized_ev = _sanitize_non_theorem_lean_refs(evidence)
        if isinstance(sanitized_ev, dict) and rejected_label is not None:
            sanitized_ev = dict(sanitized_ev)
            if "independent_checker" in sanitized_ev:
                sanitized_ev["independent_checker"] = "none"
            if "external_checker" in sanitized_ev:
                sanitized_ev["external_checker"] = "none"
        res = audit_ai_claim(
            claim=claim,
            evidence=sanitized_ev,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=sanitized_checker,
            physical_scope=physical_scope,
            mode=mode,
        )
        if rejected_label and rejected_label != "none":
            return replace(res, independent_checker=rejected_label)
        return res

    ver = verify_second_checker_receipt(
        receipt_obj,
        repo_root=repo_root,
        expected_target=expected_target,
        require_zero_axioms=require_zero_axioms,
    )

    if ver.valid:
        checker_label = f"{ver.checker} ({ver.checker_version})" if ver.checker_version else ver.checker
        verified_ev_line = (
            f"Lean 4 .olean exported ({ver.target}, export_sha256={ver.export_sha256[:12]}) "
            f"and verified by {checker_label}: {ver.checked_declarations_count} declarations, "
            f"0 sorry, axioms={list(ver.axioms_observed)}."
        )
        if isinstance(evidence, dict):
            clean_ev: dict[str, Any] = {
                k: v
                for k, v in evidence.items()
                if k not in ("second_checker_receipt", "receipt", "schema", "axioms")
            }
            clean_ev["lean_check"] = verified_ev_line
            clean_ev["sorry_count"] = 0
        else:
            clean_ev = {"lean_check": verified_ev_line, "sorry_count": 0}
        return audit_ai_claim(
            claim=claim,
            evidence=clean_ev,
            sorry_count=sorry_count if sorry_count is not None else 0,
            line_count=line_count,
            independent_checker=checker_label,
            physical_scope=physical_scope,
            mode=mode,
        )

    if ver.error_code == "NON_INDEPENDENT_CHECKER":
        single_ev = {
            "lean_check": f"Single-kernel check only ({ver.checker}); no independent external replay.",
            "sorry_count": sorry_count if sorry_count is not None else ver.sorry_count,
        }
        res = audit_ai_claim(
            claim=claim,
            evidence=single_ev,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker="none",
            physical_scope=physical_scope,
            mode=mode,
        )
        return replace(res, independent_checker=ver.checker)

    # Receipt invalid, tampered, stale, target-mismatched, or carrying sorryAx / unpermitted axiom.
    sorry_for_audit = 1 if ver.error_code in ("FORBIDDEN_SORRY_AXIOM", "SORRY_AXIOM_PRESENT") else sorry_count
    failed_ev = {
        "lean_check": f"Second-checker verification failed ({ver.error_code}): {ver.note}",
    }
    base_res = audit_ai_claim(
        claim=claim,
        evidence=failed_ev,
        sorry_count=sorry_for_audit,
        line_count=line_count,
        independent_checker="failed",
        physical_scope=physical_scope,
        mode=mode,
    )

    hard_tamper_or_refute = ver.tampered or ver.error_code in _HARD_TAMPER_OR_REFUTE_CODES
    if not hard_tamper_or_refute:
        return replace(base_res, independent_checker=ver.checker)

    extra_claim = ClaimClassification(
        excerpt=_short_phrase(f"{ver.error_code}: {ver.note}", 110),
        status="OBSTRUCTED",
        reason_code="SECOND_CHECKER_RECEIPT_INVALID",
        explanation=f"Second-checker receipt failed verification ({ver.error_code}): {ver.note}",
    )
    extra_omission = OmissionItem(
        category="second_checker_failure",
        title=f"Second-checker receipt rejected ({ver.error_code})",
        detail=ver.note,
        severity="high",
    )
    new_claims = [extra_claim, *base_res.claims]
    new_omissions = [extra_omission, *base_res.omissions]
    new_obs_count = sum(1 for c in new_claims if c.status == "OBSTRUCTED")
    wf = base_res.wen_frame
    new_wf = WenMirrorFrame(
        ding=f"[{base_res.proof_status}] Second-checker receipt rejected ({ver.error_code})",
        jing=wf.jing,
        lue=" / ".join(o.title for o in new_omissions[:3]),
        que=f"[OBSTRUCTED:SECOND_CHECKER_RECEIPT_INVALID] {_short_phrase(extra_claim.excerpt, 58)}",
        tan="Which exact digest, axiom, or target binding failed in the second-checker receipt?",
        shoujie=wf.shoujie,
        surface_inner_alignment=SURFACE_INNER_SPLIT,
    )
    return replace(
        base_res,
        overall_status="OBSTRUCTED",
        independent_checker=ver.checker,
        claims=new_claims,
        omissions=new_omissions,
        obstructed_count=new_obs_count,
        wen_frame=new_wf,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
    )


@dataclass(frozen=True)
class StatementReviewReceipt:
    """Orthogonal review receipt binding a prose claim to a Lean formal statement hash."""

    formal_statement_sha256: str
    medium: str
    reviewer: str
    verdict: str
    schema: str = STATEMENT_REVIEW_RECEIPT_SCHEMA
    target_declaration: str = ""
    claim_sha256: str = ""
    rationale: str = ""
    reviewed_at_utc: str = ""
    review_digest_sha256: str = ""

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        if not data["review_digest_sha256"]:
            data["review_digest_sha256"] = compute_statement_review_digest(data)
        return data


@dataclass(frozen=True)
class TypedReceiptAuditResult:
    """Two-axis audit result separating proof-object verification from statement-prose fidelity.

    `StatementReviewReceipt` (`formal_statement_sha256`, prose-vs-Lean semantic fidelity) and
    `GeneralBundle` (`wen_surface_bundle_sha256`, Wen surface/precedence determinism) remain
    strictly orthogonal and never interchangeable.
    """

    receipt_kind: str
    proof_object_status: str
    statement_fidelity_status: str
    statement_fidelity_checked: bool
    overall_status: str
    reasons: tuple[str, ...]
    base_audit: ClaimAuditResult
    second_checker_verification: SecondCheckerVerification | None = None
    statement_review_verdict: str | None = None
    statement_review_error_code: str | None = None
    formal_statement_sha256: str | None = None
    wen_surface_bundle_sha256: str | None = None
    verdict: str = ""
    wall_bits: int = WALL_BIT_LI

    def __post_init__(self) -> None:
        validate_wall_bits(self.wall_bits)
        if self.wen_surface_bundle_sha256 is not None:
            if not _is_sha256_hex(self.wen_surface_bundle_sha256):
                raise ValueError(
                    "wen_surface_bundle_sha256 must be a 64-character lowercase hex SHA-256 or None"
                )
        expected_default = OVERALL_STATUS_TO_VERDICT.get(self.overall_status, "WEI")
        if not self.verdict:
            object.__setattr__(self, "verdict", expected_default)
        if self.verdict not in VERDICT_STATES:
            raise ValueError(f"verdict must be one of {VERDICT_STATES}, got {self.verdict!r}")
        if self.overall_status == "GROUNDED" and self.verdict != "DING":
            raise ValueError(f"GROUNDED requires verdict='DING', got {self.verdict!r}")
        if self.overall_status == "OBSTRUCTED" and self.verdict != "BEI":
            raise ValueError(f"OBSTRUCTED requires verdict='BEI', got {self.verdict!r}")
        if self.overall_status == "OPEN_LOCUS" and self.verdict not in ("WEI", "QUE"):
            raise ValueError(f"OPEN_LOCUS requires verdict in ('WEI', 'QUE'), got {self.verdict!r}")

    def to_dict(self) -> dict[str, Any]:
        return {
            "receipt_kind": self.receipt_kind,
            "proof_object_status": self.proof_object_status,
            "statement_fidelity_status": self.statement_fidelity_status,
            "statement_fidelity_checked": self.statement_fidelity_checked,
            "overall_status": self.overall_status,
            "verdict": self.verdict,
            "wall_bits": self.wall_bits,
            "walls": wall_names_from_bits(self.wall_bits),
            "reasons": list(self.reasons),
            "base_audit": self.base_audit.to_dict(),
            "second_checker_verification": (
                self.second_checker_verification.to_dict()
                if self.second_checker_verification is not None
                else None
            ),
            "statement_review_verdict": self.statement_review_verdict,
            "statement_review_error_code": self.statement_review_error_code,
            "formal_statement_sha256": self.formal_statement_sha256,
            "wen_surface_bundle_sha256": self.wen_surface_bundle_sha256,
        }


def compute_statement_review_digest(receipt: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest for a StatementReviewReceipt payload."""
    payload = {
        "schema": receipt.get("schema"),
        "formal_statement_sha256": receipt.get("formal_statement_sha256"),
        "medium": receipt.get("medium"),
        "reviewer": receipt.get("reviewer"),
        "verdict": receipt.get("verdict"),
        "target_declaration": receipt.get("target_declaration") or "",
        "claim_sha256": receipt.get("claim_sha256") or "",
        "rationale": receipt.get("rationale") or "",
        "reviewed_at_utc": receipt.get("reviewed_at_utc") or "",
    }
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def verify_statement_review_receipt(
    review: StatementReviewReceipt | dict[str, Any],
    *,
    expected_statement_sha256: str | None = None,
    expected_target_declaration: str | None = None,
    claim_text: str | None = None,
) -> tuple[bool, str, str, StatementReviewReceipt | None]:
    """Validate a StatementReviewReceipt strictly fail-closed."""
    if isinstance(review, StatementReviewReceipt):
        raw: dict[str, Any] = review.to_dict()
    elif isinstance(review, dict):
        raw = dict(review)
    else:
        return (False, "INVALID_REVIEW_RECEIPT_TYPE", "StatementReviewReceipt must be a dataclass or dict.", None)

    schema = raw.get("schema")
    if schema != STATEMENT_REVIEW_RECEIPT_SCHEMA:
        return (
            False,
            "INVALID_REVIEW_SCHEMA",
            f"Expected schema {STATEMENT_REVIEW_RECEIPT_SCHEMA!r}, got {schema!r}.",
            None,
        )

    stmt_sha = raw.get("formal_statement_sha256")
    if not _is_sha256_hex(stmt_sha):
        return (
            False,
            "INVALID_STATEMENT_SHA256",
            "formal_statement_sha256 must be a 64-character lowercase hex SHA-256 string.",
            None,
        )
    if expected_statement_sha256 is not None and stmt_sha != expected_statement_sha256.strip():
        return (
            False,
            "STATEMENT_SHA256_MISMATCH",
            "StatementReviewReceipt formal_statement_sha256 does not match expected statement hash.",
            None,
        )

    medium_raw = raw.get("medium")
    medium = medium_raw.strip() if isinstance(medium_raw, str) else ""
    if len(medium) < 2 or medium.lower() in _PLACEHOLDER_REVIEW_MEDIUMS:
        return (False, "INVALID_REVIEW_MEDIUM", "StatementReviewReceipt requires a substantive non-empty medium.", None)

    reviewer_raw = raw.get("reviewer")
    reviewer = reviewer_raw.strip() if isinstance(reviewer_raw, str) else ""
    if len(reviewer) < 2 or reviewer.lower() in _PLACEHOLDER_REVIEWERS:
        return (
            False,
            "INVALID_REVIEWER",
            "StatementReviewReceipt requires a non-empty, non-self reviewer identifier.",
            None,
        )

    verdict_raw = raw.get("verdict")
    verdict = verdict_raw.strip().upper() if isinstance(verdict_raw, str) else ""
    if verdict not in ALLOWED_STATEMENT_REVIEW_VERDICTS:
        return (
            False,
            "INVALID_REVIEW_VERDICT",
            f"verdict must be one of {sorted(ALLOWED_STATEMENT_REVIEW_VERDICTS)}, got {verdict_raw!r}.",
            None,
        )

    target_decl_raw = raw.get("target_declaration")
    if target_decl_raw is not None and not isinstance(target_decl_raw, str):
        return (False, "INVALID_TARGET_DECLARATION", "target_declaration must be a string.", None)
    target_decl = (target_decl_raw or "").strip()
    if expected_target_declaration is not None:
        exp_decl = expected_target_declaration.strip()
        if not target_decl or target_decl != exp_decl:
            return (
                False,
                "REVIEW_TARGET_MISMATCH",
                f"Review targets {target_decl!r}, expected {expected_target_declaration!r}.",
                None,
            )

    claim_sha_raw = raw.get("claim_sha256")
    if claim_sha_raw is not None and not isinstance(claim_sha_raw, str):
        return (False, "INVALID_CLAIM_SHA256", "claim_sha256 must be a string.", None)
    claim_sha = (claim_sha_raw or "").strip()
    if claim_sha:
        if not _is_sha256_hex(claim_sha):
            return (False, "INVALID_CLAIM_SHA256", "claim_sha256 must be a 64-character lowercase hex SHA-256.", None)
        if claim_text is not None:
            actual_claim_sha = hashlib.sha256(claim_text.encode("utf-8")).hexdigest()
            if claim_sha != actual_claim_sha:
                return (
                    False,
                    "CLAIM_SHA256_MISMATCH",
                    "StatementReviewReceipt claim_sha256 does not match the audited claim text.",
                    None,
                )

    rationale_raw = raw.get("rationale")
    if rationale_raw is not None and not isinstance(rationale_raw, str):
        return (False, "INVALID_REVIEW_RATIONALE", "rationale must be a string.", None)
    rationale = (rationale_raw or "").strip()

    reviewed_at_raw = raw.get("reviewed_at_utc")
    if reviewed_at_raw is not None and not isinstance(reviewed_at_raw, str):
        return (False, "INVALID_REVIEW_TIMESTAMP", "reviewed_at_utc must be a string.", None)
    reviewed_at = (reviewed_at_raw or "").strip()

    rec_digest_raw = raw.get("review_digest_sha256")
    if rec_digest_raw is not None and not isinstance(rec_digest_raw, str):
        return (False, "INVALID_REVIEW_DIGEST", "review_digest_sha256 must be a string.", None)
    rec_digest = (rec_digest_raw or "").strip()
    normalized_dict = {
        "schema": STATEMENT_REVIEW_RECEIPT_SCHEMA,
        "formal_statement_sha256": stmt_sha,
        "medium": medium,
        "reviewer": reviewer,
        "verdict": verdict,
        "target_declaration": target_decl,
        "claim_sha256": claim_sha,
        "rationale": rationale,
        "reviewed_at_utc": reviewed_at,
    }
    expected_digest = compute_statement_review_digest(normalized_dict)
    if not rec_digest:
        return (
            False,
            "MISSING_REVIEW_DIGEST",
            "StatementReviewReceipt requires a 64-char lowercase hex review_digest_sha256.",
            None,
        )
    if not _is_sha256_hex(rec_digest):
        return (False, "INVALID_REVIEW_DIGEST", "review_digest_sha256 must be 64-char lowercase hex.", None)
    if rec_digest != expected_digest:
        return (
            False,
            "REVIEW_DIGEST_TAMPERED",
            "StatementReviewReceipt canonical digest mismatch (payload was modified).",
            None,
        )

    normalized = StatementReviewReceipt(
        formal_statement_sha256=stmt_sha,
        medium=medium,
        reviewer=reviewer,
        verdict=verdict,
        schema=STATEMENT_REVIEW_RECEIPT_SCHEMA,
        target_declaration=target_decl,
        claim_sha256=claim_sha,
        rationale=rationale,
        reviewed_at_utc=reviewed_at,
        review_digest_sha256=expected_digest,
    )
    return (True, "OK", f"Valid StatementReviewReceipt ({verdict}) by {reviewer} via {medium}.", normalized)


def _flatten_evidence_text(evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None) -> str:
    if evidence is None:
        return ""
    if isinstance(evidence, str):
        return evidence
    if isinstance(evidence, dict):
        parts: list[str] = []
        for k, v in evidence.items():
            if k in ("receipt_kind", "independent_checker", "external_checker"):
                continue
            if isinstance(v, str):
                parts.append(f"{k}: {v}")
            elif isinstance(v, (int, bool)):
                parts.append(f"{k}: {v}")
        return " | ".join(parts)
    if isinstance(evidence, (list, tuple)):
        return " | ".join(str(x) for x in evidence)
    return str(evidence)


def _sanitize_non_theorem_wasm_refs(
    value: str | dict[str, Any] | list[str] | tuple[str, ...] | None,
) -> str | dict[str, Any] | list[str] | tuple[str, ...] | None:
    if isinstance(value, str):
        return _NON_THEOREM_WASM_REF_RE.sub("binary", value)
    if isinstance(value, list):
        return [_NON_THEOREM_WASM_REF_RE.sub("binary", str(x)) if isinstance(x, str) else x for x in value]
    if isinstance(value, tuple):
        return tuple(_NON_THEOREM_WASM_REF_RE.sub("binary", str(x)) if isinstance(x, str) else x for x in value)
    if isinstance(value, dict):
        return {k: (_NON_THEOREM_WASM_REF_RE.sub("binary", v) if isinstance(v, str) else v) for k, v in value.items()}
    return value


def _claim_asserts_formal_lean_theorem(claim: str) -> bool:
    neutralized = _NON_THEOREM_LEAN_REF_RE.sub("doc", str(claim or ""))
    return bool(_FORMAL_LEAN_THEOREM_CLAIM_RE.search(neutralized))


def classify_receipt_kind(
    *,
    claim: str = "",
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    receipt_kind: str | ReceiptKind | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    second_checker_receipt: dict[str, Any] | None = None,
) -> ReceiptKind:
    """Classify a claim/evidence bundle into one of four typed ReceiptKind values.

    Fail-closed rules:
    - Prose mentioning `nanoda_bin` or `receipt_kind="lean_dual_kernel"` without a
      structured `open-mirror-second-checker-receipt/v1` receipt is NEVER promoted
      to `LEAN_DUAL_KERNEL_RECEIPT`.
    - `offline_replay` / `ledger_audit` claiming a formal Lean theorem without a
      dual-kernel receipt is NEVER classified as `NON_THEOREM_DETERMINISTIC_REPLAY`.
    - Non-theorem doc-anchor audits (`"Lean anchors"`) and deterministic WASM
      binary SHA-256 replay (`R2-BEN-09`) classify cleanly as
      `NON_THEOREM_DETERMINISTIC_REPLAY`.
    """
    structured = _extract_structured_receipt(independent_checker, evidence, second_checker_receipt)
    if structured is not None:
        checker_name = str(structured.get("checker") or "").strip().lower()
        if is_independent_lean_checker(checker_name):
            return ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT
        if "lean" in checker_name or "lake" in checker_name:
            return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD
        return ReceiptKind.UNVERIFIED_OR_SELF_REPORT

    hint_raw = receipt_kind
    if hint_raw is None and isinstance(evidence, dict):
        ev_hint = evidence.get("receipt_kind")
        if isinstance(ev_hint, (str, ReceiptKind)):
            hint_raw = ev_hint
    hint = str(hint_raw.value if isinstance(hint_raw, ReceiptKind) else (hint_raw or "")).strip().lower()

    ev_text_raw = _flatten_evidence_text(evidence)
    ev_text = _NON_THEOREM_LEAN_REF_RE.sub("doc", ev_text_raw)
    asserts_theorem = _claim_asserts_formal_lean_theorem(claim)
    has_lean_build_ev = bool(_LEAN_BUILD_EVIDENCE_RE.search(ev_text))
    has_replay_ev = bool(_DETERMINISTIC_REPLAY_EVIDENCE_RE.search(ev_text))

    if hint in _DUAL_KERNEL_HINT_KINDS:
        # No structured v1 receipt present -> fail closed.
        return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD if has_lean_build_ev else ReceiptKind.UNVERIFIED_OR_SELF_REPORT

    if hint in _SINGLE_KERNEL_HINT_KINDS:
        return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD

    if hint in _NON_THEOREM_REPLAY_HINT_KINDS:
        if asserts_theorem:
            return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD if has_lean_build_ev else ReceiptKind.UNVERIFIED_OR_SELF_REPORT
        if has_replay_ev and not has_lean_build_ev:
            return ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY
        return ReceiptKind.UNVERIFIED_OR_SELF_REPORT

    if has_lean_build_ev:
        return ReceiptKind.LEAN_SINGLE_KERNEL_BUILD
    if asserts_theorem:
        return ReceiptKind.UNVERIFIED_OR_SELF_REPORT
    if has_replay_ev:
        return ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY
    return ReceiptKind.UNVERIFIED_OR_SELF_REPORT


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


def extract_lean_declaration_statement_sha256(lean_path: Path, declaration_name: str) -> dict[str, Any]:
    """Hash a source header, without Lean elaboration or any claim of type equivalence.

    Recognizes line-oriented declarations with ordinary identifiers and a top-level
    ':=' or final 'where'. Dotted names must match exactly. A bare name is accepted
    only when unique in this file.
    """
    source = lean_path.read_text(encoding="utf-8")
    lines = source.split("\n")
    code = _lean_code_lines(source)
    start_idx, start_col = _lean_declaration_start(code, declaration_name.strip(), lean_path)
    end_idx, end_col = _lean_header_end(code, start_idx, lean_path)

    sig_lines = lines[start_idx:end_idx + 1]
    sig_lines[-1] = sig_lines[-1][:end_col]
    sig_lines[0] = sig_lines[0][start_col:]

    header_text = "\n".join(line.rstrip() for line in sig_lines).strip()
    stmt_sha = hashlib.sha256(header_text.encode("utf-8")).hexdigest()
    return {
        "declaration": declaration_name,
        "source_path": str(lean_path),
        "start_line": start_idx + 1,
        "end_line": end_idx + 1,
        "header_text": header_text,
        "formal_statement_sha256": stmt_sha,
    }


def current_review_issue(
    root: Path | None, source_path: str, declarations: Sequence[str],
    name: str, statement_sha: str, *, claim_text: str | None, claim_sha: str,
) -> tuple[str, str] | None:
    """Keep the reviewed source header and the proof-object subset on the same declaration."""
    if not name or name not in declarations:
        return "REVIEW_TARGET_MISMATCH", "The reviewed declaration is outside the checked targets."
    if root is None:
        return "MISSING_CURRENT_TREE", "Reading a current source header requires the repository root."
    try:
        actual = extract_lean_declaration_statement_sha256(Path(root) / source_path, name)
    except (ValueError, OSError) as exc:
        return "REVIEW_HEADER_UNAVAILABLE", str(exc)
    if statement_sha != actual["formal_statement_sha256"]:
        return "STATEMENT_SHA256_MISMATCH", "The review does not cover the current declaration header."
    if claim_text is not None and not claim_sha:
        return "MISSING_CLAIM_SHA256", "The review does not identify the prose being audited."
    return None


def _reconcile_base_audit(
    base_res: ClaimAuditResult,
    *,
    target_status: str,
    reason_code: str,
    explanation: str,
    omission_title: str,
    omission_category: str,
    tan_prompt: str,
    severity: str,
) -> ClaimAuditResult:
    if base_res.overall_status == target_status and any(c.reason_code == reason_code for c in base_res.claims):
        return base_res
    extra_claim = ClaimClassification(
        excerpt=_short_phrase(explanation, 110),
        status=target_status,
        reason_code=reason_code,
        explanation=explanation,
    )
    extra_omission = OmissionItem(
        category=omission_category,
        title=omission_title,
        detail=explanation,
        severity=severity,
    )
    new_claims = [extra_claim, *base_res.claims]
    new_omissions = [extra_omission, *base_res.omissions]
    new_obs_count = sum(1 for c in new_claims if c.status == "OBSTRUCTED")
    wf = base_res.wen_frame
    new_wf = WenMirrorFrame(
        ding=f"[{base_res.proof_status}] {omission_title}",
        jing=wf.jing,
        lue=" / ".join(o.title for o in new_omissions[:3]),
        que=f"[{target_status}:{reason_code}] {_short_phrase(extra_claim.excerpt, 58)}",
        tan=tan_prompt,
        shoujie=wf.shoujie,
        surface_inner_alignment=SURFACE_INNER_SPLIT,
    )
    return replace(
        base_res,
        overall_status=target_status,
        claims=new_claims,
        omissions=new_omissions,
        obstructed_count=new_obs_count,
        wen_frame=new_wf,
        overall_certification=CERTIFICATION_FIREWALL,
        normative_stance=NORMATIVE_FIREWALL,
    )


def audit_claim_with_typed_receipt(
    claim: str,
    evidence: str | dict[str, Any] | list[str] | tuple[str, ...] | None = None,
    sorry_count: int | None = None,
    line_count: int | None = None,
    independent_checker: str | bool | dict[str, Any] | None = None,
    physical_scope: str | dict[str, Any] | None = None,
    mode: str = "compact",
    *,
    receipt_kind: str | ReceiptKind | None = None,
    second_checker_receipt: dict[str, Any] | None = None,
    statement_review_receipt: StatementReviewReceipt | dict[str, Any] | None = None,
    expected_statement_sha256: str | None = None,
    wen_surface_bundle_sha256: str | None = None,
    expected_target: str | None = None,
    repo_root: Path | None = None,
    require_zero_axioms: bool = False,
) -> TypedReceiptAuditResult:
    """Orthogonal two-axis audit separating proof-object checking from prose-vs-statement fidelity.

    - Even when `nanoda_bin` verifies a proof object (`proof_object_status == "DUAL_KERNEL_VERIFIED"`),
      theorem claims default to `statement_fidelity_status == "UNREVIEWED_PROSE_VS_STATEMENT"`,
      `statement_fidelity_checked == False`, and `overall_status == "OPEN_LOCUS"` with reason
      `STATEMENT_PROSE_FIDELITY_UNREVIEWED`.
    - Only an explicit, valid `StatementReviewReceipt` with `verdict == "MATCH"` promotes
      statement fidelity to `REVIEWED_PROSE_MATCH` (allowing `GROUNDED` when proof object and
      physical scope also pass).
    - An `"OVERCLAIM"` or tampered/invalid `StatementReviewReceipt` fails closed to `OBSTRUCTED`.
    - Non-theorem deterministic replays (`R2-BEN-09`, `R2-BEN-19`) classify as
      `NON_THEOREM_DETERMINISTIC_REPLAY` with `statement_fidelity_status == "NOT_APPLICABLE_NON_THEOREM"`
      and pass cleanly as `GROUNDED` when bounded and deterministic.
    """
    from mirror.legacy.mirror_core import audit_ai_claim  # noqa: PLC0415

    wen_bundle_sha: str | None = None
    if wen_surface_bundle_sha256 is not None:
        if not isinstance(wen_surface_bundle_sha256, str) or not _is_sha256_hex(
            wen_surface_bundle_sha256.strip()
        ):
            raise ValueError(
                "wen_surface_bundle_sha256 must be a 64-character lowercase hex SHA-256 or None"
            )
        wen_bundle_sha = wen_surface_bundle_sha256.strip()

    kind = classify_receipt_kind(
        claim=claim,
        evidence=evidence,
        receipt_kind=receipt_kind,
        independent_checker=independent_checker,
        second_checker_receipt=second_checker_receipt,
    )
    reasons: list[str] = []

    review_valid: bool | None = None
    review_err: str | None = None
    review_note = ""
    review_norm: StatementReviewReceipt | None = None
    if statement_review_receipt is not None:
        review_valid, review_err, review_note, review_norm = verify_statement_review_receipt(
            statement_review_receipt,
            expected_statement_sha256=expected_statement_sha256,
            expected_target_declaration=expected_target,
            claim_text=claim,
        )

    sc_ver: SecondCheckerVerification | None = None
    if kind == ReceiptKind.LEAN_DUAL_KERNEL_RECEIPT:
        receipt_obj = _extract_structured_receipt(independent_checker, evidence, second_checker_receipt)
        if receipt_obj is not None:
            sc_ver = verify_second_checker_receipt(
                receipt_obj,
                repo_root=repo_root,
                expected_target=expected_target,
                require_zero_axioms=require_zero_axioms,
            )
        base_res = audit_claim_with_second_checker(
            claim=claim,
            evidence=evidence,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=independent_checker,
            physical_scope=physical_scope,
            mode=mode,
            second_checker_receipt=second_checker_receipt,
            repo_root=repo_root,
            expected_target=expected_target,
            require_zero_axioms=require_zero_axioms,
        )
        if sc_ver is not None and sc_ver.valid:
            proof_status = PROOF_OBJECT_DUAL_KERNEL_VERIFIED
            # Optional import-closure metadata does not change which declaration
            # and sentence the review must cover. Legacy proofs need this check too.
            if review_valid and review_norm:
                issue = current_review_issue(
                    repo_root, sc_ver.source_path, sc_ver.declarations,
                    review_norm.target_declaration, review_norm.formal_statement_sha256,
                    claim_text=claim, claim_sha=review_norm.claim_sha256,
                )
                if issue:
                    review_valid = False
                    review_err, review_note = issue
        elif sc_ver is not None and sc_ver.error_code == "NON_INDEPENDENT_CHECKER":
            proof_status = PROOF_OBJECT_SINGLE_KERNEL_ONLY
        elif sc_ver is not None and (sc_ver.tampered or sc_ver.error_code in _HARD_TAMPER_OR_REFUTE_CODES):
            proof_status = PROOF_OBJECT_TAMPERED_OR_REFUTED
            reasons.append(f"SECOND_CHECKER_RECEIPT_INVALID:{sc_ver.error_code}")
        else:
            proof_status = PROOF_OBJECT_UNVERIFIED
            if sc_ver is not None:
                reasons.append(f"SECOND_CHECKER_RECEIPT_UNVERIFIED:{sc_ver.error_code}")
    elif kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        clean_claim = _NON_THEOREM_WASM_REF_RE.sub(
            "binary", _NON_THEOREM_LEAN_REF_RE.sub("doc", claim)
        )
        clean_ev = _sanitize_non_theorem_wasm_refs(_sanitize_non_theorem_lean_refs(evidence))
        base_res = audit_ai_claim(
            claim=clean_claim,
            evidence=clean_ev,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker="none",
            physical_scope=physical_scope,
            mode=mode,
        )
        if base_res.overall_status == "GROUNDED":
            proof_status = PROOF_OBJECT_NON_THEOREM_REPLAY_OK
        elif base_res.overall_status == "OBSTRUCTED":
            proof_status = PROOF_OBJECT_TAMPERED_OR_REFUTED
        else:
            proof_status = PROOF_OBJECT_UNVERIFIED
    elif kind == ReceiptKind.LEAN_SINGLE_KERNEL_BUILD:
        base_res = audit_claim_with_second_checker(
            claim=claim,
            evidence=evidence,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=independent_checker,
            physical_scope=physical_scope,
            mode=mode,
            second_checker_receipt=second_checker_receipt,
            repo_root=repo_root,
            expected_target=expected_target,
            require_zero_axioms=require_zero_axioms,
        )
        proof_status = (
            PROOF_OBJECT_TAMPERED_OR_REFUTED
            if base_res.overall_status == "OBSTRUCTED"
            else PROOF_OBJECT_SINGLE_KERNEL_ONLY
        )
        reasons.append("SINGLE_KERNEL_TRUST_BOUNDARY")
    else:
        base_res = audit_claim_with_second_checker(
            claim=claim,
            evidence=evidence,
            sorry_count=sorry_count,
            line_count=line_count,
            independent_checker=independent_checker,
            physical_scope=physical_scope,
            mode=mode,
            second_checker_receipt=second_checker_receipt,
            repo_root=repo_root,
            expected_target=expected_target,
            require_zero_axioms=require_zero_axioms,
        )
        proof_status = (
            PROOF_OBJECT_TAMPERED_OR_REFUTED
            if base_res.overall_status == "OBSTRUCTED"
            else PROOF_OBJECT_UNVERIFIED
        )
        reasons.append("UNVERIFIED_OR_SELF_REPORT")

    # Orthogonal statement-prose fidelity axis
    review_verdict: str | None = None
    stmt_sha: str | None = None
    if statement_review_receipt is not None:
        if not review_valid or review_norm is None:
            fidelity_status = STATEMENT_FIDELITY_UNREVIEWED
            fidelity_checked = False
            reasons.append(f"STATEMENT_REVIEW_RECEIPT_INVALID:{review_err}")
            base_res = _reconcile_base_audit(
                base_res,
                target_status="OBSTRUCTED",
                reason_code="STATEMENT_REVIEW_RECEIPT_INVALID",
                explanation=f"Invalid StatementReviewReceipt ({review_err}): {review_note}",
                omission_title=f"Statement review receipt rejected ({review_err})",
                omission_category="statement_fidelity",
                tan_prompt="Provide a valid, untampered StatementReviewReceipt binding the exact formal_statement_sha256.",
                severity="high",
            )
            overall_status = "OBSTRUCTED"
        else:
            review_verdict = review_norm.verdict
            stmt_sha = review_norm.formal_statement_sha256
            fidelity_checked = True
            if review_verdict == "OVERCLAIM":
                fidelity_status = STATEMENT_FIDELITY_REVIEWED_OVERCLAIM
                reasons.append("STATEMENT_PROSE_OVERCLAIM")
                base_res = _reconcile_base_audit(
                    base_res,
                    target_status="OBSTRUCTED",
                    reason_code="STATEMENT_PROSE_OVERCLAIM",
                    explanation=(
                        f"Statement review ({review_norm.reviewer} via {review_norm.medium}) "
                        f"flagged OVERCLAIM against formal_statement_sha256={stmt_sha[:12]}."
                    ),
                    omission_title="Prose claim overstates Lean formal statement",
                    omission_category="statement_fidelity",
                    tan_prompt="Which premise or quantifier in the Lean statement is dropped by the prose claim?",
                    severity="high",
                )
                overall_status = "OBSTRUCTED"
            elif review_verdict == "AMBIGUOUS":
                fidelity_status = STATEMENT_FIDELITY_UNREVIEWED
                reasons.append("STATEMENT_PROSE_AMBIGUOUS")
                if base_res.overall_status != "OBSTRUCTED":
                    base_res = _reconcile_base_audit(
                        base_res,
                        target_status="OPEN_LOCUS",
                        reason_code="STATEMENT_PROSE_AMBIGUOUS",
                        explanation="Statement review marked prose-vs-statement correspondence AMBIGUOUS.",
                        omission_title="Prose-vs-statement fidelity ambiguous",
                        omission_category="statement_fidelity",
                        tan_prompt="Clarify exact mapping between prose wording and Lean quantifiers.",
                        severity="medium",
                    )
                overall_status = "OBSTRUCTED" if base_res.overall_status == "OBSTRUCTED" else "OPEN_LOCUS"
            else:
                fidelity_status = STATEMENT_FIDELITY_REVIEWED_MATCH
                if proof_status == PROOF_OBJECT_TAMPERED_OR_REFUTED or base_res.overall_status == "OBSTRUCTED":
                    overall_status = "OBSTRUCTED"
                elif (
                    proof_status in (PROOF_OBJECT_DUAL_KERNEL_VERIFIED, PROOF_OBJECT_NON_THEOREM_REPLAY_OK)
                    and base_res.overall_status == "GROUNDED"
                ):
                    overall_status = "GROUNDED"
                else:
                    overall_status = "OPEN_LOCUS"
    elif kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        fidelity_status = STATEMENT_FIDELITY_NOT_APPLICABLE
        fidelity_checked = False
        if proof_status == PROOF_OBJECT_TAMPERED_OR_REFUTED or base_res.overall_status == "OBSTRUCTED":
            overall_status = "OBSTRUCTED"
        elif proof_status == PROOF_OBJECT_NON_THEOREM_REPLAY_OK and base_res.overall_status == "GROUNDED":
            overall_status = "GROUNDED"
        else:
            overall_status = "OPEN_LOCUS"
    else:
        fidelity_status = STATEMENT_FIDELITY_UNREVIEWED
        fidelity_checked = False
        reasons.append("STATEMENT_PROSE_FIDELITY_UNREVIEWED")
        if proof_status == PROOF_OBJECT_TAMPERED_OR_REFUTED or base_res.overall_status == "OBSTRUCTED":
            overall_status = "OBSTRUCTED"
        else:
            overall_status = "OPEN_LOCUS"
            base_res = _reconcile_base_audit(
                base_res,
                target_status="OPEN_LOCUS",
                reason_code="STATEMENT_PROSE_FIDELITY_UNREVIEWED",
                explanation=(
                    "Proof-object checking does not certify prose-vs-Lean-statement fidelity; "
                    "attach a valid StatementReviewReceipt (verdict='MATCH') to close this axis."
                ),
                omission_title="Prose-vs-statement fidelity unreviewed",
                omission_category="statement_fidelity",
                tan_prompt="Does the prose claim match the exact Lean statement hypotheses and quantifiers?",
                severity="medium",
            )

    verdict = OVERALL_STATUS_TO_VERDICT.get(overall_status, "WEI")
    if kind == ReceiptKind.NON_THEOREM_DETERMINISTIC_REPLAY:
        wall_bits = WALL_BIT_YAN
        if proof_status == PROOF_OBJECT_UNVERIFIED:
            wall_bits |= WALL_BIT_WEN
    elif kind == ReceiptKind.UNVERIFIED_OR_SELF_REPORT:
        wall_bits = WALL_BIT_WEN
    else:
        wall_bits = (
            WALL_BIT_LI
            if proof_status in (PROOF_OBJECT_DUAL_KERNEL_VERIFIED, PROOF_OBJECT_SINGLE_KERNEL_ONLY)
            else WALL_BIT_WEN
        )
        if fidelity_status == STATEMENT_FIDELITY_UNREVIEWED:
            wall_bits |= WALL_BIT_WEN
    if base_res.formal_physical_gap.get("detected"):
        wall_bits |= WALL_BIT_YAN
    if (
        base_res.normative_check.get("is_ought_smuggling_detected")
        or base_res.normative_check.get("sovereign_gatekeeping_detected")
    ):
        wall_bits |= WALL_BIT_YUAN

    return TypedReceiptAuditResult(
        receipt_kind=kind.value,
        proof_object_status=proof_status,
        statement_fidelity_status=fidelity_status,
        statement_fidelity_checked=fidelity_checked,
        overall_status=overall_status,
        reasons=tuple(reasons),
        base_audit=base_res,
        second_checker_verification=sc_ver,
        statement_review_verdict=review_verdict,
        statement_review_error_code=review_err,
        formal_statement_sha256=stmt_sha,
        wen_surface_bundle_sha256=wen_bundle_sha,
        verdict=verdict,
        wall_bits=wall_bits,
    )
