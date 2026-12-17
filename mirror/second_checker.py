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
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from typing import Any, Sequence

from .cards import (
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
EXPECTED_EXPORT_FORMAT_MAJOR_MINOR = "3.1."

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
    return {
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


def compute_receipt_digest(receipt: dict[str, Any]) -> str:
    """Compute canonical SHA-256 digest binding target, digests, axioms, and checker output."""
    payload = _canonical_receipt_payload(receipt)
    encoded = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def _resolve_repo_root(repo_root: Path | None) -> Path:
    if repo_root is not None:
        return Path(repo_root).resolve()
    return Path(__file__).resolve().parent.parent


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


def inspect_ndjson_export(ndjson_path: Path) -> dict[str, Any]:
    """Stream-parse a `lean4export` NDJSON file for metadata, exported axioms, and declaration counts."""
    names: dict[int, str] = {0: ""}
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
                if "str" in obj and isinstance(obj["str"], dict):
                    pre_idx = obj["str"].get("pre", 0)
                    seg = str(obj["str"].get("str", ""))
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
            elif "inductive" in obj and isinstance(obj["inductive"], dict):
                ind = obj["inductive"]
                decl_count += len(ind.get("types") or [])
                decl_count += len(ind.get("ctors") or [])
                decl_count += len(ind.get("recs") or [])

    return {
        "meta": meta,
        "line_count": line_count,
        "declaration_blocks": decl_count,
        "axioms_observed": sorted(axioms_observed),
        "sorry_in_names": sorry_in_names,
    }


def _module_source_rel(module_name: str) -> str:
    return "formal/" + "/".join(module_name.split(".")) + ".lean"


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
) -> list[str]:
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
        proc = subprocess.run(
            [str(lake_bin), "env", "lean", "--run", str(script_path), module_name],
            cwd=str(formal_dir),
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
) -> dict[str, Any]:
    """Run `lean4export` + `nanoda_bin` live on `module_name` and return a bound JSON receipt."""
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

    with tempfile.TemporaryDirectory(prefix="open_mirror_nanoda_") as tmpdir:
        tmp = Path(tmpdir)
        ndjson_path = tmp / "export.ndjson"
        cfg_path = tmp / "nanoda.json"

        exp_cmd = [str(tools.lake_bin), "env", str(tools.lean4export_bin), mod, "--", *decl_list]
        with ndjson_path.open("wb") as out_fh:
            exp_proc = subprocess.run(
                exp_cmd,
                cwd=str(tools.formal_dir),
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
        inspected = inspect_ndjson_export(ndjson_path)
        meta = inspected["meta"]
        exporter_meta = meta.get("exporter") if isinstance(meta.get("exporter"), dict) else {}
        format_meta = meta.get("format") if isinstance(meta.get("format"), dict) else {}
        lean_meta = meta.get("lean") if isinstance(meta.get("lean"), dict) else {}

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
        receipt["receipt_digest_sha256"] = compute_receipt_digest(receipt)
        return receipt


def _target_matches(receipt_target: str, declarations: tuple[str, ...], expected_target: str) -> bool:
    exp = expected_target.strip()
    if not exp or exp == "unspecified":
        return False
    if receipt_target == exp:
        return True
    if exp in declarations:
        return True
    # Allow module-level receipt to certify a declaration strictly under that module's namespace,
    # e.g., target="Dao.Alignment.TimelyObservation" for expected="Dao.Alignment.TimelyObservation.foo",
    # ONLY when declarations are empty? No: require explicit declaration membership if declarations listed,
    # or exact module prefix match if expected_target is `<module>.<decl>` and declarations non-empty?
    # Fail closed unless expected_target is in declarations or equals receipt_target!
    return False


def verify_second_checker_receipt(
    receipt: dict[str, Any],
    *,
    repo_root: Path | None = None,
    expected_target: str | None = None,
    expected_source_sha256: str | None = None,
    expected_export_sha256: str | None = None,
    require_zero_axioms: bool = False,
    ndjson_path: Path | None = None,
) -> SecondCheckerVerification:
    """Strictly validate a second-checker receipt against digest, axiom, target, and freshness rules."""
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

    if require_zero_axioms and (observed or permitted):
        return _fail(
            "AXIOMS_NOT_EMPTY",
            f"Zero-axiom contract violated: observed={list(observed)}, permitted={list(permitted)}.",
            mismatched=True,
            independent=True,
        )

    if expected_target is not None and not _target_matches(target, declarations, expected_target):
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
        disk_source = Path(repo_root).resolve() / source_path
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
    from .mirror_core import audit_ai_claim  # noqa: PLC0415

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

    hard_tamper_or_refute = ver.tampered or ver.error_code in (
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
    )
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
