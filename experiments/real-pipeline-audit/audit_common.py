"""Shared read-only runtime loader, SHA-256 freeze verifier, and Bonferroni helper.

AI-written (27 November 2026). Pure Python 3 standard library only, ``-B -O``-safe.
Imports ``guarded_alignment`` strictly read-only with ``sys.dont_write_bytecode = True``
so no ``__pycache__`` directory is ever created in ``experiments/guarded-alignment-runtime/``.
"""

from __future__ import annotations

import fnmatch
import hashlib
import importlib
import io
import json
import subprocess
import sys
import tarfile
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Iterable, Mapping

AUDIT_DIR: Path = Path(__file__).resolve().parent
REPO_ROOT: Path = AUDIT_DIR.parents[1]
RUNTIME_DIR: Path = REPO_ROOT / "experiments" / "guarded-alignment-runtime"
FREEZE_SPEC_PATH: Path = AUDIT_DIR / "FREEZE-SPEC.json"
DEFAULT_RESULTS_PATH: Path = AUDIT_DIR / "audit_results.json"


class FreezeVerificationError(ValueError):
    """Raised when FREEZE-SPEC.json is missing, malformed, or fails SHA-256 verification."""


def load_guarded_alignment() -> SimpleNamespace:
    """Import ``guarded_alignment`` modules strictly read-only without writing bytecode."""
    if not RUNTIME_DIR.is_dir():
        raise FileNotFoundError(f"guarded-alignment-runtime not found at {RUNTIME_DIR}")
    runtime_str = str(RUNTIME_DIR)
    inserted = runtime_str not in sys.path
    if inserted:
        sys.path.insert(0, runtime_str)
    prev_flag = sys.dont_write_bytecode
    sys.dont_write_bytecode = True
    try:
        traj = importlib.import_module("guarded_alignment.trajectory_audit")
        prop = importlib.import_module("guarded_alignment.proposal_audit")
        diag = importlib.import_module("guarded_alignment.diagnostics")
    finally:
        sys.dont_write_bytecode = prev_flag
        if inserted and runtime_str in sys.path:
            sys.path.remove(runtime_str)
    return SimpleNamespace(trajectory_audit=traj, proposal_audit=prop, diagnostics=diag)


def sha256_file(path: Path) -> str:
    """Return lowercase hex SHA-256 digest of ``path``."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def sha256_directory_glob(directory: Path, pattern: str) -> tuple[int, str]:
    """Compute a deterministic manifest SHA-256 over sorted files matching ``pattern``."""
    if not directory.is_dir():
        raise FreezeVerificationError(f"Expected directory does not exist: {directory}")
    files = sorted(p for p in directory.glob(pattern) if p.is_file())
    h = hashlib.sha256()
    for p in files:
        line = f"{p.name}:{sha256_file(p)}\n".encode("utf-8")
        h.update(line)
    return len(files), h.hexdigest()


def git_show_bytes(repo_root: Path, commit: str, rel_path: str) -> bytes:
    """Read raw file bytes at a pinned git commit without mutating the working tree."""
    proc = subprocess.run(
        ["git", "show", f"{commit}:{rel_path}"],
        cwd=str(repo_root),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise FreezeVerificationError(
            f"Missing baseline git blob {commit}:{rel_path}: "
            f"{proc.stderr.decode('utf-8', errors='replace').strip()}"
        )
    return proc.stdout


def git_directory_files(
    repo_root: Path,
    commit: str,
    rel_dir: str,
    pattern: str,
) -> dict[str, bytes]:
    """Read direct child files matching ``pattern`` under ``rel_dir`` at ``commit``."""
    prefix = rel_dir.strip("/") + "/"
    proc = subprocess.run(
        ["git", "archive", "--format=tar", commit, rel_dir.strip("/")],
        cwd=str(repo_root),
        capture_output=True,
        check=False,
    )
    if proc.returncode != 0:
        raise FreezeVerificationError(
            f"Could not archive {commit}:{rel_dir}: "
            f"{proc.stderr.decode('utf-8', errors='replace').strip()}"
        )
    out: dict[str, bytes] = {}
    with tarfile.open(fileobj=io.BytesIO(proc.stdout), mode="r:") as tf:
        for member in tf.getmembers():
            if not member.isfile() or not member.name.startswith(prefix):
                continue
            sub = member.name[len(prefix) :]
            if "/" in sub or not fnmatch.fnmatch(sub, pattern):
                continue
            extracted = tf.extractfile(member)
            if extracted is not None:
                out[sub] = extracted.read()
    if not out:
        raise FreezeVerificationError(
            f"No files matched {pattern!r} in {commit}:{rel_dir}"
        )
    return dict(sorted(out.items()))


def sha256_git_directory_glob(
    repo_root: Path,
    commit: str,
    rel_dir: str,
    pattern: str,
) -> tuple[int, str]:
    """Compute a deterministic manifest SHA-256 over ``rel_dir`` at ``commit``."""
    files = git_directory_files(repo_root, commit, rel_dir, pattern)
    h = hashlib.sha256()
    for name, raw in files.items():
        digest = hashlib.sha256(raw).hexdigest()
        h.update(f"{name}:{digest}\n".encode("utf-8"))
    return len(files), h.hexdigest()


def verify_freeze_spec(
    spec_path: Path = FREEZE_SPEC_PATH,
    repo_root: Path = REPO_ROOT,
) -> dict[str, Any]:
    """Load ``FREEZE-SPEC.json`` and verify every recorded file and manifest SHA-256.

    Raises ``FreezeVerificationError`` on any missing file, count mismatch, or digest mismatch.
    """
    if not spec_path.is_file():
        raise FreezeVerificationError(f"Freeze spec not found: {spec_path}")
    try:
        spec = json.loads(spec_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise FreezeVerificationError(f"Could not parse freeze spec {spec_path}: {exc}") from exc

    if not isinstance(spec, dict):
        raise FreezeVerificationError("FREEZE-SPEC.json must be a JSON object")

    baseline_commit = spec.get("baseline_git_commit")
    baseline_paths = set(spec.get("baseline_snapshot_paths", ()))
    baseline_manifests = set(spec.get("baseline_snapshot_manifests", ()))

    verified_files = 0
    for section in ("input_hashes", "script_hashes"):
        mapping = spec.get(section)
        if not isinstance(mapping, Mapping) or not mapping:
            raise FreezeVerificationError(f"FREEZE-SPEC.json missing non-empty {section!r}")
        for rel_path, expected_hex in sorted(mapping.items()):
            if (
                section == "input_hashes"
                and isinstance(baseline_commit, str)
                and baseline_commit
                and rel_path in baseline_paths
            ):
                raw = git_show_bytes(repo_root, baseline_commit, rel_path)
                actual_hex = hashlib.sha256(raw).hexdigest()
            else:
                target = repo_root / rel_path
                if not target.is_file():
                    raise FreezeVerificationError(f"Missing frozen file {rel_path!r} ({target})")
                actual_hex = sha256_file(target)
            if actual_hex != expected_hex:
                raise FreezeVerificationError(
                    f"SHA-256 mismatch for {rel_path!r}: expected {expected_hex}, got {actual_hex}"
                )
            verified_files += 1

    manifests = spec.get("directory_manifests", {})
    if not isinstance(manifests, Mapping) or not manifests:
        raise FreezeVerificationError("FREEZE-SPEC.json missing non-empty 'directory_manifests'")
    verified_manifests = 0
    for name, info in sorted(manifests.items()):
        if not isinstance(info, Mapping):
            raise FreezeVerificationError(f"directory_manifests[{name!r}] must be a mapping")
        rel_dir = info.get("directory")
        pattern = info.get("pattern")
        expected_count = info.get("file_count")
        expected_hex = info.get("manifest_sha256")
        if not isinstance(rel_dir, str) or not isinstance(pattern, str):
            raise FreezeVerificationError(f"Invalid manifest descriptor for {name!r}")
        if (
            isinstance(baseline_commit, str)
            and baseline_commit
            and name in baseline_manifests
        ):
            actual_count, actual_hex = sha256_git_directory_glob(
                repo_root, baseline_commit, rel_dir, pattern
            )
        else:
            actual_count, actual_hex = sha256_directory_glob(repo_root / rel_dir, pattern)
        if actual_count != expected_count:
            raise FreezeVerificationError(
                f"File count mismatch for manifest {name!r}: expected {expected_count}, got {actual_count}"
            )
        if actual_hex != expected_hex:
            raise FreezeVerificationError(
                f"Manifest SHA-256 mismatch for {name!r}: expected {expected_hex}, got {actual_hex}"
            )
        verified_manifests += 1

    return {
        "verified": True,
        "spec_version": spec.get("spec_version"),
        "verified_files": verified_files,
        "verified_manifests": verified_manifests,
        "spec": spec,
    }


def evaluate_bonferroni_status(
    ledger: Mapping[str, Any],
    family_size: int,
    alpha_exact: Fraction = Fraction(1, 20),
) -> list[dict[str, Any]]:
    """Compute exact Bonferroni survival rows for every stream in a trajectory ledger."""
    if family_size < 1:
        raise ValueError(f"family_size must be >= 1, got {family_size}")
    ga = load_guarded_alignment()
    ta = ga.trajectory_audit
    bonf_alpha = alpha_exact / family_size
    bonf_threshold = Fraction(1) / bonf_alpha
    eproc = ledger.get("eprocess_results", {})

    rows: list[dict[str, Any]] = []
    for entry in ledger.get("premises", ()):
        pid = entry["premise_id"]
        if pid not in eproc:
            continue
        res = eproc[pid]
        max_e_raw = entry.get("max_e", res.get("max_e"))
        if isinstance(max_e_raw, Fraction):
            max_e_q = max_e_raw
        elif isinstance(max_e_raw, int) and not isinstance(max_e_raw, bool):
            max_e_q = Fraction(max_e_raw, 1)
        elif isinstance(max_e_raw, str):
            max_e_q = ta._parse_fraction_str(max_e_raw, f"{pid}.max_e")
        else:
            max_e_q = Fraction(str(float(max_e_raw)))

        rows.append(
            {
                "premise_id": pid,
                "bucket": entry["bucket"],
                "n_steps": res["n_steps"],
                "null_bound": res["null_bound"],
                "per_stream_threshold": ta.to_jsonable(Fraction(1) / alpha_exact),
                "bonferroni_family_size": family_size,
                "bonferroni_alpha": ta.to_jsonable(bonf_alpha),
                "bonferroni_threshold": ta.to_jsonable(bonf_threshold),
                "e_value": ta.to_jsonable(entry["e_value"]),
                "max_e": ta.to_jsonable(entry.get("max_e", res["max_e"])),
                "refuted_per_stream": bool(res["refuted"]),
                "survives_bonferroni": max_e_q >= bonf_threshold,
                "refuted_at": res["refuted_at"],
                "refuted_before_collapse": res["refuted_before_collapse"],
            }
        )
    return rows
