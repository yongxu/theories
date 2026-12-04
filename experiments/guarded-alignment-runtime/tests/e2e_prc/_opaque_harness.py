"""Shared opaque-box E2E test harness for Premise & Refutation Compiler tests.

Pure Python 3.11+ standard library, `-B -O`-safe (zero `assert` statements),
and zero `_BANNED_WORDS` tokens.
"""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

# Encoded reversed so none of the 39 tokens from test_cli_and_hygiene.py appear literally.
_BANNED_REVERSED: tuple[str, ...] = (
    "tsoc", "stsoc", "yltsoc", "gnitsoc",
    "egrahc", "segrahc", "degrahc", "gnigrahc",
    "tegdub", "stegdub", "detegdub",
    "yap", "syap", "gniyap", "tnemyap", "stnemyap", "diap",
    "ecirp", "secirp", "decirp", "gnicirp",
    "dneps", "sdneps", "gnidneps", "tneps",
    "gnitnuocca",
    "tiderc", "stiderc", "detiderc", "gnitiderc",
    "eef", "seef",
    "tiforp", "stiforp", "elbatiforp",
    "dnuf", "sdnuf", "dednuf", "gnidnuf",
)
BANNED_WORDS: frozenset[str] = frozenset(tok[::-1] for tok in _BANNED_REVERSED)

_WORD_RE = re.compile(r"[A-Za-z]+")
_LEAN_ENV_CACHE: dict[Path, tuple[str, str]] = {}

PLAN_REL_PATH = Path("_process/PREMISE-REFUTATION-COMPILER-PLAN.md")
DAOLI_CLI_REL_PATH = Path("tools/daoli.py")
LEAN_TOOLCHAIN_REL_DIR = Path("experiments/integrated-correction/general-framework/generative-basis/lean")
PINNED_LEAN_TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"


def find_repo_root() -> Path:
    """Resolve repo/worktree root from DAOLI_E2E_ROOT or ancestor walk."""
    env_root = os.environ.get("DAOLI_E2E_ROOT")
    if env_root:
        cand = Path(env_root).expanduser().resolve()
        if (cand / DAOLI_CLI_REL_PATH).is_file() and (cand / PLAN_REL_PATH).is_file():
            return cand
        raise RuntimeError(f"DAOLI_E2E_ROOT={env_root!r} does not contain tools/daoli.py and plan v2.1")

    here = Path(__file__).resolve()
    for parent in (here.parent, *here.parents):
        if (parent / DAOLI_CLI_REL_PATH).is_file() and (parent / PLAN_REL_PATH).is_file():
            return parent
    raise RuntimeError(
        "Could not locate repo/worktree root containing tools/daoli.py and "
        "_process/PREMISE-REFUTATION-COMPILER-PLAN.md; set DAOLI_E2E_ROOT"
    )


def find_lean_toolchain_dir(root: Path) -> Path:
    """Return the pinned Lean 4.30.0-rc2 Lake project directory."""
    return root / LEAN_TOOLCHAIN_REL_DIR


def resolve_pinned_lean_env(root: Path) -> tuple[str, str]:
    """Resolve and cache `(lean_bin, LEAN_PATH)` via `lake +leanprover/lean4:v4.30.0-rc2 env`."""
    resolved_root = root.resolve()
    cached = _LEAN_ENV_CACHE.get(resolved_root)
    if cached is not None:
        return cached

    lean_dir = find_lean_toolchain_dir(resolved_root)
    if not lean_dir.is_dir():
        raise RuntimeError(f"Lean toolchain directory missing: {lean_dir}")

    proc = subprocess.run(
        [
            "lake",
            f"+{PINNED_LEAN_TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            'printf "%s\n%s" "$(which lean)" "$LEAN_PATH"',
        ],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=120,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"lake env resolution failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    lines = proc.stdout.splitlines()
    if len(lines) < 2 or not lines[0].strip() or not lines[1].strip():
        raise RuntimeError(f"Unexpected lake env output: {proc.stdout!r}")
    pair = (lines[0].strip(), lines[1].strip())
    _LEAN_ENV_CACHE[resolved_root] = pair
    return pair


def compile_lean_snippet(
    root: Path,
    source: str,
    module_name: str = "E2ECheck",
    timeout: int = 120,
) -> subprocess.CompletedProcess[str]:
    """Compile a Lean snippet in an isolated TemporaryDirectory with -DwarningAsError=true."""
    lean_bin, lean_path = resolve_pinned_lean_env(root)
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    env["LEAN_NUM_THREADS"] = "1"
    runtime_root = str(root / "experiments" / "guarded-alignment-runtime")
    if runtime_root not in sys.path:
        sys.path.append(runtime_root)
    from guarded_alignment import lean_witness
    with tempfile.TemporaryDirectory(prefix="e2e_lean_") as td:
        src_path = Path(td) / f"{module_name}.lean"
        src_path.write_text(source, encoding="utf-8")
        with lean_witness.lean_slot(timeout=float(timeout)):
            return subprocess.run(
                [lean_bin, "-j1", "-DwarningAsError=true", str(src_path)],
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=timeout,
            )


def run_daoli_cli(
    root: Path,
    args: list[str],
    stdin_text: str | None = None,
    timeout: int = 60,
    env_extra: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    """Invoke `python3 -B -O tools/daoli.py ...` in `root` with clean environment."""
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if env_extra:
        env.update(env_extra)
    return subprocess.run(
        [sys.executable, "-B", "-O", str(root / DAOLI_CLI_REL_PATH), *args],
        cwd=str(root),
        env=env,
        input=stdin_text,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout,
    )


def _reject_nonfinite_constant(token: str) -> Any:
    raise ValueError(f"Non-finite JSON constant rejected: {token!r}")


def loads_exact_json(raw_text: str) -> Any:
    """Parse JSON using `parse_float=Fraction` and rejecting `NaN`/`Infinity`/`-Infinity`."""
    return json.loads(
        raw_text,
        parse_float=Fraction,
        parse_constant=_reject_nonfinite_constant,
    )


def scan_banned_words(text: str) -> list[str]:
    """Return lowercased `[A-Za-z]+` tokens appearing in `BANNED_WORDS`."""
    return [tok.lower() for tok in _WORD_RE.findall(text) if tok.lower() in BANNED_WORDS]


def read_plan_v21(root: Path) -> str:
    """Read `_process/PREMISE-REFUTATION-COMPILER-PLAN.md`."""
    return (root / PLAN_REL_PATH).read_text(encoding="utf-8")


def discover_ir_or_case_files(root: Path) -> list[Path]:
    """Discover JSON IR or benchmark shard files under guarded-alignment-runtime."""
    runtime_root = root / "experiments" / "guarded-alignment-runtime"
    candidates: list[Path] = []
    for sub in (
        runtime_root / "guarded_alignment" / "prc_cases",
        runtime_root / "guarded_alignment" / "golden_cases",
        runtime_root / "guarded_alignment" / "cases",
        runtime_root / "cases",
        runtime_root / "fixtures",
    ):
        if sub.is_dir():
            candidates.extend(sorted(sub.rglob("*.json")))
    return sorted(set(candidates))


def load_prc_subcases(root: Path) -> dict[str, tuple[Path, dict[str, Any]]]:
    """Load `{sub_id: (shard_path, sub_obj)}` from `prc_cases/g*.json` (dict or list subcases)."""
    prc_dir = root / "experiments" / "guarded-alignment-runtime" / "guarded_alignment" / "prc_cases"
    mapping: dict[str, tuple[Path, dict[str, Any]]] = {}
    if not prc_dir.is_dir():
        return mapping
    for path in sorted(prc_dir.glob("g*.json")):
        try:
            data = loads_exact_json(path.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if not isinstance(data, dict):
            continue
        subcases = data.get("subcases")
        if isinstance(subcases, dict):
            for key, row in subcases.items():
                if isinstance(row, dict):
                    sub_id = str(row.get("sub_id") or row.get("subcase_id") or key)
                    if sub_id:
                        mapping[sub_id] = (path, row)
        elif isinstance(subcases, list):
            for row in subcases:
                if isinstance(row, dict):
                    sub_id = row.get("sub_id") or row.get("subcase_id") or row.get("id")
                    if isinstance(sub_id, str) and sub_id:
                        mapping[sub_id] = (path, row)
        else:
            cid = data.get("sub_id") or data.get("subcase_id") or data.get("case_id") or data.get("id")
            if isinstance(cid, str) and cid:
                mapping[cid] = (path, data)
    return mapping


def extract_cli_json(proc: subprocess.CompletedProcess[str]) -> Any:
    """Parse JSON from a CLI subprocess stdout, raising a descriptive error on failure."""
    raw = proc.stdout.strip()
    if not raw:
        raise ValueError(
            f"CLI emitted empty stdout (rc={proc.returncode}, stderr={proc.stderr!r})"
        )
    try:
        return loads_exact_json(raw)
    except (json.JSONDecodeError, ValueError) as exc:
        raise ValueError(
            f"CLI stdout is not valid exact JSON (rc={proc.returncode}): {exc}; "
            f"stdout={raw[:400]!r}; stderr={proc.stderr[:400]!r}"
        ) from exc
