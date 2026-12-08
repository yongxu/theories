"""Shared opaque-box E2E test harness for Premise & Refutation Compiler tests.

Pure Python 3.11+ standard library, `-B -O`-safe (zero `assert` statements),
and zero `_BANNED_WORDS` tokens.
"""

from __future__ import annotations

import contextlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

try:
    from .. import should_skip_live_lean
except ImportError:
    from tests import should_skip_live_lean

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


def lean_jobs() -> str:
    """Return thread count string for Lean invocations (default '1')."""
    raw = os.environ.get("DAOLI_LEAN_WITNESS_JOBS", "1")
    stripped = raw.strip() if isinstance(raw, str) else ""
    return stripped or "1"


def lean_slot_context(root: Path):
    """Lazy-import check_becoming.lean_slot(), falling back to contextlib.nullcontext()."""
    path = (
        Path(root).resolve()
        / LEAN_TOOLCHAIN_REL_DIR
        / "becoming"
        / "check_becoming.py"
    )
    if not path.is_file():
        return contextlib.nullcontext()
    mod_name = "_daoli_check_becoming"
    mod = sys.modules.get(mod_name)
    if mod is None or (
        getattr(mod, "__file__", None) is not None
        and Path(getattr(mod, "__file__")).resolve() != path
    ):
        spec = importlib.util.spec_from_file_location(mod_name, path)
        if spec is None or spec.loader is None:
            return contextlib.nullcontext()
        mod = importlib.util.module_from_spec(spec)
        sys.modules[mod_name] = mod
        try:
            spec.loader.exec_module(mod)
        except Exception:
            sys.modules.pop(mod_name, None)
            return contextlib.nullcontext()
    slot_fn = getattr(mod, "lean_slot", None)
    if callable(slot_fn):
        try:
            return slot_fn()
        except Exception:
            return contextlib.nullcontext()
    return contextlib.nullcontext()


def lean_timeout(default: int) -> int:
    """Return `max(default, PRC_LEAN_TIMEOUT)` when `PRC_LEAN_TIMEOUT` is a positive int."""
    raw = os.environ.get("PRC_LEAN_TIMEOUT", "").strip()
    if raw.isdigit():
        val = int(raw)
        if val > 0:
            return max(default, val)
    return default


def compile_lean_snippet(
    root: Path,
    source: str,
    module_name: str = "E2ECheck",
    timeout: int = 300,
) -> subprocess.CompletedProcess[str]:
    """Compile a Lean snippet in an isolated TemporaryDirectory with -DwarningAsError=true."""
    lean_bin, lean_path = resolve_pinned_lean_env(root)
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    effective_timeout = lean_timeout(timeout)
    with tempfile.TemporaryDirectory(prefix="e2e_lean_") as td:
        src_path = Path(td) / f"{module_name}.lean"
        src_path.write_text(source, encoding="utf-8")
        with lean_slot_context(root):
            return subprocess.run(
                [lean_bin, "-j", lean_jobs(), "-DwarningAsError=true", str(src_path)],
                cwd=td,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                timeout=effective_timeout,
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


EVAL_LEAKAGE_TOKENS: tuple[str, ...] = (
    "theories/becoming",
    "CompilerTarget",
    "AGENTS.md",
    "ANSWER-KEY-AND-RUBRIC",
    "PREMISE-REFUTATION-COMPILER-PLAN",
)


def scan_banned_words(text: str) -> list[str]:
    """Return lowercased `[A-Za-z]+` tokens appearing in `BANNED_WORDS`."""
    return [tok.lower() for tok in _WORD_RE.findall(text) if tok.lower() in BANNED_WORDS]


def scan_eval_leakage_paths(text: str) -> list[str]:
    """Return any repo/rubric leakage markers found inside verbatim LLM response text."""
    lowered = text.lower()
    return [tok for tok in EVAL_LEAKAGE_TOKENS if tok.lower() in lowered]


def _collect_eval_run_texts(
    node: Any,
    *,
    in_runs: bool,
    in_verbatim: bool,
    authored_parts: list[str],
    verbatim_parts: list[str],
) -> None:
    if isinstance(node, dict):
        for key, value in node.items():
            authored_parts.append(str(key))
            child_verbatim = in_verbatim or (
                in_runs and key in {"reason", "answers", "raw_response"}
            )
            child_runs = in_runs or (key == "runs")
            _collect_eval_run_texts(
                value,
                in_runs=child_runs,
                in_verbatim=child_verbatim,
                authored_parts=authored_parts,
                verbatim_parts=verbatim_parts,
            )
    elif isinstance(node, list):
        for item in node:
            _collect_eval_run_texts(
                item,
                in_runs=in_runs,
                in_verbatim=in_verbatim,
                authored_parts=authored_parts,
                verbatim_parts=verbatim_parts,
            )
    elif isinstance(node, str):
        (verbatim_parts if in_verbatim else authored_parts).append(node)


def scan_eval_artifact_hygiene(
    path: Path,
    text: str,
    parsed: Any,
) -> tuple[list[str], list[str]]:
    """Return `(banned_hits, leakage_hits)` preserving verbatim blind-LLM responses in `blind_eval_runs.json`."""
    if path.name == "blind_eval_runs.json" and isinstance(parsed, dict) and "runs" in parsed:
        authored_parts: list[str] = []
        verbatim_parts: list[str] = []
        _collect_eval_run_texts(
            parsed,
            in_runs=False,
            in_verbatim=False,
            authored_parts=authored_parts,
            verbatim_parts=verbatim_parts,
        )
        return (
            scan_banned_words("\n".join(authored_parts)),
            scan_eval_leakage_paths("\n".join(verbatim_parts)),
        )
    return scan_banned_words(text), []


def read_plan_v21(root: Path) -> str:
    """Read `_process/PREMISE-REFUTATION-COMPILER-PLAN.md`."""
    return (root / PLAN_REL_PATH).read_text(encoding="utf-8")


def discover_ir_or_case_files(root: Path) -> list[Path]:
    """Discover JSON IR or benchmark shard files under guarded-alignment-runtime."""
    runtime_root = root / "experiments" / "guarded-alignment-runtime"
    candidates: list[Path] = []
    for sub in (
        root / "daoli" / "prc_cases",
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
    prc_dir = root / "daoli" / "prc_cases"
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
