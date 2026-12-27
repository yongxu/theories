"""Check strict zero-axiom Dao modules with nanoda, and write one compact receipt file (v3).

    generate_receipts.py                     check what is missing or out of date, then write
    generate_receipts.py --spine-only        check only active `spine` modules from layers.toml
    generate_receipts.py --shard 1/4 --output part1.json --time-budget-s 540
    generate_receipts.py --merge part1.json part2.json ...
    generate_receipts.py --check             offline: compare the file with the current tree

A run writes after every module, so it can be stopped and started again. It never builds:
a module whose .olean does not match its source is recorded as NOT_BUILT.
This checks proof objects only, not whether prose says what a statement says.

Python 3.11+ standard library only. No floats, no bare `assert` (safe under `python3 -B -O`).
"""

from __future__ import annotations

import argparse
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time
import tomllib
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from formal.scripts.lean_build import checked_dao_env  # noqa: E402
from formal.scripts.lean_source import (  # noqa: E402
    dao_imports,
    reexports,
    scrub_lean_comments_and_strings,
)

# mirror/second_checker.py is hash-locked by real-repo-incidents-v3/FREEZE-SPEC.json: reuse it, never edit it.
from mirror.second_checker import (  # noqa: E402
    EXPECTED_EXPORT_FORMAT_MAJOR_MINOR,
    STANDARD_LEAN_AXIOMS,
    _NANODA_SKIPPED_RE,
    _NANODA_SUCCESS_RE,
    _module_source_rel,
    _probe_nanoda_version,
    find_second_checker_tools,
    inspect_ndjson_export,
    sha256_file,
)

SCHEMA = "open-mirror-nanoda-module-receipts/v3"
SCOPE = "proof objects only; prose versus Lean statement is not reviewed here"
DEFAULT_OUTPUT = Path(__file__).resolve().parent / "strict_module_receipts.json"
RERUN = "python3 -B -O empirical/mirror/nanoda-receipts-v3/generate_receipts.py"
# Checked too when their build is present, with the three standard axioms permitted. Never required.
OPTIONAL_MATHLIB_MODULES: tuple[str, ...] = (
    "Dao.Analysis.Quotients.MorphismTower",
    "Dao.Alignment.Quantitative.NonConcentratedAuditors",
    "Dao.Alignment.Quantitative.SafeguardAuditWalls",
    "Dao.Alignment.Quantitative.VerifierCompositionWalls",
    "Dao.Alignment.Quantitative.LinkedCommitmentWalls",
    "Dao.Analysis.Probability.NoisyHandoffThreshold",
    "Dao.Learning.Neural.BoundedMemorySampleWall",
    "Dao.Analysis.Decision.AdversarialViabilityGames",
    "Dao.Analysis.Decision.OnlineProphetStopping",
    "Dao.Analysis.Geometry.RelaxationIntegralityGap",
    "Dao.Analysis.Geometry.MetricEmbeddingDistortion",
    "Dao.Analysis.Quantum.AmplitudeDampingCapacity",
    "Dao.Learning.Neural.DepthCircuitSeparation",
    "Dao.Alignment.Quantitative.NoisyNonConcentratedAuditors",
)
# Spine modules whose receipt may be out of date for now: module -> date and reason. The expected set
# is the spine list in formal/layers.toml, never the receipts or the tags made from them, so letting
# a receipt lapse takes a line here that a reviewer can see. Remove the line after the recheck.
SPINE_LAPSES: dict[str, str] = {}
BUILD_INPUTS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")

VERIFIED = "VERIFIED"
IMPORT_ONLY = "IMPORT_ONLY"  # a barrel file: nothing of its own to check
FAILED = "FAILED"
TIMEOUT = "TIMEOUT"
NOT_BUILT = "NOT_BUILT"


# ---- What must be checked, read from the current tree -------------------------------------------


def strict_modules(root: Path) -> list[str]:
    """The `0-ax strict #[]` tier, classified as formal/scripts/sync_formal_docs.py does."""
    formal = root / "formal"
    policy = tomllib.loads((formal / "layers.toml").read_text(encoding="utf-8"))["policy"]
    prefixes = tuple(policy["zero_axiom_prefixes"])
    also = set(policy.get("zero_axiom_modules", []))
    out = {
        *policy.get("exclude_zero_axiom", []),
        *policy.get("quarantined_modules", []),
        *policy.get("legacy_inj_eq_exempt", []),
    }
    found = (
        ".".join(p.relative_to(formal).with_suffix("").parts) for p in (formal / "Dao").rglob("*.lean")
    )
    return sorted(
        m for m in found
        if m not in out and (m in also or any(m == p or m.startswith(p + ".") for p in prefixes))
    )


def spine_modules(root: Path) -> list[str]:
    """All active modules explicitly marked `"spine"` in `formal/layers.toml`."""
    policy = tomllib.loads((root / "formal" / "layers.toml").read_text(encoding="utf-8"))["policy"]
    tiers = policy.get("prefix_tiers", {})
    return sorted(m for m, tier in tiers.items() if tier == "spine")


def mathlib_spine_modules(root: Path) -> list[str]:
    """Active `spine` modules outside the strict zero-axiom tier (standard 3 axioms only)."""
    strict = set(strict_modules(root))
    return [m for m in spine_modules(root) if m not in strict]


def permitted_mathlib_modules(root: Path) -> tuple[str, ...]:
    """Optional and active Mathlib spine modules permitted strictly STANDARD_LEAN_AXIOMS."""
    return tuple(sorted({*OPTIONAL_MATHLIB_MODULES, *mathlib_spine_modules(root)}))


class Tree:
    """Hashes and imports of the Dao sources, each file read once."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self.build_inputs = {f"formal/{n}": sha256_file(root / "formal" / n) for n in BUILD_INPUTS}
        self.source = cache(self._source)
        self.strict_set = frozenset(strict_modules(root))
        self.mathlib_allowed = frozenset(permitted_mathlib_modules(root)) - self.strict_set

    def _source(self, module: str) -> tuple[str, tuple[str, ...]]:
        data = (self.root / _module_source_rel(module)).read_bytes()
        return hashlib.sha256(data).hexdigest(), tuple(dao_imports(data.decode("utf-8")))

    def closure(self, module: str) -> list[str]:
        """Same set as lean_source.dao_closure, without reading shared imports again."""
        seen: set[str] = set()
        todo = [module]
        while todo:
            name = todo.pop()
            if name not in seen:
                seen.add(name)
                todo.extend(self.source(name)[1])
        return sorted(seen)

    def binding(self, module: str) -> dict[str, Any]:
        """The module's source and every input it was built from: the same files as
        mirror.second_checker._current_tree_inputs, kept as one hash."""
        closure = self.closure(module)
        inputs = dict(self.build_inputs)
        inputs.update({_module_source_rel(m): self.source(m)[0] for m in closure})
        return {
            "source_sha256": self.source(module)[0],
            "closure_modules": len(closure),
            "closure_sha256": _digest(inputs),
        }


def is_import_only(root: Path, module: str) -> bool:
    text = (root / _module_source_rel(module)).read_text(encoding="utf-8")
    return bool(reexports(scrub_lean_comments_and_strings(text)))


# ---- The receipt file ---------------------------------------------------------------------------


def _digest(value: Any) -> str:
    text = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def make_bundle(root: Path, tools: dict[str, str], entries: dict[str, dict[str, Any]]) -> dict[str, Any]:
    strict = strict_modules(root)
    strict_set = set(strict)
    spine = spine_modules(root)
    mathlib_extra = tuple(m for m in permitted_mathlib_modules(root) if m not in strict_set)
    done = lambda e: e["status"] in (VERIFIED, IMPORT_ONLY)  # noqa: E731
    bundle: dict[str, Any] = {
        "schema": SCHEMA,
        "scope": SCOPE,
        "tools": tools,
        "summary": {
            "strict_modules": len(strict),
            "verified": sum(1 for m in strict if m in entries and entries[m]["status"] == VERIFIED),
            "import_only": sum(1 for m in strict if m in entries and entries[m]["status"] == IMPORT_ONLY),
            "not_verified": [m for m in strict if m in entries and not done(entries[m])],
            "not_run": [m for m in strict if m not in entries],
            "spine_modules": len(spine),
            "spine_verified": sum(1 for m in spine if m in entries and entries[m]["status"] == VERIFIED),
            "spine_import_only": sum(1 for m in spine if m in entries and entries[m]["status"] == IMPORT_ONLY),
            "spine_not_verified": [m for m in spine if m in entries and not done(entries[m])],
            "spine_not_run": [m for m in spine if m not in entries],
        },
        "modules": [entries[m] for m in (*strict, *mathlib_extra) if m in entries],
    }
    bundle["digest_sha256"] = _digest(bundle)
    return bundle


def render(bundle: dict[str, Any]) -> str:
    """Deterministic text with one module per line. It holds no times and no local paths."""
    parts = []
    for key, value in bundle.items():
        if key == "modules":
            rows = ",\n".join("  " + json.dumps(e, ensure_ascii=False) for e in value)
            parts.append(f' "modules": [\n{rows}\n ]' if value else ' "modules": []')
        else:
            parts.append(f" {json.dumps(key)}: {json.dumps(value, ensure_ascii=False)}")
    return "{\n" + ",\n".join(parts) + "\n}\n"


def write_bundle(path: Path, bundle: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(render(bundle), encoding="utf-8")
    os.replace(tmp, path)


def load_bundle(path: Path) -> dict[str, Any]:
    def no_float(token: str) -> None:
        raise ValueError(f"floating-point literal {token}")

    bundle = json.loads(path.read_text(encoding="utf-8"), parse_float=no_float, parse_constant=no_float)
    if not isinstance(bundle, dict) or bundle.get("schema") != SCHEMA:
        raise ValueError(f"{path}: expected schema {SCHEMA}")
    if bundle.get("digest_sha256") != _digest({k: v for k, v in bundle.items() if k != "digest_sha256"}):
        raise ValueError(f"{path}: digest_sha256 does not match the content")
    return bundle


# ---- Offline check ------------------------------------------------------------------------------


def entry_wrong(
    entry: dict[str, Any],
    mathlib_allowed: frozenset[str] = frozenset(OPTIONAL_MATHLIB_MODULES),
    strict_set: frozenset[str] = frozenset(),
) -> str | None:
    """What in the entry itself speaks against the module, whatever the tree looks like now, or None."""
    if entry["status"] == FAILED:
        return f"{FAILED}: {entry.get('note', '')}"
    if entry["status"] != VERIFIED:
        return None
    is_mathlib = entry["module"] in mathlib_allowed and entry["module"] not in strict_set
    allowed = STANDARD_LEAN_AXIOMS if is_mathlib else frozenset()
    extra = sorted(set(entry["axioms"]) - allowed)
    if extra:
        return f"unexpected axioms {extra}"
    said = _NANODA_SUCCESS_RE.search(entry["checker_output"])
    if not said or int(said[1]) != entry["checked_declarations"] or entry["checked_declarations"] <= 0:
        return "the checker's own output does not confirm the recorded count"
    if entry["named_declarations"] <= 0:
        return "no declaration was named"
    return None


_INDEX_ROW_MOD_RE = re.compile(r"\[`(Dao(?:\.[A-Za-z0-9_]+)+)`\]\([^)]+\)")


def index_nanoda_v3_modules(root: Path) -> list[str]:
    """Return sorted Dao module names tagged `nanoda-v3` in formal/INDEX.md."""
    index_path = root / "formal" / "INDEX.md"
    if not index_path.is_file():
        return []
    found: set[str] = set()
    for raw_line in index_path.read_text(encoding="utf-8", errors="replace").splitlines():
        stripped = raw_line.strip()
        if not stripped.startswith("|") or "`nanoda-v3`" not in stripped:
            continue
        cells = [c.strip() for c in stripped.strip("|").split("|")]
        if len(cells) < 2:
            continue
        if "`nanoda-v3`" not in cells[-1]:
            continue
        m = _INDEX_ROW_MOD_RE.search(cells[0])
        if m:
            found.add(m.group(1))
    return sorted(found)


def entry_problem(entry: dict[str, Any], tree: Tree) -> str | None:
    """Why this entry does not vouch for the module as it is now, or None."""
    module = entry["module"]
    if entry["status"] not in (VERIFIED, IMPORT_ONLY):
        return f"{entry['status']}: {entry.get('note', '')}"
    try:
        now = tree.binding(module)
    except OSError as exc:
        return f"source or imported module missing ({exc})"
    if entry.get("source_sha256") != now["source_sha256"]:
        return "its source changed since it was checked"
    if any(entry.get(k) != v for k, v in now.items()):
        return "a file it imports, or the Lean or Lake setup, changed since it was checked"
    if entry["status"] == IMPORT_ONLY:
        return None if is_import_only(tree.root, module) else "recorded as import-only but it is not"
    return entry_wrong(entry, tree.mathlib_allowed, tree.strict_set)


def spine_gaps(root: Path, current: set[str], lapses: dict[str, str]) -> list[str]:
    """Spine modules without a current receipt, and lapses that no longer apply.

    A module that only imports others has no proof of its own for the checker to read.
    """
    spine = spine_modules(root)
    if not spine:
        return ["formal/layers.toml names no spine module, so no receipt is expected"]
    wrong = [f"{m}: listed in SPINE_LAPSES but is not a spine module" for m in sorted(set(lapses) - set(spine))]
    for module in spine:
        try:
            covered = module in current or is_import_only(root, module)
        except OSError as exc:
            wrong.append(f"{module}: spine module without a source file ({exc})")
            continue
        if covered and module in lapses:
            wrong.append(f"{module}: its receipt is current, so remove it from SPINE_LAPSES")
        elif not covered and not lapses.get(module, "").strip():
            wrong.append(f"{module}: spine module without a current receipt (recheck it, or give a reason in SPINE_LAPSES)")
    return wrong


def check_receipts(root: Path, path: Path) -> tuple[list[str], list[str]]:
    """(wrong, open): what speaks against the receipts, and what they do not cover in the current tree.

    `wrong` includes:
      - malformed or tampered entries / digest / summary mismatches
      - when checking the canonical repo receipt file, any module tagged `nanoda-v3` in
        `formal/INDEX.md` that is missing a receipt or whose receipt is stale
      - when checking the canonical file, any spine module of `formal/layers.toml` without a
        current receipt, unless SPINE_LAPSES gives a reason
      - zero verified-and-current modules in the receipt bundle (no silent vacuous PASS).
    """
    try:
        bundle = load_bundle(path)
        entries = {e["module"]: e for e in bundle["modules"]}
        wrong, open_ = [], []
        if len(entries) != len(bundle["modules"]):
            wrong.append("a module has two receipts")
        if bundle["tools"]["lean_toolchain"] != _toolchain(root):
            open_.append("formal/lean-toolchain changed since the receipts were made")
        tree = Tree(root)
        strict = sorted(tree.strict_set)
        open_ += [f"{m}: no receipt" for m in strict if m not in entries]
        known = {*tree.strict_set, *tree.mathlib_allowed}
        rows = make_bundle(root, bundle["tools"], entries)["summary"]
        summary = bundle["summary"]
        raw_not_run = summary.get("not_run")
        if (
            any(
                summary.get(k) != rows[k]
                for k in ("strict_modules", "verified", "import_only", "not_verified")
            )
            or not isinstance(raw_not_run, list)
            or sorted(raw_not_run) != sorted(rows["not_run"])
        ):
            wrong.append("the summary does not match the module lines")
        if "spine_verified" in summary:
            raw_spine_not_run = summary.get("spine_not_run")
            if (
                any(
                    summary.get(k) != rows[k]
                    for k in (
                        "spine_modules",
                        "spine_verified",
                        "spine_import_only",
                        "spine_not_verified",
                    )
                )
                or not isinstance(raw_spine_not_run, list)
                or sorted(raw_spine_not_run) != sorted(rows["spine_not_run"])
            ):
                wrong.append("the spine summary does not match the module lines")
        canonical_receipt = (
            root / "empirical" / "mirror" / "nanoda-receipts-v3" / "strict_module_receipts.json"
        ).resolve()
        is_canonical = path.resolve() == canonical_receipt
        indexed_v3 = set(index_nanoda_v3_modules(root)) if is_canonical else set()
        current: set[str] = set()
        for module, entry in entries.items():
            if why := entry_wrong(entry, tree.mathlib_allowed, tree.strict_set):
                wrong.append(f"{module}: {why}")
            elif module not in known:
                msg = f"{module}: has a receipt but is not a strict module now"
                if module in indexed_v3:
                    wrong.append(f"{module}: tagged nanoda-v3 in formal/INDEX.md but is not a strict module now")
                else:
                    open_.append(msg)
            elif why := entry_problem(entry, tree):
                if module in indexed_v3:
                    wrong.append(f"{module}: tagged nanoda-v3 in formal/INDEX.md but receipt is stale ({why})")
                else:
                    open_.append(f"{module}: {why}")
            elif entry["status"] == VERIFIED:
                current.add(module)
        for module in sorted(indexed_v3):
            if module not in entries:
                wrong.append(f"{module}: tagged nanoda-v3 in formal/INDEX.md but missing from {path.name}")
        if is_canonical:
            wrong += spine_gaps(root, current, SPINE_LAPSES)
        if not current:
            wrong.append(
                f"0 modules verified and current in {path.name} (refusing silent-green vacuous PASS)"
            )
        return wrong, open_
    except (OSError, ValueError, KeyError, TypeError) as exc:
        return [f"cannot read the receipts: {type(exc).__name__}: {exc}"], []


# ---- Running the checker ------------------------------------------------------------------------


class Clock:
    """The time each step may take: the step limit, or what is left of the whole budget if less."""

    def __init__(self, timeout_s: int, budget_s: int) -> None:
        self.timeout_s = timeout_s
        self.end = time.monotonic_ns() + budget_s * 1_000_000_000 if budget_s else None

    def spent(self) -> bool:
        return self.end is not None and time.monotonic_ns() >= self.end

    def step(self) -> int:
        if self.end is None:
            return self.timeout_s
        left = (self.end - time.monotonic_ns()) // 1_000_000_000
        return max(1, min(self.timeout_s, left))


def _toolchain(root: Path) -> str:
    return (root / "formal" / "lean-toolchain").read_text(encoding="utf-8").strip()


def _run(cmd: list[str], *, cwd: Path, env: dict[str, str], timeout_s: int, stdout: Any = subprocess.PIPE) -> str:
    """Run one step. A timeout ends the whole process group, so nothing is left running."""
    proc = subprocess.Popen(
        cmd, cwd=cwd, env=env, stdout=stdout, stderr=subprocess.PIPE, text=True, start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=timeout_s)
    except BaseException:
        os.killpg(proc.pid, signal.SIGKILL)
        proc.communicate()
        raise
    if proc.returncode:
        raise RuntimeError(f"{Path(cmd[0]).name} exited {proc.returncode}: {(err or out or '').strip()[-600:]}")
    return (out or "").strip()


def _build_env(
    formal: Path,
    module: str,
    closure: list[str],
    lake: Path,
    clock: Clock,
    mathlib_allowed: frozenset[str] = frozenset(OPTIONAL_MATHLIB_MODULES),
) -> dict[str, str]:
    """The environment of a build that Lake confirms is up to date. Never builds or fetches."""
    toolchain = _toolchain(formal.parent)
    if module not in mathlib_allowed:
        return checked_dao_env(formal, module, closure, toolchain=toolchain, lake=lake, timeout_s=clock.step())
    # checked_dao_env admits Dao imports only. Here Lake compares its traces, without rehashing Mathlib.
    env = {k: v for k, v in os.environ.items() if k not in ("LEAN_PATH", "LEAN_SYSROOT")}
    env["ELAN_TOOLCHAIN"] = toolchain
    try:
        _run([str(lake), "--offline", "--no-build", "--no-cache", "build", module],
             cwd=formal, env=env, timeout_s=clock.step())
    except RuntimeError as exc:
        raise ValueError(f"Lake requires a fresh build: {exc}") from exc
    env["LEAN_PATH"] = _run([str(lake), "env", "printenv", "LEAN_PATH"], cwd=formal, env=env, timeout_s=clock.step())
    return env


# Same names as mirror.second_checker._list_module_declarations, read from the .olean files themselves:
# one start of Lean for many modules, and no import of what they depend on.
_LIST_NAMES = """import Lean
open Lean
def main (paths : List String) : IO Unit := do
  for path in paths do
    try
      let (data, _) ← readModuleData path
      let names := data.constNames.filter fun n =>
        !n.isInternal && !n.toString.endsWith "._unsafe_rec"
      IO.println s!"# {path}"
      for n in names.qsort (·.toString < ·.toString) do
        IO.println n
    catch _ => pure ()
"""


def _file_state(path: Path) -> tuple[int, int, int]:
    stat = path.stat()
    return stat.st_ino, stat.st_mtime_ns, stat.st_size


def list_declarations(root: Path, modules: list[str], lake: Path, clock: Clock) -> dict[str, tuple[list[str], Any]]:
    """The public names each compiled module owns, with the state of the .olean they were read from.
    A module without a readable .olean is left out."""
    formal = root / "formal"
    lib = formal / ".lake" / "build" / "lib" / "lean"
    paths = {str((lib / Path(*m.split("."))).with_suffix(".olean")): m for m in modules}
    states = {p: _file_state(Path(p)) for p in paths if Path(p).is_file()}
    if not states:
        return {}
    env = {**os.environ, "ELAN_TOOLCHAIN": _toolchain(root)}
    with tempfile.TemporaryDirectory(prefix="nanoda_v3_") as tmpdir:
        script = Path(tmpdir) / "ListNames.lean"
        script.write_text(_LIST_NAMES, encoding="utf-8")
        out = _run([str(lake.with_name("lean")), "--run", str(script), *states],
                   cwd=formal, env=env, timeout_s=clock.step())
    found: dict[str, tuple[list[str], Any]] = {}
    for line in out.splitlines():
        if line.startswith("# "):
            names: list[str] = []
            found[paths[line[2:]]] = (names, states[line[2:]])
        elif line:
            names.append(line)
    return found


def check_module(
    root: Path, module: str, listed: tuple[list[str], Any] | None, bins: Any, clock: Clock, num_threads: int,
) -> dict[str, Any]:
    """Export one module's named declarations with their dependencies and replay them in nanoda.
    Raises subprocess.TimeoutExpired; every other failure comes back in the entry."""
    tree = Tree(root)
    formal = root / "formal"
    entry: dict[str, Any] = {"module": module, **tree.binding(module)}
    is_mathlib = module in tree.mathlib_allowed
    permitted = sorted(STANDARD_LEAN_AXIOMS) if is_mathlib else []

    def ended(status: str, note: str) -> dict[str, Any]:
        note = " ".join(note.replace(str(root), "<repo>").replace(str(Path.home()), "~").split())
        return {**entry, "status": status, "note": note[-600:]}

    if is_import_only(root, module):
        return {**entry, "status": IMPORT_ONLY}
    if listed is None:
        return ended(NOT_BUILT, "no readable .olean")
    names, olean_state = listed
    if not names:
        return ended(FAILED, "no public declaration found in a file that is not import-only")
    try:
        env = _build_env(formal, module, tree.closure(module), bins.lake_bin, clock, tree.mathlib_allowed)
    except (ValueError, OSError) as exc:
        return ended(NOT_BUILT, str(exc))
    try:
        with tempfile.TemporaryDirectory(prefix="nanoda_v3_") as tmpdir:
            export = Path(tmpdir) / "export.ndjson"
            config = Path(tmpdir) / "nanoda.json"
            with export.open("wb") as stream:
                _run([str(bins.lean4export_bin), module, "--", *names],
                     cwd=formal, env=env, timeout_s=clock.step(), stdout=stream)
            seen = inspect_ndjson_export(export)
            meta = seen["meta"]
            if (_toolchain(root) != f"leanprover/lean4:v{meta['lean']['version']}"
                    or not meta["format"]["version"].startswith(EXPECTED_EXPORT_FORMAT_MAJOR_MINOR)):
                return ended(FAILED, "the export was made for another Lean version or export format")
            # The same settings as mirror.second_checker.run_second_checker.
            config.write_text(json.dumps({
                "export_file_path": str(export),
                "use_stdin": False,
                "num_threads": num_threads,
                "stack_size_bytes": 67108864,
                "permitted_axioms": permitted,
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "pp_to_stdout": False,
                "print_axioms": False,
                "print_success_message": True,
            }), encoding="utf-8")
            output = _run([str(bins.nanoda_bin), str(config)], cwd=formal, env=env, timeout_s=clock.step())
            said = _NANODA_SUCCESS_RE.search(output)
            if not said or _NANODA_SKIPPED_RE.search(output):
                return ended(FAILED, f"nanoda did not report full success: {output}")
            if int(said[1]) != seen["declaration_blocks"]:
                return ended(FAILED, f"nanoda checked {said[1]} of {seen['declaration_blocks']} exported declarations")
            extra = sorted(set(seen["axioms_observed"]) - set(permitted))
            if extra or seen["sorry_in_names"]:
                return ended(FAILED, f"unexpected axioms {extra or ['sorryAx']}")
            entry.update(
                status=VERIFIED,
                named_declarations=len(names),
                named_declarations_sha256=_digest(names),
                export_sha256=sha256_file(export),
                checked_declarations=int(said[1]),
                axioms=seen["axioms_observed"],
                checker_output=said[0],
            )
    except (RuntimeError, ValueError, KeyError, OSError) as exc:
        return ended(FAILED, f"{type(exc).__name__}: {exc}")
    olean = formal / ".lake/build/lib/lean" / Path(*module.split(".")).with_suffix(".olean")
    if Tree(root).binding(module) != tree.binding(module) or _file_state(olean) != olean_state:
        return ended(NOT_BUILT, "a source or the build changed while the module was being checked")
    return entry


def tool_identity(root: Path, bins: Any) -> dict[str, str]:
    return {
        "nanoda_bin": _probe_nanoda_version(bins.nanoda_bin),
        "nanoda_bin_sha256": sha256_file(bins.nanoda_bin),
        "lean4export_sha256": sha256_file(bins.lean4export_bin),
        "lean_toolchain": _toolchain(root),
    }


def run(args: argparse.Namespace, root: Path, selected: list[str]) -> int:
    clock = Clock(args.timeout_s, args.time_budget_s)
    local_bin = Path.home() / ".local" / "bin"
    default = lambda name: local_bin / name if (local_bin / name).is_file() else None  # noqa: E731
    bins = find_second_checker_tools(
        root,
        nanoda_bin=args.nanoda_bin or default("nanoda_bin"),
        lean4export_bin=args.lean4export_bin or default("lean4export"),
        formal_dir=root / "formal",
    )
    if not bins.available:
        print(f"Checker tools unavailable: {bins.reason}", file=sys.stderr)
        return 2
    tools = tool_identity(root, bins)
    entries: dict[str, dict[str, Any]] = {}
    if args.output.is_file():
        old = load_bundle(args.output)
        if old["tools"] == tools:
            entries = {e["module"]: e for e in old["modules"]}
        else:
            print("The checker tools changed: every module is checked again.", flush=True)

    tree = Tree(root)
    known = {*tree.strict_set, *tree.mathlib_allowed}
    pruned = len(entries) - sum(1 for m in entries if m in known)
    if pruned:
        entries = {m: e for m, e in entries.items() if m in known}
        print(f"Pruned {pruned} receipt(s) no longer in strict or allowed Mathlib modules.", flush=True)
        write_bundle(args.output, make_bundle(root, tools, entries))
    todo = [m for m in selected if m not in entries or entry_problem(entries[m], tree)]
    todo.sort(key=lambda m: m in entries and entries[m]["status"] in (FAILED, TIMEOUT))  # retry these last
    print(f"{len(selected) - len(todo)} of {len(selected)} up to date, {len(todo)} to check", flush=True)
    stopped = False
    try:
        named = list_declarations(root, [m for m in todo if not is_import_only(root, m)], bins.lake_bin, clock)
    except subprocess.TimeoutExpired:
        print("Reading the compiled modules took too long; nothing was checked.", file=sys.stderr)
        return 1
    for index, module in enumerate(todo, start=1):
        if clock.spent():
            stopped = True
            break
        began = time.monotonic_ns()
        try:
            entry = check_module(root, module, named.get(module), bins, clock, args.num_threads)
        except subprocess.TimeoutExpired as exc:
            if clock.spent() or exc.timeout < args.timeout_s:
                # Our own budget ended it, which says nothing about the module.
                stopped = True
                break
            step = Path(exc.cmd[0]).name
            entry = {"module": module, **tree.binding(module), "status": TIMEOUT,
                     "note": f"{step} ran past {args.timeout_s} s"}
        entries[module] = entry
        write_bundle(args.output, make_bundle(root, tools, entries))
        took = (time.monotonic_ns() - began) // 1_000_000
        detail = entry.get("note") or f"checked={entry.get('checked_declarations', 0)}"
        print(f"[{index}/{len(todo)}] {entry['status']} {module} ({took} ms) {detail}", flush=True)

    tree = Tree(root)
    open_ = [m for m in selected if m not in entries or entry_problem(entries[m], tree)]
    if stopped:
        print(f"Time budget reached; run the same command again for the other {len(open_)}.", flush=True)
    print(f"Selected: {len(selected)}, verified and current: {len(selected) - len(open_)}", flush=True)
    for module in open_:
        print(f"  open: {module}: {entry_problem(entries[module], tree) if module in entries else 'not run'}")
    return 1 if open_ else 0


def merge(root: Path, parts: list[Path], output: Path) -> int:
    """Join shard files. For a module in several, a receipt that vouches for the current tree wins."""
    bundles = [load_bundle(p) for p in parts]
    if any(b["tools"] != bundles[0]["tools"] for b in bundles):
        print("The parts were made with different checker tools; not merged.", file=sys.stderr)
        return 2
    tree = Tree(root)
    known = {*tree.strict_set, *tree.mathlib_allowed}
    entries: dict[str, dict[str, Any]] = {}
    for entry in (e for b in bundles for e in b["modules"] if e["module"] in known):
        old = entries.get(entry["module"])
        if old is None or entry_problem(old, tree):
            entries[entry["module"]] = entry
    write_bundle(output, make_bundle(root, bundles[0]["tools"], entries))
    return report(root, output)


def report(root: Path, path: Path) -> int:
    if not path.is_file():
        print(f"nanoda-receipts-v3: FAIL ({path.name} is missing; run {RERUN})")
        return 1
    wrong, open_ = check_receipts(root, path)
    for problem in wrong:
        print(f"  WRONG {problem}")
    if wrong:
        print(f"nanoda-receipts-v3: FAIL ({len(wrong)} problems; run {RERUN})")
        return 1
    for item in open_:
        print(f"  not covered: {item}")
    entries = load_bundle(path)["modules"]
    tree = Tree(root)
    current = sum(1 for e in entries if e["status"] == VERIFIED and not entry_problem(e, tree))
    if current == 0:
        print(f"nanoda-receipts-v3: FAIL (0 modules verified and current, {len(open_)} not covered; run {RERUN})")
        return 1
    print(f"nanoda-receipts-v3: PASS ({current} modules verified and current, {len(open_)} not covered)")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--output", type=Path, help=f"receipt file (default: {DEFAULT_OUTPUT.name} beside this script)")
    parser.add_argument("--check", action="store_true", help="offline check of the receipt file; runs no Lean")
    parser.add_argument("--merge", nargs="+", type=Path, metavar="PART", help="join shard files into --output")
    parser.add_argument("--spine-only", action="store_true", help="check all active spine modules from formal/layers.toml")
    parser.add_argument("--modules", nargs="+", metavar="MODULE", help="check only these modules")
    parser.add_argument("--shard", metavar="I/N", help="check every N-th module, starting at the I-th")
    parser.add_argument("--time-budget-s", type=int, default=0, help="stop starting work after this long (0: no limit)")
    parser.add_argument("--timeout-s", type=int, default=600, help="limit for one step of one module")
    parser.add_argument("--num-threads", type=int, default=2, help="nanoda threads")
    parser.add_argument("--nanoda-bin", type=Path)
    parser.add_argument("--lean4export-bin", type=Path)
    args = parser.parse_args(argv)
    if args.timeout_s <= 0 or args.num_threads <= 0 or args.time_budget_s < 0:
        parser.error("limits and thread counts must be positive")
    if args.shard and not args.output:
        parser.error("--shard needs its own --output file, to be joined with --merge")
    args.output = args.output or DEFAULT_OUTPUT

    if args.check:
        return report(REPO_ROOT, args.output)
    if args.merge:
        return merge(REPO_ROOT, args.merge, args.output)
    strict = strict_modules(REPO_ROOT)
    strict_set = set(strict)
    mathlib_extra = [m for m in permitted_mathlib_modules(REPO_ROOT) if m not in strict_set]
    all_allowed = [*strict, *mathlib_extra]
    selected = spine_modules(REPO_ROOT) if args.spine_only else all_allowed
    if args.modules:
        unknown = sorted(set(args.modules) - set(selected))
        if unknown:
            kind = "active spine modules" if args.spine_only else "strict or Mathlib spine modules"
            parser.error(f"not {kind}: {unknown}")
        selected = [m for m in selected if m in args.modules]
    if args.shard:
        try:
            i, n = (int(x) for x in args.shard.split("/"))
        except ValueError:
            parser.error("--shard takes I/N, for example 1/4")
        if not 1 <= i <= n:
            parser.error("--shard needs 1 <= I <= N")
        selected = selected[i - 1::n]
    return run(args, REPO_ROOT, selected)


if __name__ == "__main__":
    raise SystemExit(main())
