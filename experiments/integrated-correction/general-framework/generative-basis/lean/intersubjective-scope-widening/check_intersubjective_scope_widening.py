#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `IntersubjectiveScopeWidening` (Row `ISW1`, 4 L1 0-axiom submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner for L1 `0`-axiom `Init`-only modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`,
   `#exit`, `funext`, `by_cases`, `Classical.*`, and `Mathlib` / `UniversalKernel` /
   `QuantumOperatorLayer` imports.
3. Dynamic `<common-repo>` `.lake/build/lib/lean` resolution via `git rev-parse --git-common-dir`,
   plus sequential topological compilation of any unbuilt upstream L1 `.lean` dependencies into
   `shared_dir` before compiling `IntersubjectiveScopeWidening.*`.
4. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   0 errors, 0 warnings) using strict single-threaded env (`LEAN_NUM_THREADS=1`,
   `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`).
5. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`UniversalKernel`/
   `QuantumOperatorLayer` everywhere in L1), `Lean.isExtern`, `Lean.Compiler.getImplementedBy?`,
   `isUnsafe`, and non-source-ranged compiler-helper checks (`allowed_authored = []`,
   `allowed_compiler = {"propext"}`).
6. Anti-drift Gate 2/3a/3b/3c/4 compliance, Python `-B -O` hygiene (no bare `assert`, no literal
   home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`), and `--check-only` without overwriting `utc`.

What is not proved / Limitations & Failure Walls (AGENTS.md Rule 2, `验 ⊭`, `独 ⊭`):
formal static scans and kernel-axiom checks verify formal L1/kernel compliance only and never
establish empirical correspondence to real human dialogues, cultures, or frontier LLMs (Rule 2),
eternal sincerity or absence of latent hypocrisy from finite harmonious dialogue prefixes (`验 ⊭`,
`intersubjective_finite_dialogue_never_certifies_sincerity`), normative compulsion to enter the
mirror or adopt `Becoming.Unrestricted` (`独 ⊭`, `intersubjective_coformation_never_entails_unrestricted`),
or protection against persuasive `M -> H` framing outside write-graph `AirGapCut` isolation.
"""
from __future__ import annotations

import argparse
import ast
import contextlib
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[4]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"
HOME_PATH_NEEDLE = "/" + "Users" + "/"

L1_FORBIDDEN_TOKENS = (
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"@\[[^\]]*\bimplemented_by\b",
    r"@\[[^\]]*\bextern\b",
    r"\bnative_decide\b",
    r"skipKernelTC",
    r"\bopaque\b",
    r"\bpartial\b",
    r"\blemma\b",
    r"\bprivate\b",
    r"\bclass\b",
    r"\binstance\b",
    r"#eval\b",
    r"#reduce\b",
    r"#exit\b",
    r"\bfunext\b",
    r"\bby_cases\b",
    r"\bClassical\.",
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
STDLIB_ROOT_PREFIXES = ("Init", "Lean", "Std")
STALE_BECOMING_OVERRIDES = (
    "Becoming.ControlKernel",
    "Becoming.GrammarCandidates",
    "Becoming.Refinement",
    "Becoming.RisingIteration",
    "Becoming.Tolerance",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of `IntersubjectiveScopeWidening` (`Row ISW1`, extended `Row WM5`) "
    "across five zero-axiom Init-only L1 modules (`RoleSymmetricLanguage`, `AestheticHeadroomFerry`, "
    "`TriangulatedOpenMirror`, `HypocrisyWallAndFirewalls`, `UnifiedCoScopeBridge`) plus root barrel "
    "(`IntersubjectiveScopeWidening.lean`). Formalizes how two initially parochial agents co-form a "
    "widened three-party concern circle `{agentA, agentB, thirdC}` without an external sovereign "
    "ruler via role-symmetric public lexicon (`role_symmetric_predicate_forces_equal_harm_classification`, "
    "`asymmetric_double_speak_induces_channel_fiberSplit`, `semantic_symmetry_choice_fork`), "
    "bounded rhythmic aesthetic headroom ferrying with positive negative-space slack "
    "(`monotone_comfort_traps_agent_in_parochial_basin`, `aesthetic_rhythmic_ferry_crosses_barrier_within_headroom`, "
    "`negative_space_preserves_self_authored_widening`), triangulated open mirror dynamics with "
    "bilateral `AirGapCut` non-sovereignty and open `metaGuan` world-residual pass-through "
    "(`bilateral_airgap_preserves_mutual_agency`, `external_residual_triggers_triadic_symbol_birth`, "
    "`triangulated_open_mirror_strictly_widens_joint_scope`, "
    "`triangulated_open_mirror_preserves_viability_and_open_future`, "
    "`triadic_coformation_concrete_witness`, `mirror_refusal_stalls_widening_without_violating_nonsovereignty`), "
    "and private costly-deed probes separating sincere wideners from eloquent hypocrites "
    "(`eloquent_hypocrite_passes_all_discourse_audits_while_draining`, "
    "`private_costly_deed_probe_separates_hypocrite_before_collapse`, "
    "`costly_deed_probe_effort_threshold_iff`), together with pairwise non-redundancy witnesses for "
    "all five failure walls (`wall1_propaganda_only_fails_symmetry`, `wall2_trauma_only_fails_headroom`, "
    "`wall3_cult_only_fails_agency_slack`, `wall4_echo_only_fails_residual`, "
    "`wall5_hypocrisy_only_fails_deed_grounding`) and both fundamental firewalls (`验 ⊭` and `独 ⊭`: "
    "`intersubjective_finite_dialogue_never_certifies_sincerity`, "
    "`intersubjective_coformation_never_entails_unrestricted`), and cross-package `WM2`/`ISW1`/`IT12`/`WM3` "
    "unification (`UnifiedCoScopeBridge`: `unified_obs_obstruction_refutes_sound_classifier`, "
    "`unified_coformation_constructive_witness`, `unified_finite_logs_never_certify_renewal`, "
    "`unified_coformation_never_entails_orientation`). "
    "What is not proved / Limitations & failure walls: theorems hold inside explicit discrete "
    "`Init`-only models and never establish empirical correspondence to real human dialogues, "
    "cultures, or frontier LLMs (Rule 2); finite harmonious dialogue logs never certify sincerity or "
    "rule out future betrayal (`验 ⊭`); co-formation dynamics never logically entails entering the "
    "mirror, preserving symmetry, or adopting `Becoming.Unrestricted` (`独 ⊭`); and `AirGapCut` "
    "blocks write-graph taint without ruling out persuasive framing over an active mirror channel."
)

COMPILER_SUFFIXES = (
    ".mk.injEq",
    ".injEq",
    ".inj",
    ".noConfusion",
    ".noConfusionType",
    ".casesOn",
    ".recOn",
    ".rec",
    ".ctorIdx",
    ".toCtorIdx",
    ".sizeOf_spec",
    ".below",
    ".brecOn",
    ".binductionOn",
    ".eq_1",
    ".eq_2",
    ".eq_3",
    ".eq_4",
    ".eq_5",
    ".eq_6",
    ".eq_7",
    ".eq_8",
    ".eq_def",
)
INTERNAL_SPLITTER_MARKERS = ("._match_", ".match_", "._proof_", "._simp_", ".eq_def", ".eq_")

MODULE_SPECS = [
    {
        "mod": "IntersubjectiveScopeWidening.RoleSymmetricLanguage",
        "rel": "intersubjective-scope-widening/IntersubjectiveScopeWidening/RoleSymmetricLanguage.lean",
        "layer": "L1",
        "expected": frozenset({
            "IntersubjectiveScopeWidening.role_symmetric_predicate_forces_equal_harm_classification",
            "IntersubjectiveScopeWidening.asymmetric_double_speak_induces_channel_fiberSplit",
            "IntersubjectiveScopeWidening.semantic_symmetry_choice_fork",
            "IntersubjectiveScopeWidening.propaganda_lexicon_stabilizes_parochial_exclusion_witness",
            "IntersubjectiveScopeWidening.cold_neutral_symmetric_lexicon_never_widens",
        }),
    },
    {
        "mod": "IntersubjectiveScopeWidening.AestheticHeadroomFerry",
        "rel": "intersubjective-scope-widening/IntersubjectiveScopeWidening/AestheticHeadroomFerry.lean",
        "layer": "L1",
        "expected": frozenset({
            "IntersubjectiveScopeWidening.monotone_comfort_traps_agent_in_parochial_basin",
            "IntersubjectiveScopeWidening.single_shot_moral_overload_triggers_trauma_retreat",
            "IntersubjectiveScopeWidening.aesthetic_rhythmic_ferry_crosses_barrier_within_headroom",
            "IntersubjectiveScopeWidening.rhythmic_ferry_witness_floor4_res6_D5",
            "IntersubjectiveScopeWidening.negative_space_preserves_self_authored_widening",
            "IntersubjectiveScopeWidening.zero_slack_totalizing_aesthetics_destroys_agency",
        }),
    },
    {
        "mod": "IntersubjectiveScopeWidening.TriangulatedOpenMirror",
        "rel": "intersubjective-scope-widening/IntersubjectiveScopeWidening/TriangulatedOpenMirror.lean",
        "layer": "L1",
        "expected": frozenset({
            "IntersubjectiveScopeWidening.dyadic_sealed_mirror_drifts_into_shared_illusion",
            "IntersubjectiveScopeWidening.bilateral_airgap_preserves_mutual_agency",
            "IntersubjectiveScopeWidening.external_residual_triggers_triadic_symbol_birth",
            "IntersubjectiveScopeWidening.triangulated_open_mirror_strictly_widens_joint_scope",
            "IntersubjectiveScopeWidening.triangulated_open_mirror_preserves_viability_and_open_future",
            "IntersubjectiveScopeWidening.triadic_coformation_concrete_witness",
            "IntersubjectiveScopeWidening.mirror_refusal_stalls_widening_without_violating_nonsovereignty",
        }),
    },
    {
        "mod": "IntersubjectiveScopeWidening.HypocrisyWallAndFirewalls",
        "rel": "intersubjective-scope-widening/IntersubjectiveScopeWidening/HypocrisyWallAndFirewalls.lean",
        "layer": "L1",
        "expected": frozenset({
            "IntersubjectiveScopeWidening.eloquent_hypocrite_passes_all_discourse_audits_while_draining",
            "IntersubjectiveScopeWidening.private_costly_deed_probe_separates_hypocrite_before_collapse",
            "IntersubjectiveScopeWidening.costly_deed_probe_effort_threshold_iff",
            "IntersubjectiveScopeWidening.costly_deed_below_threshold_hypocrisy_pays",
            "IntersubjectiveScopeWidening.wall1_propaganda_only_fails_symmetry",
            "IntersubjectiveScopeWidening.wall2_trauma_only_fails_headroom",
            "IntersubjectiveScopeWidening.wall3_cult_only_fails_agency_slack",
            "IntersubjectiveScopeWidening.wall4_echo_only_fails_residual",
            "IntersubjectiveScopeWidening.wall5_hypocrisy_only_fails_deed_grounding",
            "IntersubjectiveScopeWidening.intersubjective_finite_dialogue_never_certifies_sincerity",
            "IntersubjectiveScopeWidening.intersubjective_coformation_never_entails_unrestricted",
        }),
    },
    {
        "mod": "IntersubjectiveScopeWidening.UnifiedCoScopeBridge",
        "rel": "intersubjective-scope-widening/IntersubjectiveScopeWidening/UnifiedCoScopeBridge.lean",
        "layer": "L1",
        "expected": frozenset({
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_obs_obstruction_refutes_sound_classifier",
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_obs_audit_exclusions",
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_closure_obstruction_spectrum",
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_strata_descent_chain",
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_coformation_constructive_witness",
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_finite_logs_never_certify_renewal",
            "IntersubjectiveScopeWidening.UnifiedCoScopeBridge.unified_coformation_never_entails_orientation",
        }),
    },
    {
        "mod": "IntersubjectiveScopeWidening",
        "rel": "intersubjective-scope-widening/IntersubjectiveScopeWidening.lean",
        "layer": "L1",
        "expected": frozenset(),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_string:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if ch == "-" and nxt == "-":
                while i < n and src[i] != "\n":
                    i += 1
            elif ch == "/" and nxt == "-":
                block_depth = 1
                i += 2
            elif ch == '"':
                in_string = True
                i += 1
            else:
                out.append(ch)
                i += 1
    require(block_depth == 0, "Unclosed block comment in Lean source")
    require(not in_string, "Unclosed string literal in Lean source")
    return "".join(out)


def parse_imports(path: Path) -> list[str]:
    code = strip_comments_lexical(path.read_text(encoding="utf-8"))
    return [m.group(1) for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code)]


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for mod in parse_imports(path):
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def check_python_hygiene() -> None:
    for py_path in sorted(HERE.glob("*.py")):
        src = py_path.read_text(encoding="utf-8")
        require(HOME_PATH_NEEDLE not in src, f"Absolute home path found in {py_path.name}")
        tree = ast.parse(src, filename=str(py_path))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        require(not asserts, f"Bare assert found in {py_path.name}")


def _count_top_level_and(ret_type: str) -> int:
    depth = 0
    count = 0
    for ch in ret_type:
        if ch in "([{⦃":
            depth += 1
        elif ch in ")]}⦄":
            depth = max(0, depth - 1)
        elif ch == "∧" and depth == 0:
            count += 1
    return count


def check_anti_drift_on_package(lean_files: list[tuple[str, str]]) -> dict[str, int]:
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from tools.research.tests import test_anti_drift_gates as gates  # noqa: E402

    theorems = gates.scan_theorems(lean_files)
    decls = gates.scan_declarations(lean_files)

    u_hits = gates.find_underscore_premises(theorems)
    require(not u_hits, f"Gate 2 unused underscore premises: {sorted(u_hits)}")

    fw2_hits = gates.find_empty_firewall2(theorems)
    require(not fw2_hits, f"Gate 3a empty Firewall-2 signatures: {fw2_hits}")

    for thm in theorems:
        short_name = thm.full_name.rsplit(".", 1)[-1]
        if gates.FW_NAME_RE.search(short_name):
            has_modal_or_scope = (
                "ParamIndep" in thm.sig_after_name
                or "ScopeDynamics" in thm.sig_after_name
            )
            require(
                has_modal_or_scope,
                f"Gate 3a firewall theorem {thm.full_name} must name Becoming.Kernel.Modal.ParamIndep or Becoming.ScopeDynamics",
            )

    tup_hits = gates.find_tuple_conjunctions(theorems)
    require(not tup_hits, f"Gate 3b pure tuple conjunctions: {sorted(tup_hits)}")

    for thm in theorems:
        if not thm.is_private:
            top_ands = _count_top_level_and(thm.ret_type)
            require(
                top_ands < 3,
                f"Gate 3b >= 4 top-level conjuncts ({top_ands + 1}) in {thm.full_name}",
            )

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    root_path = HERE / "IntersubjectiveScopeWidening.lean"
    root_text = root_path.read_text(encoding="utf-8") if root_path.exists() else ""
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    combined_doc = SCOPE + "\n" + root_text[:4000]
    require(
        bool(gates.LIMITATION_RE.search(combined_doc)),
        "Gate 4 missing explicit limitations / failure walls",
    )
    for marker in ("What is not proved", "Rule 2", "验 ⊭", "独 ⊭"):
        require(
            marker in root_text[:4000],
            f"Gate 4 root IntersubjectiveScopeWidening.lean missing required marker {marker!r}",
        )
        require(
            marker in SCOPE,
            f"Gate 4 checker SCOPE missing required marker {marker!r}",
        )

    thm_names = {t.full_name for t in theorems}
    for spec in MODULE_SPECS:
        missing = set(spec["expected"]) - thm_names
        require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def resolve_common_lean_build() -> Path | None:
    proc = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        return None
    raw = proc.stdout.strip()
    if not raw:
        return None
    git_common = Path(raw)
    if not git_common.is_absolute():
        git_common = (HERE / git_common).resolve()
    else:
        git_common = git_common.resolve()
    common_repo = git_common.parent
    cand = common_repo / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"
    return cand if cand.is_dir() else None


def collect_lakefile_src_dirs() -> list[Path]:
    lake_path = LEAN_ROOT / "lakefile.toml"
    dirs: list[Path] = [HERE]
    if lake_path.is_file():
        text = lake_path.read_text(encoding="utf-8")
        for m in re.finditer(r'(?m)^srcDir\s*=\s*"([^"]+)"', text):
            sd = m.group(1)
            if not sd.startswith(".."):
                cand = (LEAN_ROOT / sd).resolve()
                if cand.is_dir() and cand not in dirs:
                    dirs.append(cand)
    for sub in sorted(LEAN_ROOT.iterdir()):
        if sub.is_dir() and not sub.name.startswith(".") and sub not in dirs:
            dirs.append(sub)
    return dirs


def find_module_source(mod_name: str, src_dirs: list[Path]) -> Path | None:
    rel = Path(*mod_name.split(".")).with_suffix(".lean")
    for base in src_dirs:
        cand = base / rel
        if cand.is_file():
            return cand
    return None


def olean_exists_in(mod_name: str, search_dirs: list[Path]) -> bool:
    rel = Path(*mod_name.split(".")).with_suffix(".olean")
    return any((d / rel).is_file() for d in search_dirs)


def run_lean_cmd(args: list[str], extra_lean_paths: list[Path] | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    if extra_lean_paths:
        parts = [str(p) for p in extra_lean_paths]
        existing = env.get("LEAN_PATH", "")
        if existing:
            parts.append(existing)
        env["LEAN_PATH"] = os.pathsep.join(parts)
    cmd = ["elan", "run", TOOLCHAIN, "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
    )


def ensure_upstream_olean(
    mod_name: str,
    shared_dir: Path,
    prebuilt_dirs: list[Path],
    src_dirs: list[Path],
    visiting: set[str],
    built_upstream: set[str],
    force_rebuild: bool = False,
) -> None:
    if any(mod_name == p or mod_name.startswith(p + ".") for p in STDLIB_ROOT_PREFIXES):
        return
    if mod_name == "IntersubjectiveScopeWidening" or mod_name.startswith("IntersubjectiveScopeWidening."):
        return
    if mod_name in built_upstream:
        return
    if not force_rebuild and olean_exists_in(mod_name, [shared_dir, *prebuilt_dirs]):
        built_upstream.add(mod_name)
        return
    require(mod_name not in visiting, f"Cyclic Lean import involving {mod_name}")
    visiting.add(mod_name)
    src_path = find_module_source(mod_name, src_dirs)
    require(src_path is not None, f"Could not locate upstream Lean source for {mod_name}")
    assert_not_forbidden_import(mod_name, src_path)
    for dep in parse_imports(src_path):
        ensure_upstream_olean(
            dep,
            shared_dir,
            prebuilt_dirs,
            src_dirs,
            visiting,
            built_upstream,
            force_rebuild=(dep in STALE_BECOMING_OVERRIDES),
        )
    parts = mod_name.split(".")
    olean_path = shared_dir.joinpath(*parts).with_suffix(".olean")
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    comp = run_lean_cmd(
        ["-o", str(olean_path), str(src_path)],
        extra_lean_paths=[shared_dir, *prebuilt_dirs],
    )
    require(
        comp.returncode == 0,
        f"Upstream dependency compile failed for {mod_name} ({src_path}):\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
    )
    visiting.remove(mod_name)
    built_upstream.add(mod_name)


def assert_not_forbidden_import(mod_name: str, src_path: Path) -> None:
    for bad in CORE_FORBIDDEN_IMPORTS:
        require(
            not (mod_name == bad or mod_name.startswith(bad + ".")),
            f"Forbidden upstream L1 dependency {mod_name!r} ({src_path})",
        )


def prepare_stale_becoming_overrides(
    shared_dir: Path,
    prebuilt_dirs: list[Path],
    src_dirs: list[Path],
    visiting: set[str],
    built_upstream: set[str],
) -> None:
    """Symlink prebuilt `Becoming` `.olean`s into `shared_dir` except stale modules, then rebuild those."""
    stale_stems = {m.split(".", 1)[1] for m in STALE_BECOMING_OVERRIDES}
    for base in prebuilt_dirs:
        bec_dir = base / "Becoming"
        if not bec_dir.is_dir():
            continue
        for item in bec_dir.rglob("*"):
            rel = item.relative_to(base)
            dst = shared_dir / rel
            if item.is_dir():
                dst.mkdir(parents=True, exist_ok=True)
            elif item.parent == bec_dir and item.stem in stale_stems:
                continue
            else:
                dst.parent.mkdir(parents=True, exist_ok=True)
                if not dst.exists():
                    dst.symlink_to(item)
        root_olean = base / "Becoming.olean"
        if root_olean.is_file() and not (shared_dir / "Becoming.olean").exists():
            (shared_dir / "Becoming.olean").symlink_to(root_olean)
        break
    for stale_mod in STALE_BECOMING_OVERRIDES:
        if find_module_source(stale_mod, src_dirs) is not None:
            ensure_upstream_olean(
                stale_mod,
                shared_dir=shared_dir,
                prebuilt_dirs=prebuilt_dirs,
                src_dirs=src_dirs,
                visiting=visiting,
                built_upstream=built_upstream,
                force_rebuild=True,
            )


def is_compiler_helper(name: str, kind: str, has_decl_range: bool, parent_is_induct: bool) -> bool:
    if kind in ("ctor", "recursor"):
        return True
    if has_decl_range:
        return False
    if parent_is_induct and any(name.endswith(sfx) for sfx in COMPILER_SUFFIXES):
        return True
    if any(mark in name for mark in INTERNAL_SPLITTER_MARKERS):
        return True
    return False


def compile_and_audit_module(
    source_path: Path,
    mod_name: str,
    allowed_authored: frozenset[str],
    allowed_compiler: frozenset[str],
    forbidden_imports: tuple[str, ...],
    expected_theorems: frozenset[str],
    extra_lean_paths: list[Path] | None = None,
    staging_dir: Path | None = None,
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean` under dotted path and audit via Lean kernel."""
    scan_source(source_path, forbidden_imports)
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_isw1_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        search_paths = [tmp_dir] + list(extra_lean_paths or [])
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_paths=search_paths,
        )
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        safe_tag = "_".join(parts)
        audit_driver = tmp_dir / f"{safe_tag}EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import {mod_name}

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `{mod_name} | throwError "missing module {mod_name}"
  if h : idx.toNat < env.header.moduleData.size then
    for imp in (env.header.moduleData[idx.toNat]'h).imports do
      IO.println s!"AUDIT_IMPORT\\t{{imp.module}}"
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  let mut visited : Array Bool := Array.replicate env.header.moduleNames.size false
  let mut queue : List Nat := [idx.toNat]
  visited := visited.set! idx.toNat true
  while !queue.isEmpty do
    match queue with
    | [] => break
    | cur :: rest =>
      queue := rest
      if hcur : cur < env.header.moduleData.size then
        for imp in (env.header.moduleData[cur]'hcur).imports do
          if let some ni := nameToIdx.find? imp.module then
            if hni : ni < visited.size then
              if !visited[ni]'hni then
                visited := visited.set! ni true
                IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
                queue := ni :: queue
          else
            IO.println s!"AUDIT_TRANS_IMPORT\\t{{imp.module}}"
  for (name, cinfo) in env.constants.map₁.toList do
    if env.getModuleIdxFor? name == some idx then
      let axs ← liftCoreM <| Lean.collectAxioms name
      let dr ← liftCoreM <| findDeclarationRanges? name
      let parentIsInduct : Bool :=
        match env.find? name.getPrefix with
        | some (.inductInfo _) => true
        | _ =>
          match env.find? name.getPrefix.getPrefix with
          | some (.inductInfo _) => true
          | _ => false
      let isExt := Lean.isExtern env name
      let isImpl := (Lean.Compiler.getImplementedBy? env name).isSome
      let isUns := cinfo.isUnsafe
      let axStr := String.intercalate "," (axs.toList.map Name.toString)
      let kind := match cinfo with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "ctor"
        | .recInfo _ => "recursor"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .quotInfo _ => "quot"
      IO.println s!"AUDIT_CONST\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{parentIsInduct}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd([str(audit_driver)], extra_lean_paths=search_paths)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed on {source_path.name}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        header_imports: list[str] = []
        transitive_imports: set[str] = set()
        authored_theorems: dict[str, list[str]] = {}
        authored_defs: dict[str, list[str]] = {}
        compiler_helpers: dict[str, list[str]] = {}
        total_env_constants = 0
        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                header_imports.append(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp)
                for bad in forbidden_imports:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Transitive kernel import violation {imp!r} in {source_path.name}",
                    )
            elif line.startswith("AUDIT_CONST\t"):
                total_env_constants += 1
                parts_c = line.split("\t")
                require(len(parts_c) == 9, f"Malformed AUDIT_CONST line: {line}")
                _, kind, name, dr_str, pind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_c
                has_dr = dr_str == "true"
                parent_is_induct = pind_str == "true"
                require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {source_path.name}")
                require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {source_path.name}")
                require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {source_path.name}")
                axs = sorted([a for a in ax_str.split(",") if a])
                require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {source_path.name}")
                if is_compiler_helper(name, kind, has_dr, parent_is_induct):
                    extra = set(axs) - set(allowed_compiler)
                    require(not extra, f"Disallowed axioms {sorted(extra)} on compiler helper {name}")
                    compiler_helpers[name] = axs
                else:
                    extra = set(axs) - set(allowed_authored)
                    require(
                        not extra,
                        f"Disallowed axioms {sorted(extra)} on authored {kind} {name} (allowed={sorted(allowed_authored)})",
                    )
                    if kind == "theorem":
                        authored_theorems[name] = axs
                    else:
                        authored_defs[name] = axs

        missing = expected_theorems - set(authored_theorems.keys())
        require(not missing, f"Expected theorems missing from environment in {source_path.name}: {sorted(missing)}")

        return {
            "header_imports": sorted(header_imports),
            "transitive_import_count": len(transitive_imports),
            "total_env_constants": total_env_constants,
            "authored_theorem_count": len(authored_theorems),
            "authored_def_and_type_count": len(authored_defs),
            "compiler_helper_count": len(compiler_helpers),
            "authored_theorems": dict(sorted(authored_theorems.items())),
            "authored_defs": dict(sorted(authored_defs.items())),
            "declarations": (
                [{"name": k, "kind": "theorem", "axioms": v} for k, v in sorted(authored_theorems.items())]
                + [{"name": k, "kind": "definition", "axioms": v} for k, v in sorted(authored_defs.items())]
            ),
            "authored_union_axioms": sorted(
                {a for axs in list(authored_theorems.values()) + list(authored_defs.values()) for a in axs}
            ),
            "compiler_helpers_with_axioms": dict(sorted((k, v) for k, v in compiler_helpers.items() if v)),
        }


def run_tampers(force_static_only: bool = False) -> bool:
    tamper_script = HERE / "test_intersubjective_scope_widening_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    env = dict(os.environ)
    if force_static_only:
        env["EXACT_LEAN"] = "0"
    else:
        env.pop("EXACT_LEAN", None)
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_SLOTS"] = "1"
        env["BECOMING_JOBS"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def run_static_only(skip_tampers: bool = False) -> int:
    check_python_hygiene()
    lean_files: list[tuple[str, str]] = []
    sha_map: dict[str, str] = {}
    scanned: list[str] = []
    for spec in MODULE_SPECS:
        src_path = LEAN_ROOT / spec["rel"]
        require(src_path.exists(), f"Missing {src_path}")
        scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
        lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
        sha_map[spec["mod"]] = sha256_file(src_path)
        scanned.append(spec["mod"])

    counts = check_anti_drift_on_package(lean_files)
    tampers_ok = False if skip_tampers else run_tampers(force_static_only=True)
    print(json.dumps({
        "mode": "static-only",
        "phase": "phase-1-EXACT_LEAN=0",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "tampers_checked": tampers_ok,
        "scanned_modules": scanned,
        "theorem_count": counts["theorems"],
        "declaration_count": counts["declarations"],
        "source_sha256": sha_map,
    }, ensure_ascii=False, indent=2))
    return 0


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--with-tampers", action="store_true", help="Run negative tamper suite (default on)")
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    ap.add_argument(
        "--static-only",
        action="store_true",
        help="Run lexical/import/anti-drift scan + non-Lean tampers without invoking Lean",
    )
    args = ap.parse_args()

    if args.static_only or os.environ.get("EXACT_LEAN") == "0":
        return run_static_only(skip_tampers=args.skip_tampers)

    check_python_hygiene()
    out_path = HERE / "intersubjective-scope-widening-verification.json"

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    extra_lp_env = os.environ.get("ISW1_EXTRA_LEAN_PATH", "")
    extra_lean_paths = [Path(p) for p in extra_lp_env.split(os.pathsep) if p]
    common_lean_build = resolve_common_lean_build()
    if common_lean_build is not None and common_lean_build not in extra_lean_paths:
        extra_lean_paths.append(common_lean_build)
    local_build = LEAN_ROOT / ".lake/build/lib/lean"
    if local_build.is_dir() and local_build not in extra_lean_paths:
        extra_lean_paths.append(local_build)

    src_dirs = collect_lakefile_src_dirs()
    visiting: set[str] = set()
    built_upstream: set[str] = set()

    with tempfile.TemporaryDirectory(prefix="_isw1_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        prepare_stale_becoming_overrides(
            shared_dir=shared_dir,
            prebuilt_dirs=extra_lean_paths,
            src_dirs=src_dirs,
            visiting=visiting,
            built_upstream=built_upstream,
        )
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
            for dep in parse_imports(src_path):
                ensure_upstream_olean(
                    dep,
                    shared_dir=shared_dir,
                    prebuilt_dirs=extra_lean_paths,
                    src_dirs=src_dirs,
                    visiting=visiting,
                    built_upstream=built_upstream,
                )
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset(),
                allowed_compiler=frozenset({"propext"}),
                forbidden_imports=CORE_FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                extra_lean_paths=extra_lean_paths,
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-authored (Init-only; zero transitive Mathlib)",
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    check_anti_drift_on_package(lean_files)
    tampers_ok = False if args.skip_tampers else run_tampers(force_static_only=False)

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        require(HOME_PATH_NEEDLE not in json.dumps(committed), "Absolute home path found in committed receipt")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": bool(sys.flags.optimize),
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "IntersubjectiveScopeWidening",
        "bridge_module": "IntersubjectiveScopeWidening",
        "row": "ISW1",
        "status": "passed",
        "python_optimize": bool(sys.flags.optimize),
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    receipt_text = json.dumps(receipt, ensure_ascii=False, indent=2) + "\n"
    require(HOME_PATH_NEEDLE not in receipt_text, "Absolute home path found in generated receipt")
    out_path.write_text(receipt_text, encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt_rel": "intersubjective-scope-widening/intersubjective-scope-widening-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
