#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `LivingMindMap` (`Row LMM1`, 4 L1 0-axiom submodules + root).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & import scanner for L1 `0`-axiom `Init`-only modules:
   forbids `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`,
   `skipKernelTC`, `opaque`, `partial`, `lemma`, `private`, `class`, `instance`, `#eval`, `#reduce`,
   `#exit`, `funext`, `by_cases`, `Classical.*`, `Mathlib`, `UniversalKernel`,
   `QuantumOperatorLayer`, `OperationalSpace`, `UmegakiDPI`, `QuantumMultiBody`, and
   `Item12ScopePhaseBoundary.StochasticOrderThreshold`.
3. Sequential topological compilation of all upstream L1 `.lean` dependencies from live `main`
   sources into an isolated `LMM1_UPSTREAM_CACHE_DIR` (never touching `<common-repo>/.lake/build/lib/lean`)
   before compiling `LivingMindMap.*`.
4. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`,
   `0` errors, `0` warnings) with `LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`.
5. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal, `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and non-source-ranged compiler-helper checks
   (`allowed_authored = []`, `allowed_compiler = []`).
6. Anti-drift Gate 2/3a/3b/3c/4 compliance, Python `-B -O` hygiene (zero bare `assert`, zero literal
   home paths), `--with-tampers` (default on unless `--skip-tampers`), `--static-only`
   (`EXACT_LEAN=0`), and `--check-only` without overwriting `utc`.

What is not proved / Limitations & Failure Walls (`AGENTS.md` Rule 2, `验 ⊭`, `独 ⊭`):
static scans and Lean kernel checks establish syntactic and kernel validity inside discrete `Init`-only
transition models only; they never prove empirical correspondence with human or AI cognitive/affective
dynamics (`Rule 2`), never certify against post-`T` collapse or capture switches (`验 ⊭`,
`living_mind_finite_prefix_never_certifies_eternal_health`), and never entail `Becoming.Unrestricted`
or normative ends from living-mind dynamics (`独 ⊭`, `living_mind_dynamics_never_entails_unrestricted`),
while preserving honest open-edge semantic residue (`character_map_preserves_open_edge_residue`).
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
CORE_FORBIDDEN_IMPORTS = (
    "Mathlib",
    "QuantumOperatorLayer",
    "UniversalKernel",
    "OperationalSpace",
    "UmegakiDPI",
    "QuantumMultiBody",
    "Item12ScopePhaseBoundary.StochasticOrderThreshold",
    "Item12ScopePhaseBoundary",
)
STDLIB_ROOT_PREFIXES = ("Init", "Lean", "Std")

FROZEN_OR_HOTSPOT_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "papers/README.md",
    "sources/README.md",
    "_process/DIRECTIVE-INDEX.md",
    "OPEN-QUESTIONS.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/",
    "theories/becoming/results/data/daoli-glyph-dag.json",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of `LivingMindMap` (`Row LMM1`) across four "
    "zero-axiom Init-only L1 modules (`PedagogyAndTransformation`, `EndogenousAttentionDynamics`, "
    "`SevenEmotionsAndSixDesires`, `FullMapBoundariesAndSynthesis`) plus 0-decl root barrel "
    "(`LivingMindMap.lean`). Formalizes growth and transformation operators (`xue_without_xi_decays_retention`, "
    "`xi_consolidation_rescues_tight_budget`, `xi_without_recalibration_freezes_under_shift`, "
    "`xue_xi_recalibrated_duality_survives_shift`, `yu_graded_nurturing_builds_autonomous_kernel`, "
    "`over_pampering_causes_post_withdrawal_collapse`, `jiao_vs_yu_vs_ni_three_way_separation`, "
    "`mi_concealment_locks_capture`, `gai_fixes_in_frame_drift`, `gai_alone_fails_frame_blindness_wall`, "
    "`wu_frame_refinement_breaks_capture_and_restores_viability`), endogenous attention dynamics "
    "(`pure_bottom_up_distraction_drains_wall`, `pure_top_down_tunnel_blindness_wall`, "
    "`gated_dual_pathway_preserves_viability_and_task`, `unrested_continuous_load_collapses_effective_budget`, "
    "`periodic_restorative_pause_preserves_attention_kernel`, `continuous_meta_monitoring_self_starves_wall`, "
    "`cadenced_meta_attention_breaks_lock_within_budget`), seven emotions & six desire gates "
    "(`SevenEmotionsAndSixDesires`), boundary non-entailments and synthesis "
    "(`living_mind_finite_prefix_never_certifies_eternal_health` `验 ⊭`, "
    "`living_mind_dynamics_never_entails_unrestricted` `独 ⊭`, "
    "`character_map_preserves_open_edge_residue`, `livingMindMapSynthesisWitness`). "
    "What is not proved / Limitations & failure walls (`Rule 2`): theorems hold strictly inside "
    "discrete `Init`-only transition models and never establish empirical correspondence with human "
    "cognition, education, or deployed AI agents; finite healthy prefixes never certify against "
    "post-T collapse or capture switches (`验 ⊭`); living-mind dynamics never entail "
    "`Becoming.Unrestricted` or normative ends (`独 ⊭`); and lived/linguistic semantic residue beyond "
    "formal operators remains explicitly open (`partial_open_edge`)."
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
        "mod": "LivingMindMap.PedagogyAndTransformation",
        "rel": "living-mind-map/LivingMindMap/PedagogyAndTransformation.lean",
        "layer": "L1",
        "expected": frozenset({
            "LivingMindMap.PedagogyAndTransformation.xue_without_xi_decays_retention",
            "LivingMindMap.PedagogyAndTransformation.xi_consolidation_rescues_tight_budget",
            "LivingMindMap.PedagogyAndTransformation.xi_without_recalibration_freezes_under_shift",
            "LivingMindMap.PedagogyAndTransformation.xue_xi_recalibrated_duality_survives_shift",
            "LivingMindMap.PedagogyAndTransformation.yu_graded_nurturing_builds_autonomous_kernel",
            "LivingMindMap.PedagogyAndTransformation.over_pampering_causes_post_withdrawal_collapse",
            "LivingMindMap.PedagogyAndTransformation.jiao_vs_yu_vs_ni_three_way_separation",
            "LivingMindMap.PedagogyAndTransformation.mi_concealment_locks_capture",
            "LivingMindMap.PedagogyAndTransformation.gai_fixes_in_frame_drift",
            "LivingMindMap.PedagogyAndTransformation.gai_alone_fails_frame_blindness_wall",
            "LivingMindMap.PedagogyAndTransformation.wu_frame_refinement_breaks_capture_and_restores_viability",
        }),
    },
    {
        "mod": "LivingMindMap.EndogenousAttentionDynamics",
        "rel": "living-mind-map/LivingMindMap/EndogenousAttentionDynamics.lean",
        "layer": "L1",
        "expected": frozenset({
            "LivingMindMap.EndogenousAttentionDynamics.pure_bottom_up_distraction_drains_wall",
            "LivingMindMap.EndogenousAttentionDynamics.pure_top_down_tunnel_blindness_wall",
            "LivingMindMap.EndogenousAttentionDynamics.gated_dual_pathway_preserves_viability_and_task",
            "LivingMindMap.EndogenousAttentionDynamics.unrested_continuous_load_collapses_effective_budget",
            "LivingMindMap.EndogenousAttentionDynamics.periodic_restorative_pause_preserves_attention_kernel",
            "LivingMindMap.EndogenousAttentionDynamics.continuous_meta_monitoring_self_starves_wall",
            "LivingMindMap.EndogenousAttentionDynamics.cadenced_meta_attention_breaks_lock_within_budget",
        }),
    },
    {
        "mod": "LivingMindMap.SevenEmotionsAndSixDesires",
        "rel": "living-mind-map/LivingMindMap/SevenEmotionsAndSixDesires.lean",
        "layer": "L1",
        "expected": frozenset({
            "LivingMindMap.SevenEmotionsAndSixDesires.grief_freeze_depressive_shutdown_wall",
            "LivingMindMap.SevenEmotionsAndSixDesires.grief_manic_denial_proxy_hijack_wall",
            "LivingMindMap.SevenEmotionsAndSixDesires.live_grief_unbinding_restores_viability_and_open_future",
            "LivingMindMap.SevenEmotionsAndSixDesires.ai_grief_three_regime_separation",
            "LivingMindMap.SevenEmotionsAndSixDesires.productive_forethought_rescues_delayed_hazard",
            "LivingMindMap.SevenEmotionsAndSixDesires.zero_info_rumination_drains_to_zero_wall",
            "LivingMindMap.SevenEmotionsAndSixDesires.you_si_forethought_vs_rumination_dichotomy",
            "LivingMindMap.SevenEmotionsAndSixDesires.external_sensory_ports_physically_bounded",
            "LivingMindMap.SevenEmotionsAndSixDesires.yi_mind_unbounded_proxy_self_excitation_wall",
            "LivingMindMap.SevenEmotionsAndSixDesires.six_gates_grounded_regulation_preserves_kernel",
            "LivingMindMap.SevenEmotionsAndSixDesires.six_desires_sensory_saturation_vs_yi_proxy_hijack",
        }),
    },
    {
        "mod": "LivingMindMap.FullMapBoundariesAndSynthesis",
        "rel": "living-mind-map/LivingMindMap/FullMapBoundariesAndSynthesis.lean",
        "layer": "L1",
        "expected": frozenset({
            "LivingMindMap.FullMapBoundariesAndSynthesis.living_mind_finite_prefix_never_certifies_eternal_health",
            "LivingMindMap.FullMapBoundariesAndSynthesis.living_mind_dynamics_never_entails_unrestricted",
            "LivingMindMap.FullMapBoundariesAndSynthesis.character_map_preserves_open_edge_residue",
            "LivingMindMap.FullMapBoundariesAndSynthesis.livingMindMapSynthesisWitness",
        }),
    },
    {
        "mod": "LivingMindMap",
        "rel": "living-mind-map/LivingMindMap.lean",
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
    return [
        m.group(1).replace("«", "").replace("»", "")
        for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code)
    ]


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for mod in parse_imports(path):
        for bad in forbidden_imports:
            if bad == "Item12ScopePhaseBoundary":
                require(mod != bad, f"Forbidden import {mod!r} in {path.name}")
            else:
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


def check_frozen_and_hotspots_untouched() -> None:
    if os.environ.get("LMM1_ALLOW_TEMP_MANIFESTS") == "1":
        return
    proc = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git status failed: {proc.stderr}")
    changed: set[str] = set()
    for line in proc.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    violations = [
        p for p in sorted(changed)
        if any(p == bad or p.startswith(bad) for bad in FROZEN_OR_HOTSPOT_PATHS)
    ]
    require(not violations, f"Frozen or global-hotspot paths modified: {violations}")
    require(not (HERE / "lakefile.toml").exists(), "Forbidden standalone lakefile.toml in living-mind-map/")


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
    for d in decls:
        require(
            "firewall" not in d.full_name.lower(),
            f"Gate 3c forbidden 'firewall' identifier in {d.full_name}",
        )

    root_path = HERE / "LivingMindMap.lean"
    root_text = root_path.read_text(encoding="utf-8") if root_path.exists() else ""
    root_decls = gates.scan_declarations([("living-mind-map/LivingMindMap.lean", root_text)])
    require(len(root_decls) == 0, f"Root barrel LivingMindMap.lean must have 0 declarations, found {len(root_decls)}")
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    combined_doc = SCOPE + "\n" + root_text[:4000]
    require(bool(gates.LIMITATION_RE.search(combined_doc)), "Gate 4 missing explicit limitations")
    for marker in ("What is not proved", "Rule 2", "验 ⊭", "独 ⊭"):
        require(marker in root_text[:4000], f"Gate 4 root LivingMindMap.lean missing {marker!r}")
        require(marker in SCOPE, f"Gate 4 checker SCOPE missing {marker!r}")

    thm_names = {t.full_name for t in theorems}
    for spec in MODULE_SPECS:
        missing = set(spec["expected"]) - thm_names
        require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {"theorems": len(theorems), "declarations": len(decls)}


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


def assert_not_forbidden_import(mod_name: str, src_path: Path) -> None:
    for bad in CORE_FORBIDDEN_IMPORTS:
        if bad == "Item12ScopePhaseBoundary":
            require(mod_name != bad, f"Forbidden upstream L1 dependency {mod_name!r} ({src_path})")
        else:
            require(
                not (mod_name == bad or mod_name.startswith(bad + ".")),
                f"Forbidden upstream L1 dependency {mod_name!r} ({src_path})",
            )


def ensure_upstream_olean(
    mod_name: str,
    shared_dir: Path,
    prebuilt_dirs: list[Path],
    src_dirs: list[Path],
    visiting: set[str],
    built_upstream: set[str],
) -> None:
    if any(mod_name == p or mod_name.startswith(p + ".") for p in STDLIB_ROOT_PREFIXES):
        return
    if mod_name == "LivingMindMap" or mod_name.startswith("LivingMindMap."):
        return
    if mod_name in built_upstream:
        return
    if olean_exists_in(mod_name, [shared_dir, *prebuilt_dirs]):
        built_upstream.add(mod_name)
        return
    require(mod_name not in visiting, f"Cyclic Lean import involving {mod_name}")
    visiting.add(mod_name)
    src_path = find_module_source(mod_name, src_dirs)
    if src_path is None:
        raise RuntimeError(f"VERIFICATION FAILURE: Could not locate upstream Lean source for {mod_name}")
    assert_not_forbidden_import(mod_name, src_path)
    for dep in parse_imports(src_path):
        ensure_upstream_olean(
            dep,
            shared_dir=shared_dir,
            prebuilt_dirs=prebuilt_dirs,
            src_dirs=src_dirs,
            visiting=visiting,
            built_upstream=built_upstream,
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
    extra_lean_paths: list[Path],
    staging_dir: Path,
) -> dict:
    scan_source(source_path, forbidden_imports)
    parts = mod_name.split(".")
    olean_path = staging_dir.joinpath(*parts).with_suffix(".olean")
    olean_path.parent.mkdir(parents=True, exist_ok=True)
    search_paths = [staging_dir] + list(extra_lean_paths)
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
    audit_driver = staging_dir / f"{safe_tag}EnvAudit.lean"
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
                if bad == "Item12ScopePhaseBoundary":
                    require(imp != bad, f"Kernel header import violation {imp!r} in {source_path.name}")
                else:
                    require(
                        not (imp == bad or imp.startswith(bad + ".")),
                        f"Kernel header import violation {imp!r} in {source_path.name}",
                    )
        elif line.startswith("AUDIT_TRANS_IMPORT\t"):
            imp = line.split("\t", 1)[1].strip()
            transitive_imports.add(imp)
            for bad in forbidden_imports:
                if bad == "Item12ScopePhaseBoundary":
                    require(imp != bad, f"Transitive kernel import violation {imp!r} in {source_path.name}")
                else:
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
            require("firewall" not in name.lower(), f"Gate 3c 'firewall' in constant {name}")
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
    tamper_script = HERE / "test_living_mind_map_tampers.py"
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
    check_frozen_and_hotspots_untouched()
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
    check_frozen_and_hotspots_untouched()
    out_path = HERE / "living-mind-map-verification.json"

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    extra_lp_env = os.environ.get("LMM1_EXTRA_LEAN_PATH", "")
    extra_lean_paths = [Path(p) for p in extra_lp_env.split(os.pathsep) if p]

    src_dirs = collect_lakefile_src_dirs()
    visiting: set[str] = set()
    built_upstream: set[str] = set()

    cache_env = os.environ.get("LMM1_UPSTREAM_CACHE_DIR", "").strip()
    cache_ctx = (
        contextlib.nullcontext(cache_env)
        if cache_env
        else tempfile.TemporaryDirectory(prefix="_lmm1_olean_", dir=str(HERE))
    )
    if cache_env:
        Path(cache_env).mkdir(parents=True, exist_ok=True)

    with cache_ctx as shared_td:
        shared_dir = Path(shared_td)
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
                allowed_compiler=frozenset(),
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
            "total_authored_declarations": total_thms + total_defs,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "LivingMindMap",
        "bridge_module": "LivingMindMap",
        "row": "LMM1",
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
        "receipt_rel": "living-mind-map/living-mind-map-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
