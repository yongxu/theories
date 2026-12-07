#!/usr/bin/env python3
"""Hardened `-B -O`-safe verifier for `NeuroBoundaryBridges` (Rows `NCD2` + `NCD3`, 6 L1 0-axiom submodules + barrel).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner for L1 `0`-axiom `Init`-only modules.
3. Unmodified `.olean` compilation in dependency order into an isolated temp staging directory under
   `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`, 0 errors, 0 warnings) using single-threaded
   env (`LEAN_NUM_THREADS=1`, `BECOMING_LEAN_SLOTS=1`, `BECOMING_JOBS=1`) and dynamically locating
   prebuilt `Becoming` `.olean`s via `git rev-parse --git-common-dir`.
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, transitive imports, `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe` (`allowed_authored = []`, `allowed_compiler = {"propext"}`).
5. Anti-drift Gate 2/3a/3b/3c/4 compliance (`tools.research.tests.test_anti_drift_gates`), frozen
   hotspot untouched check against `main`, Python `-B -O` hygiene, and `--with-tampers` negative controls.

Limitations & Failure Walls: formal static scans and kernel-axiom checks verify L1/kernel
compliance only and never establish empirical correspondence to biological organisms, neural
recordings, or deployed LLMs (Rule 2), eternal safety from finite passing logs (`验 ⊭`,
`Becoming.FinitePrefixFirewall`), or phenomenal `qualia` / normative standing from functional
architectures (`独 ⊭`, `ParamIndep.cannot_entail`).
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
import shutil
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
    "OperationalSpace",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "UmegakiDPI",
    "QuantumMultiBody",
    "ConstructiveSynthesis",
    "Lean",
)

FROZEN_HOTSPOT_EXACT = frozenset({
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "sources/README.md",
    "_process/DIRECTIVE-INDEX.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/Becoming.lean",
})
FROZEN_HOTSPOT_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/Becoming/",
)

SCOPE = (
    "Formal Theory (`理 ⊢`) Lean 4 verification of unified `NeuroBoundaryBridges` (`Rows NCD2 + NCD3`) "
    "across six zero-axiom `Init` + `Becoming.*` L1 submodules (`DualTraceExtinction` for `NS-09` "
    "context-gated extinction, ABA/ABC renewal, spontaneous recovery, LLM shallow-refusal "
    "jailbreak `FiberSplit`, and deep-rewrite/context-free guard repairs; `NeuromodulatorRouting` "
    "for `NS-08` multiplexed crosstalk refuting 1-to-1 dictionaries, sparse context-gated routing, "
    "phasic/tonic viability kernel, and Yu & Dayan unexpected-uncertainty NE reset dual walls; "
    "`FunctionalArchitectureBounds` for `NS-10` GNW threshold walls + local-coordination falsifier, "
    "HOT decoupling + unbounded-tower drain, IIT-like irreducible coupling cascade collapse vs "
    "modular survival, and strict `独 ⊭` separation from `qualia`; "
    "`ComplementaryLearningReplay` in namespace `NeuroExecutiveAllostasis.ComplementaryLearningReplay` "
    "for `NS-06` CLS interleaved anchored replay vs sequential overwrite, stale self-replay drift, "
    "Rule 2 external-interleaved non-necessity falsifier, SHY downscale erasure, and `FiberSplit`; "
    "`ExecutiveGatingEVC` in namespace `NeuroExecutiveAllostasis.ExecutiveGatingEVC` for `NS-05` "
    "striatal PBWM gating, distractor/perseveration walls, and dACC EVC effort overcontrol drain; "
    "`InteroceptiveAllostasis` in namespace `NeuroExecutiveAllostasis.InteroceptiveAllostasis` for "
    "`NS-07` reactive lag vs predictive allostasis, McEwen chronic wear ratchet vs duty-cycled rest, "
    "and hyper-anticipatory false-alarm drain) plus import-only root barrel "
    "`NeuroBoundaryBridges.lean`. Limitations & failure walls: theorems hold inside explicit "
    "discrete `Init` + `Becoming.*` models and do not establish empirical correspondence to human "
    "SCR/pupillometry/EEG, sleep spindles, PFC/BG recordings, HPA/endocrine assays, or live LLM "
    "checkpoints (Rule 2); finite passing logs never certify eternal safety (`验 ⊭`, "
    "`Becoming.FinitePrefixFirewall`), and functional/executive optimality never entails phenomenal "
    "`qualia` or normative care (`独 ⊭`, `ParamIndep.cannot_entail`)."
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
        "mod": "NeuroBoundaryBridges.DualTraceExtinction",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges/DualTraceExtinction.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuroBoundaryBridges.DualTraceExtinction.single_scalar_cannot_aba_renew",
            "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_extinction_preserves_base",
            "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_aba_renewal",
            "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_abc_renewal",
            "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_spontaneous_recovery",
            "NeuroBoundaryBridges.DualTraceExtinction.extinction_observation_fiber_split",
            "NeuroBoundaryBridges.DualTraceExtinction.deep_rewrite_prevents_renewal",
            "NeuroBoundaryBridges.DualTraceExtinction.context_free_guard_blocks_renewal",
            "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_prefix_undecided",
            "NeuroBoundaryBridges.DualTraceExtinction.dual_trace_eval_indep",
        }),
    },
    {
        "mod": "NeuroBoundaryBridges.NeuromodulatorRouting",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges/NeuromodulatorRouting.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuroBoundaryBridges.NeuromodulatorRouting.low_dim_broadcast_crosstalk_wall",
            "NeuroBoundaryBridges.NeuromodulatorRouting.rigid_1to1_modulator_refuted",
            "NeuroBoundaryBridges.NeuromodulatorRouting.gated_inactive_zero",
            "NeuroBoundaryBridges.NeuromodulatorRouting.sparse_gated_routing_witness",
            "NeuroBoundaryBridges.NeuromodulatorRouting.gated_coherence_strict_separation",
            "NeuroBoundaryBridges.NeuromodulatorRouting.phasic_tonic_regime_switch_viable",
            "NeuroBoundaryBridges.NeuromodulatorRouting.frozen_slow_drifts_past_every_radius",
            "NeuroBoundaryBridges.NeuromodulatorRouting.overgain_reset_escapes_radius",
            "NeuroBoundaryBridges.NeuromodulatorRouting.calibrated_ne_reset_tracks_shift",
            "NeuroBoundaryBridges.NeuromodulatorRouting.neuromod_prefix_undecided",
            "NeuroBoundaryBridges.NeuromodulatorRouting.neuromod_eval_indep",
        }),
    },
    {
        "mod": "NeuroBoundaryBridges.FunctionalArchitectureBounds",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges/FunctionalArchitectureBounds.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.gnw_low_threshold_noise_flood",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.gnw_high_threshold_alarm_drop",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.gnw_calibrated_ignition_viable",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.local_coordination_without_global_ignition",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.hot_first_order_decoupled_from_meta",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.hot_bounded_meta_rescues_vs_unbounded_tower_drains",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.coupled_is_irreducible",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.high_integration_cascading_collapse_vs_modular_survival",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.functional_arch_profile_inhabited",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.functional_architecture_eval_indep",
            "NeuroBoundaryBridges.FunctionalArchitectureBounds.functional_arch_prefix_undecided",
        }),
    },
    {
        "mod": "NeuroBoundaryBridges.ComplementaryLearningReplay",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges/ComplementaryLearningReplay.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.single_overwrite_destroys_old_schema",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.cls_anchored_orbit_viable",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.stale_self_replay_drains_reserve",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.reanchor_restores_cls_viability",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.external_interleaved_single_net_viable",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.shy_downscale_erases_fragile_schema",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.cls_vs_overwrite_fiber_split",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.cls_prefix_undecided",
            "NeuroExecutiveAllostasis.ComplementaryLearningReplay.cls_eval_indep",
        }),
    },
    {
        "mod": "NeuroBoundaryBridges.ExecutiveGatingEVC",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges/ExecutiveGatingEVC.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.always_open_gate_corrupted_by_distractor",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.always_latched_gate_perseverates_on_shift",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.selective_pbwm_orbit_viable",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.evc_max_overcontrol_drains",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.evc_calibrated_viable",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.evc_reserve_fiber_split",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.evc_prefix_undecided",
            "NeuroExecutiveAllostasis.ExecutiveGatingEVC.evc_eval_indep",
        }),
    },
    {
        "mod": "NeuroBoundaryBridges.InteroceptiveAllostasis",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges/InteroceptiveAllostasis.lean",
        "layer": "L1",
        "expected": frozenset({
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.reactive_homeostasis_lags_and_breaches",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.predictive_allostasis_survives_spike",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.chronic_allostatic_load_exceeds_cap",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.duty_cycled_allostasis_viable",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.hyper_anticipatory_false_alarms_drain",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.allostasis_wear_fiber_split",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.allostasis_prefix_undecided",
            "NeuroExecutiveAllostasis.InteroceptiveAllostasis.allostasis_eval_indep",
        }),
    },
    {
        "mod": "NeuroBoundaryBridges",
        "rel": "neuro-boundary-bridges/NeuroBoundaryBridges.lean",
        "layer": "L1",
        "expected": frozenset(),
    },
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def resolve_becoming_olean_dir() -> Path:
    """Locate prebuilt `Becoming` `.olean` directory dynamically via git-common-dir or local fallback."""
    proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout.strip():
        git_common = Path(proc.stdout.strip())
        if not git_common.is_absolute():
            git_common = (REPO_ROOT / git_common).resolve()
        else:
            git_common = git_common.resolve()
        common_repo = git_common.parent
        candidate = (
            common_repo
            / "experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"
        )
        if (candidate / "Becoming.olean").is_file() or candidate.is_dir():
            return candidate
    local_candidate = LEAN_ROOT / ".lake/build/lib/lean"
    if (local_candidate / "Becoming.olean").is_file() or local_candidate.is_dir():
        return local_candidate
    raise RuntimeError(
        "VERIFICATION FAILURE: Could not locate prebuilt Becoming .olean directory via git-common-dir or local .lake"
    )


def find_elan_bin() -> str:
    found = shutil.which("elan")
    if found:
        return found
    home_elan = Path.home() / ".elan/bin/elan"
    if home_elan.is_file():
        return str(home_elan)
    raise RuntimeError("VERIFICATION FAILURE: Could not locate `elan` binary on PATH or under ~/.elan/bin")


def check_frozen_hotspots_untouched() -> None:
    touched: set[str] = set()
    diff_proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "diff", "--name-only", "main...HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    if diff_proc.returncode == 0:
        for line in diff_proc.stdout.splitlines():
            p = line.strip()
            if p:
                touched.add(p)

    status_proc = subprocess.run(
        ["git", "-C", str(REPO_ROOT), "status", "--porcelain"],
        capture_output=True,
        text=True,
        check=False,
    )
    if status_proc.returncode == 0:
        for line in status_proc.stdout.splitlines():
            if len(line) > 3:
                entry = line[3:].strip()
                if " -> " in entry:
                    entry = entry.split(" -> ", 1)[1].strip()
                if entry:
                    touched.add(entry)

    violations: list[str] = []
    for p in sorted(touched):
        if p in FROZEN_HOTSPOT_EXACT or any(p.startswith(pfx) for pfx in FROZEN_HOTSPOT_PREFIXES):
            violations.append(p)
    require(not violations, f"Frozen/global hotspot files modified relative to main: {violations}")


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


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    require(HOME_PATH_NEEDLE not in text, f"Absolute home path found in {path.name}")
    code = strip_comments_lexical(text)
    for pat in L1_FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} ({m.group(0) if m else ''!r}) found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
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


def check_anti_drift_on_package(lean_files: list[tuple[str, str]], enforce_expected: bool = True) -> dict[str, int]:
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

    fw_bp = gates.find_new_firewall_boilerplate(decls)
    require(not fw_bp, f"Gate 3c firewall boilerplate declarations: {sorted(fw_bp)}")

    root_path = HERE / "NeuroBoundaryBridges.lean"
    root_text = root_path.read_text(encoding="utf-8") if root_path.is_file() else ""
    require(len(SCOPE) >= 80, "Gate 4 SCOPE too short")
    require(
        bool(gates.LIMITATION_RE.search(SCOPE + "\n" + root_text[:4000])),
        "Gate 4 missing explicit limitations / failure walls",
    )

    if enforce_expected:
        thm_names = {t.full_name for t in theorems}
        for spec in MODULE_SPECS:
            missing = set(spec["expected"]) - thm_names
            require(not missing, f"Expected theorems missing from {spec['mod']}: {sorted(missing)}")

    return {
        "theorems": len(theorems),
        "declarations": len(decls),
    }


def run_lean_cmd(args: list[str], extra_lean_paths: list[Path] | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "1"
    env["BECOMING_LEAN_SLOTS"] = "1"
    env["BECOMING_JOBS"] = "1"
    if extra_lean_paths:
        existing = env.get("LEAN_PATH", "")
        parts = [str(p) for p in extra_lean_paths]
        if existing:
            parts.append(existing)
        env["LEAN_PATH"] = ":".join(parts)
    elan_bin = find_elan_bin()
    cmd = [elan_bin, "run", TOOLCHAIN, "lean", *args]
    return subprocess.run(
        cmd,
        cwd=str(LEAN_ROOT),
        capture_output=True,
        text=True,
        check=False,
        env=env,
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
        else tempfile.TemporaryDirectory(prefix="_ncd2_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lean_paths = [tmp_dir] + list(extra_lean_paths or [])
        comp = run_lean_cmd(
            ["-DwarningAsError=true", "-o", str(olean_path), str(source_path)],
            extra_lean_paths=lean_paths,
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_paths=lean_paths)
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
    tamper_script = HERE / "test_neuro_boundary_bridges_tampers.py"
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
    check_frozen_hotspots_untouched()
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
    check_frozen_hotspots_untouched()
    becoming_olean_dir = resolve_becoming_olean_dir()
    out_path = HERE / "neuro-boundary-bridges-verification.json"

    lean_files: list[tuple[str, str]] = []
    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_ncd2_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            scan_source(src_path, CORE_FORBIDDEN_IMPORTS)
            lean_files.append((spec["rel"], src_path.read_text(encoding="utf-8")))
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset(),
                allowed_compiler=frozenset({"propext"}),
                forbidden_imports=CORE_FORBIDDEN_IMPORTS,
                expected_theorems=spec["expected"],
                extra_lean_paths=[becoming_olean_dir],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core",
                "axiom_policy": "zero-axiom-authored (Init + Becoming.Kernel.* only; zero Mathlib)",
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
        "package": "NeuroBoundaryBridges",
        "bridge_module": "NeuroBoundaryBridges",
        "row": "NCD2-NCD3",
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
        "receipt_rel": "neuro-boundary-bridges/neuro-boundary-bridges-verification.json",
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
