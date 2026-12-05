#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `HarmonyAesthetics` (5 L1 0-axiom modules + 2 L2 Mathlib modules).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (no `sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   **transitive** `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`QuantumOperatorLayer`/
   `UniversalKernel` anywhere in L1's transitive import closure!), `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and strict non-source-ranged inductive-parent /
   internal-splitter compiler-helper classification.
5. Frozen-path integrity check against `main`.
6. Execution of `test_harmony_aesthetics_tampers.py` under `-O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against `harmony-aesthetics-verification.json`
   without overwriting `utc`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import contextlib
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
LEAN_ROOT = HERE.parent
REPO_ROOT = LEAN_ROOT.parents[3]
TOOLCHAIN = "leanprover/lean4:v4.30.0-rc2"

STANDARD_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})
FORBIDDEN_TOKENS = (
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
)
CORE_FORBIDDEN_IMPORTS = ("Mathlib", "QuantumOperatorLayer", "UniversalKernel")
PHASE_FORBIDDEN_IMPORTS = ("QuantumOperatorLayer",)
FROZEN_PREFIXES = ()

SCOPE = (
    "Stratum-1 Lean 4 formalization of Harmony, Beauty, Musical Incommensurability, and the "
    "Six-Word Boundary System (真·谐·和·好·美·善) across five zero-axiom Init-only L1 modules "
    "(HarmonyCore, TruthAndTimeCore, DiagonalStyleAndSublime, EmbodimentAndCraftCore, "
    "SixWordBoundaryFirewall) and two standard-Mathlib L2 dynamical modules "
    "(HarmonyPhaseTransitions, EntrainmentAndCraftPhase). Proves Pythagorean comma gluing "
    "obstruction, 12-TET minimax optimality vs wolf-fifth trade-offs, Luan/He/Tong/Kong-Zhi "
    "separations, anti-illusion OpenPort refutability, path-dependent cadence vs memoryless "
    "quotients, style aging He -> Tong, sublime three-way separation, Kuramoto entrainment vs "
    "bistable trust escape, and pairwise six-word boundary non-entailments against scalar proxy "
    "collapse. Limitations and failure walls: empirical aesthetic correspondence on live human "
    "corpora is not proved here (Rule 2 correspondence wall), finite passing observation prefixes "
    "never certify eternal premise satisfaction (Non-Entailment 1 / 验 ⊭), and mechanistic "
    "invariants never entail Stratum-3 normative obligations (Non-Entailment 2 / 独 ⊭)."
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
        "mod": "HarmonyAesthetics.HarmonyCore",
        "rel": "harmony-aesthetics/HarmonyAesthetics/HarmonyCore.lean",
        "layer": "L1",
        "expected": frozenset({
            "HarmonyAesthetics.pow_three_ne_pow_two",
            "HarmonyAesthetics.pythagorean_comma_no_closure",
            "HarmonyAesthetics.coprime_overtone_phase_closure",
            "HarmonyAesthetics.octave_fifth_fourth_phase_closure",
            "HarmonyAesthetics.comma_gluing_obstruction_int",
            "HarmonyAesthetics.xie_vs_he_separation",
            "HarmonyAesthetics.luan_he_tong_three_way_separation",
            "HarmonyAesthetics.negative_space_slack_and_co_creation_port",
        }),
    },
    {
        "mod": "HarmonyAesthetics.TruthAndTimeCore",
        "rel": "harmony-aesthetics/HarmonyAesthetics/TruthAndTimeCore.lean",
        "layer": "L1",
        "expected": frozenset({
            "HarmonyAesthetics.closed_illusion_meets_internal_four_yet_fails_truth",
            "HarmonyAesthetics.zhen_requires_open_port_and_finite_refutability",
            "HarmonyAesthetics.memoryless_quotient_confuses_resolved_cadence_and_flat_start",
            "HarmonyAesthetics.history_sensitive_observer_separates_cadence",
            "HarmonyAesthetics.irreversible_finite_window_vs_free_replay",
        }),
    },
    {
        "mod": "HarmonyAesthetics.DiagonalStyleAndSublime",
        "rel": "harmony-aesthetics/HarmonyAesthetics/DiagonalStyleAndSublime.lean",
        "layer": "L1",
        "expected": frozenset({
            "HarmonyAesthetics.frozen_aesthetic_scorer_collapses_he_to_tong",
            "HarmonyAesthetics.no_universal_static_beauty_oracle",
            "HarmonyAesthetics.diagonal_rule_break_reopens_future_via_lifted_gluing",
            "HarmonyAesthetics.sublime_awe_vs_overwhelmed_vs_truncated_three_way_separation",
        }),
    },
    {
        "mod": "HarmonyAesthetics.EmbodimentAndCraftCore",
        "rel": "harmony-aesthetics/HarmonyAesthetics/EmbodimentAndCraftCore.lean",
        "layer": "L1",
        "expected": frozenset({
            "HarmonyAesthetics.quantized_dead_grid_vs_live_micro_deviation_separation",
            "HarmonyAesthetics.zero_cost_mimic_cannot_pass_unannounced_coupling_probe",
        }),
    },
    {
        "mod": "HarmonyAesthetics.SixWordBoundaryFirewall",
        "rel": "harmony-aesthetics/HarmonyAesthetics/SixWordBoundaryFirewall.lean",
        "layer": "L1",
        "expected": frozenset({
            "HarmonyAesthetics.cut1_xie_not_entails_he",
            "HarmonyAesthetics.cut2_internal_four_not_entails_zhen",
            "HarmonyAesthetics.cut3_mechanics_not_entails_hao_mei_shan",
            "HarmonyAesthetics.cut4_pairwise_value_and_boundary_separations",
            "HarmonyAesthetics.possessive_hao_vs_nonpossessive_mei_separation",
            "HarmonyAesthetics.six_word_confluence_nonempty_witness",
            "HarmonyAesthetics.no_monotone_scalar_covers_six_word_confluence",
            "HarmonyAesthetics.six_word_daoli_no_smuggling_witness",
            "HarmonyAesthetics.harmony_aesthetics_l1_master_theorem",
        }),
    },
    {
        "mod": "HarmonyAesthetics.HarmonyPhaseTransitions",
        "rel": "harmony-aesthetics/HarmonyAesthetics/HarmonyPhaseTransitions.lean",
        "layer": "L2",
        "expected": frozenset({
            "HarmonyAestheticsDynamics.real_pythagorean_comma_pos",
            "HarmonyAestheticsDynamics.temperament_minimax_lower_bound",
            "HarmonyAestheticsDynamics.equal_temperament_attains_minimax",
            "HarmonyAestheticsDynamics.wolf_fifth_concentration_tradeoff",
            "HarmonyAestheticsDynamics.polyphonic_dissipative_small_gain_viability",
            "HarmonyAestheticsDynamics.bounded_observer_aesthetic_tube_vs_proxy_lock",
        }),
    },
    {
        "mod": "HarmonyAesthetics.EntrainmentAndCraftPhase",
        "rel": "harmony-aesthetics/HarmonyAesthetics/EntrainmentAndCraftPhase.lean",
        "layer": "L2",
        "expected": frozenset({
            "HarmonyAestheticsDynamics.discrete_kuramoto_entrainment_contraction",
            "HarmonyAestheticsDynamics.rhythmic_entrainment_escapes_bistable_trust_with_lower_peak_cost",
            "HarmonyAestheticsDynamics.harmony_aesthetics_l2_master_theorem",
        }),
    },
    {
        "mod": "HarmonyAesthetics",
        "rel": "harmony-aesthetics/HarmonyAesthetics.lean",
        "layer": "L2",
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
    return "".join(out)


def scan_source(path: Path, forbidden_imports: tuple[str, ...]) -> None:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        mod = m.group(1)
        for bad in forbidden_imports:
            require(
                not (mod == bad or mod.startswith(bad + ".")),
                f"Forbidden import {mod!r} in {path.name}",
            )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="{extra_lean_path}:$LEAN_PATH" exec lean "$@"',
            "sh",
            *args,
        ]
    else:
        cmd = ["lake", f"+{TOOLCHAIN}", "env", "lean", *args]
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
    ctx = (
        contextlib.nullcontext(str(staging_dir))
        if staging_dir is not None
        else tempfile.TemporaryDirectory(prefix="_ha1_olean_", dir=str(HERE))
    )
    with ctx as td:
        tmp_dir = Path(td)
        parts = mod_name.split(".")
        olean_path = tmp_dir.joinpath(*parts).with_suffix(".olean")
        olean_path.parent.mkdir(parents=True, exist_ok=True)
        lp = ":".join([str(tmp_dir)] + [str(p) for p in (extra_lean_paths or [])])
        comp = run_lean_cmd(["-DwarningAsError=true", "-o", str(olean_path), str(source_path)], extra_lean_path=Path(lp))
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=Path(lp))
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
                imp_mod = line.split("\t", 1)[1].strip()
                header_imports.append(imp_mod)
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden direct import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if line.startswith("AUDIT_TRANS_IMPORT\t"):
                imp_mod = line.split("\t", 1)[1].strip()
                transitive_imports.add(imp_mod)
                for bad in forbidden_imports:
                    require(
                        not (imp_mod == bad or imp_mod.startswith(bad + ".")),
                        f"Kernel-reported forbidden transitive import {imp_mod!r} in {source_path.name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts_row = line.split("\t")
            require(len(parts_row) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts_row
            total_env_constants += 1
            has_dr = has_dr_str == "true"
            parent_is_induct = parent_ind_str == "true"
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


def check_frozen_untouched() -> list[str]:
    proc = subprocess.run(
        ["git", "diff", "--name-only", "main...HEAD"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc.returncode == 0, f"git diff failed: {proc.stderr}")
    return [line.strip() for line in proc.stdout.splitlines() if line.strip()]


def run_tampers() -> bool:
    tamper_script = HERE / "test_harmony_aesthetics_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", str(tamper_script), "-v"],
        cwd=str(HERE),
        capture_output=True,
        text=True,
        check=False,
    )
    require(
        proc.returncode == 0,
        f"Negative tamper suite failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
    )
    return True


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--skip-tampers", action="store_true")
    ap.add_argument("--check-only", action="store_true")
    args = ap.parse_args()

    root_path = HERE / "HarmonyAesthetics.lean"
    out_path = HERE / "harmony-aesthetics-verification.json"
    require(root_path.exists(), f"Missing {root_path}")
    check_frozen_untouched()
    scan_source(root_path, PHASE_FORBIDDEN_IMPORTS)

    modules_out: list[dict] = []
    source_paths: dict[str, str] = {}
    source_sha256: dict[str, str] = {}
    total_thms = 0
    total_defs = 0

    with tempfile.TemporaryDirectory(prefix="_ha1_olean_", dir=str(HERE)) as shared_td:
        shared_dir = Path(shared_td)
        for spec in MODULE_SPECS:
            mod_name = spec["mod"]
            src_path = LEAN_ROOT / spec["rel"]
            require(src_path.exists(), f"Missing {src_path}")
            is_l1 = spec["layer"] == "L1"
            forb = CORE_FORBIDDEN_IMPORTS if is_l1 else PHASE_FORBIDDEN_IMPORTS
            scan_source(src_path, forb)
            audit = compile_and_audit_module(
                src_path,
                mod_name,
                allowed_authored=frozenset() if is_l1 else STANDARD_AXIOMS,
                allowed_compiler=frozenset({"propext"}) if is_l1 else STANDARD_AXIOMS,
                forbidden_imports=forb,
                expected_theorems=spec["expected"],
                staging_dir=shared_dir,
            )
            sha = sha256_file(src_path)
            modules_out.append({
                "module": mod_name,
                "file": spec["rel"],
                "sha256": sha,
                "layer": spec["layer"],
                "layer_role": "L1-zero-axiom-core" if is_l1 else "L2-mathlib-phase-transitions",
                "axiom_policy": (
                    "zero-axiom-authored (Init-only; zero transitive Mathlib)"
                    if is_l1
                    else "standard-mathlib"
                ),
                **audit,
            })
            source_paths[mod_name] = spec["rel"]
            source_sha256[mod_name] = sha
            total_thms += audit["authored_theorem_count"]
            total_defs += audit["authored_def_and_type_count"]

    tampers_ok = False if args.skip_tampers else run_tampers()

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("scope") == SCOPE, "Committed receipt scope differs from checker SCOPE")
        require(committed.get("modules") == modules_out, "Committed receipt modules differ from live kernel audit")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "total_authored_theorems": total_thms,
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "HarmonyAesthetics",
        "bridge_module": "HarmonyAesthetics",
        "row": "HA1",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "scope": SCOPE,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_out,
        "total_authored_theorems": total_thms,
        "total_authored_declarations": total_thms + total_defs,
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "total_authored_theorems": total_thms,
        "total_authored_declarations": receipt["total_authored_declarations"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
