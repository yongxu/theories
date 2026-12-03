#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `AffectiveAttractorsCore.lean` (L1, 0-axiom)
and `AffectiveAttractorsPhaseTransitions.lean` (L2, standard Mathlib).

Zero bare `assert` statements; every invariant uses `require(...)`.
Audits:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`, preserving newlines).
2. Forbidden-token & multi-line import scanner (no `sorry`, `admit`, `axiom`, `unsafe`,
   `implemented_by`, `extern`, `native_decide`, `skipKernelTC`, `opaque`, `partial`).
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (0 errors, 0 warnings).
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   **transitive** `env.header.moduleData` DFS traversal (forbidding `Mathlib`/`QuantumOperatorLayer`/
   `UniversalKernel` anywhere in Core's transitive import closure!), `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, `isUnsafe`, and strict non-source-ranged inductive-parent /
   internal-splitter compiler-helper classification (handling kernel `ctor`/`recursor` kinds
   directly, while never granting helper allowance to any source-ranged `theorem`/`def`/`inductive`
   declaration or solely from missing decl range).
5. Frozen-path integrity check against `main` (handling git rename lines cleanly).
6. Execution of `test_affective_attractors_tampers.py` under `-O` unless `--skip-tampers` is passed.
7. Supports `--check-only` to validate live sources against the committed receipt WITHOUT overwriting
   `utc` (keeping `verify_citations.py`'s `receipt_sha256` invariant intact across reproduction runs).
"""
from __future__ import annotations

import argparse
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
FROZEN_PREFIXES = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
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

EXPECTED_CORE_THEOREMS = frozenset({
    "AffectiveAttractors.scalar_valence_insufficient_for_crossed_regimes",
    "AffectiveAttractors.complementary_affect_pair_refutes_monotone_scalar",
    "AffectiveAttractors.affective_mode_bank_sweet_spot",
    "AffectiveAttractors.affective_competing_clocks_exact_iff",
    "AffectiveAttractors.inhibitory_affect_pause_rescues_where_reflex_crashes",
    "AffectiveAttractors.affect_router_preserves_gfp_core",
    "AffectiveAttractors.coarse_affect_blinds_viability_core",
    "AffectiveAttractors.valence_orbit_shift",
    "AffectiveAttractors.reach_valence_iff_orbit",
    "AffectiveAttractors.live_guilt_orbit_succ",
    "AffectiveAttractors.passive_neglect_orbit_false",
    "AffectiveAttractors.toxic_shame_orbit_succ",
    "AffectiveAttractors.le_sub_of_add_le_constructive",
    "AffectiveAttractors.live_guilt_pullback_stays_viable_and_open",
    "AffectiveAttractors.sub_eq_zero_of_le_constructive",
    "AffectiveAttractors.sub_mul_eq_zero_of_pos",
    "AffectiveAttractors.toxic_shame_immune_rejection_drains_to_zero",
    "AffectiveAttractors.guilt_vs_toxic_shame_exact_separation",
    "AffectiveAttractors.toxic_shame_self_blinding_rewrite_wall",
    "AffectiveAttractors.affective_proxy_addiction_locks_outliving_loss",
    "AffectiveAttractors.affective_conflict_three_way_zhige_separation",
    "AffectiveAttractors.parochial_empathy_lacks_unrestricted",
    "AffectiveAttractors.cold_neutrality_lacks_care",
    "AffectiveAttractors.empathy_widening_via_standpoint_invariant",
    "AffectiveAttractors.affective_firewall1_finite_calm_never_certifies",
    "AffectiveAttractors.affective_firewall2_dynamics_never_entail_normative_care",
    "AffectiveAttractors.affective_core_master_theorem",
})

EXPECTED_PHASE_THEOREMS = frozenset({
    "AffectiveAttractorsDynamics.affective_bistable_trust_hysteresis",
    "AffectiveAttractorsDynamics.concrete_trust_hysteresis_witness",
    "AffectiveAttractorsDynamics.affective_escalation_vs_damped_zhige_dichotomy",
    "AffectiveAttractorsDynamics.forgiving_reconciliation_ppe_bifurcation",
    "AffectiveAttractorsDynamics.rigid_affect_freezes_under_context_drift",
    "AffectiveAttractorsDynamics.residual_affect_tracks_moving_context",
    "AffectiveAttractorsDynamics.affective_recalibration_sharp_dichotomy",
    "AffectiveAttractorsDynamics.play_curiosity_probing_vs_passive_blindness",
    "AffectiveAttractorsDynamics.anytime_affective_alarm_false_positive_bound",
    "AffectiveAttractorsDynamics.affective_phase_transitions_master_synthesis",
})


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments_lexical(src: str) -> str:
    """State-machine comment & string stripper preserving newlines in both comments and strings."""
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
    """Strict compiler-helper classification: kernel `ctor`/`recursor` kinds are handled directly;
    for all other declaration kinds (`theorem`, `def`, `inductive`, etc.), NEVER grants allowance
    to any source-ranged declaration (`has_decl_range=True`) and NEVER grants allowance solely
    from missing decl range."""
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
) -> dict:
    """Compile unmodified `source_path` to a temp `.olean`, then audit direct + transitive imports
    and every constant registered to `mod_name` via the Lean kernel."""
    with tempfile.TemporaryDirectory(prefix="_ea1_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        olean_path = tmp_dir / f"{mod_name}.olean"
        comp = run_lean_cmd(["-o", str(olean_path), str(source_path)])
        require(
            comp.returncode == 0,
            f"Compile failed for {source_path.name}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
        )
        require(
            "warning:" not in (comp.stdout + comp.stderr).lower(),
            f"Unexpected Lean warning in {source_path.name}:\n{comp.stdout}\n{comp.stderr}",
        )

        audit_driver = tmp_dir / f"{mod_name}EnvAudit.lean"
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
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=tmp_dir)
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
            parts = line.split("\t")
            require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, kind, name, has_dr_str, parent_ind_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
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
    proc_wt = subprocess.run(
        ["git", "status", "--porcelain"],
        cwd=str(REPO_ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    require(proc_wt.returncode == 0, f"git status failed: {proc_wt.stderr}")
    changed = set(line.strip() for line in proc.stdout.splitlines() if line.strip())
    for line in proc_wt.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    violations = [p for p in sorted(changed) if any(p.startswith(pref) for pref in FROZEN_PREFIXES)]
    require(not violations, f"Frozen paths modified: {violations}")
    return sorted(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_affective_attractors_tampers.py"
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
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution (marks tampers_checked=false)")
    ap.add_argument(
        "--check-only",
        action="store_true",
        help="Verify sources, kernel audit, tampers, and existing receipt match without overwriting receipt UTC",
    )
    args = ap.parse_args()

    core_path = HERE / "AffectiveAttractorsCore.lean"
    phase_path = HERE / "AffectiveAttractorsPhaseTransitions.lean"
    out_path = HERE / "affective-attractors-verification.json"
    require(core_path.exists(), f"Missing {core_path}")
    require(phase_path.exists(), f"Missing {phase_path}")

    check_frozen_untouched()
    scan_source(core_path, CORE_FORBIDDEN_IMPORTS)
    scan_source(phase_path, PHASE_FORBIDDEN_IMPORTS)

    core_audit = compile_and_audit_module(
        core_path,
        "AffectiveAttractorsCore",
        allowed_authored=frozenset(),
        allowed_compiler=frozenset({"propext"}),
        forbidden_imports=CORE_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_CORE_THEOREMS,
    )
    phase_audit = compile_and_audit_module(
        phase_path,
        "AffectiveAttractorsPhaseTransitions",
        allowed_authored=STANDARD_AXIOMS,
        allowed_compiler=STANDARD_AXIOMS,
        forbidden_imports=PHASE_FORBIDDEN_IMPORTS,
        expected_theorems=EXPECTED_PHASE_THEOREMS,
    )

    tampers_ok = False if args.skip_tampers else run_tampers()

    core_sha = sha256_file(core_path)
    phase_sha = sha256_file(phase_path)
    new_modules = {
        "AffectiveAttractorsCore": {
            "file": "affective-attractors/AffectiveAttractorsCore.lean",
            "sha256": core_sha,
            "axiom_policy": "zero-axiom-authored (Std transitive import via GenerativeCore; compiler .mk.injEq reported transparently; zero transitive Mathlib)",
            **core_audit,
        },
        "AffectiveAttractorsPhaseTransitions": {
            "file": "affective-attractors/AffectiveAttractorsPhaseTransitions.lean",
            "sha256": phase_sha,
            "axiom_policy": "standard-mathlib",
            **phase_audit,
        },
    }
    source_paths = {
        "AffectiveAttractors": "affective-attractors/AffectiveAttractorsCore.lean",
        "AffectiveAttractorsCore": "affective-attractors/AffectiveAttractorsCore.lean",
        "AffectiveAttractorsPhaseTransitions": "affective-attractors/AffectiveAttractorsPhaseTransitions.lean",
    }
    source_sha256 = {
        "AffectiveAttractors": core_sha,
        "AffectiveAttractorsCore": core_sha,
        "AffectiveAttractorsPhaseTransitions": phase_sha,
    }

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("modules") == new_modules, "Committed receipt modules differ from live kernel audit")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "frozen_paths_checked_untouched": True,
            "tampers_checked": tampers_ok,
            "core_authored_theorems": core_audit["authored_theorem_count"],
            "core_authored_axioms": core_audit["authored_union_axioms"],
            "phase_authored_theorems": phase_audit["authored_theorem_count"],
            "phase_authored_axioms": phase_audit["authored_union_axioms"],
            "total_authored_theorems": core_audit["authored_theorem_count"] + phase_audit["authored_theorem_count"],
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "AffectiveAttractors",
        "bridge_module": "AffectiveAttractors",
        "row": "EA1",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_paths_checked_untouched": True,
        "tampers_checked": tampers_ok,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": new_modules,
        "total_authored_theorems": core_audit["authored_theorem_count"] + phase_audit["authored_theorem_count"],
        "total_authored_declarations": (
            core_audit["authored_theorem_count"]
            + core_audit["authored_def_and_type_count"]
            + phase_audit["authored_theorem_count"]
            + phase_audit["authored_def_and_type_count"]
        ),
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "frozen_paths_checked_untouched": receipt["frozen_paths_checked_untouched"],
        "tampers_checked": receipt["tampers_checked"],
        "core_authored_theorems": core_audit["authored_theorem_count"],
        "core_authored_axioms": core_audit["authored_union_axioms"],
        "core_compiler_helpers_with_axioms": core_audit["compiler_helpers_with_axioms"],
        "phase_authored_theorems": phase_audit["authored_theorem_count"],
        "phase_authored_axioms": phase_audit["authored_union_axioms"],
        "total_authored_theorems": receipt["total_authored_theorems"],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
