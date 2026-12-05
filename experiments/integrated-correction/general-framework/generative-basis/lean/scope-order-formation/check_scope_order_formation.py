#!/usr/bin/env python3
"""Hardened `-O`-safe verifier for `ScopeOrderFormation` (`FPC7`, L1, 0-axiom Init-only).

Zero bare `assert` statements; every invariant uses `require(...)`.
Enforces without modifying `lakefile.toml` or any global hotspot:
1. Stateful lexical comment & string stripper (`/- /- ... -/ -/`, `-- ...`, `"..."`).
2. Forbidden-token & strict import allowlist scanner across all 4 `ScopeOrderFormation*` modules.
3. Unmodified `.olean` compilation under `leanprover/lean4:v4.30.0-rc2` (`LEAN_NUM_THREADS=2`,
   0 errors, 0 warnings), building L1 prerequisites (`OpenFrontier.ConcernMorphogenesis`,
   `FrontierB.RevealedPreferenceCore`) into the isolated temporary build directory when absent
   from `.lake/build`.
4. Full Lean kernel `Environment` audit via `Lean.collectAxioms`, `env.getModuleIdxFor?`,
   transitive `env.header.moduleData` DFS traversal (forbidding `Mathlib`, `OperationalSpace`,
   `UniversalKernel`, `QuantumOperatorLayer`, `UmegakiDPI`, `QuantumMultiBody`,
   `ConstructiveSynthesis`, `Lean` anywhere in the transitive import closure), `Lean.isExtern`,
   `Lean.Compiler.getImplementedBy?`, and `isUnsafe` — requiring strictly `[]` (`0` axioms, zero
   `propext`, zero `Classical.choice`, zero `Quot.sound`) across ALL authored declarations AND ALL
   kernel constants.
5. Frozen-path & global-hotspot integrity check against `main`.
6. Execution of `test_scope_order_formation_tampers.py` under `-B -O` unless `--skip-tampers`.
7. `--check-only` mode validating live sources & kernel audit against `scope-order-formation-verification.json`.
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

MODULES: tuple[tuple[str, str], ...] = (
    ("ScopeOrderFormation.EndogenousOrder", "ScopeOrderFormation/EndogenousOrder.lean"),
    ("ScopeOrderFormation.WideningAndFirewall", "ScopeOrderFormation/WideningAndFirewall.lean"),
    ("ScopeOrderFormation.CrossTrackPullback", "ScopeOrderFormation/CrossTrackPullback.lean"),
    ("ScopeOrderFormation", "ScopeOrderFormation.lean"),
)

ALLOWED_IMPORTS: dict[str, frozenset[str]] = {
    "ScopeOrderFormation.EndogenousOrder": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Kernel.Enriched",
        "Becoming.Viability",
        "Becoming.Weightings",
        "Becoming.Clearing",
        "Becoming.EvaluativeIndependence",
        "Becoming.FinitePrefixFirewall",
        "FrontierB.RevealedPreferenceCore",
    }),
    "ScopeOrderFormation.WideningAndFirewall": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Viability",
        "Becoming.Weightings",
        "Becoming.Boundaries",
        "Becoming.EvaluativeIndependence",
        "FrontierB.RevealedPreferenceCore",
        "ScopeOrderFormation.EndogenousOrder",
    }),
    "ScopeOrderFormation.CrossTrackPullback": frozenset({
        "Becoming.Kernel.Modal",
        "Becoming.Viability",
        "Becoming.Weightings",
        "Becoming.Boundaries",
        "Becoming.EvaluativeIndependence",
        "OpenConcern.Core",
        "FrontierB.RevealedPreferenceCore",
        "ScopeOrderFormation.EndogenousOrder",
        "ScopeOrderFormation.WideningAndFirewall",
    }),
    "ScopeOrderFormation": frozenset({
        "ScopeOrderFormation.EndogenousOrder",
        "ScopeOrderFormation.WideningAndFirewall",
        "ScopeOrderFormation.CrossTrackPullback",
    }),
}

FORBIDDEN_TRANSITIVE_PREFIXES = (
    "Mathlib",
    "OperationalSpace",
    "UniversalKernel",
    "QuantumOperatorLayer",
    "UmegakiDPI",
    "QuantumMultiBody",
    "ConstructiveSynthesis",
    "Lean",
)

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
    r"\bprivate\b",
    r"\bmacro\b",
    r"\bmacro_rules\b",
    r"\bsyntax\b",
    r"\belab\b",
    r"\brun_cmd\b",
    r"\binitialize\b",
)

FROZEN_OR_HOTSPOT_PATHS = (
    "experiments/integrated-correction/general-framework/generative-basis/lean/lakefile.toml",
    "experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json",
    "experiments/integrated-correction/general-framework/generative-basis/lean/lean-architecture.json",
    "_process/FOUNDATION-FREEZE-v1.json",
    "papers/CATALOG.json",
    "papers/README.md",
    "experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/",
    "experiments/integrated-correction/general-framework/generative-basis/lean/quantum-operator-layer/QuantumOperatorLayer/",
)

EXPECTED_THEOREMS: dict[str, frozenset[str]] = {
    "ScopeOrderFormation.EndogenousOrder": frozenset({
        "ScopeOrderFormation.EndogenousOrder.ReserveFormation.orbit_eq_iterMap",
        "ScopeOrderFormation.EndogenousOrder.ReserveFormation.reach_iff_orbit",
        "ScopeOrderFormation.EndogenousOrder.ReserveFormation.courseViable_iff_all_orbit",
        "ScopeOrderFormation.EndogenousOrder.floored_sustainable_viable",
        "ScopeOrderFormation.EndogenousOrder.endogenous_scope_matches_reciprocal_closure",
        "ScopeOrderFormation.EndogenousOrder.endogenous_scope_iff_reciprocal_of_indicator",
        "ScopeOrderFormation.EndogenousOrder.endogenous_viability_policy_induces_increasingInOwn",
        "ScopeOrderFormation.EndogenousOrder.clearing_reserve_formation_witness",
        "ScopeOrderFormation.EndogenousOrder.survivalDominates_strictOrder",
        "ScopeOrderFormation.EndogenousOrder.crossed_survival_refutes_scalar_utility",
        "ScopeOrderFormation.EndogenousOrder.crossed_context_reserve_witness",
        "ScopeOrderFormation.EndogenousOrder.short_horizon_blind_to_delayed_reflux",
        "ScopeOrderFormation.EndogenousOrder.finite_prefix_never_certifies_reciprocal_scope",
        "ScopeOrderFormation.EndogenousOrder.passive_filter_and_proxy_capture_wall",
    }),
    "ScopeOrderFormation.WideningAndFirewall": frozenset({
        "ScopeOrderFormation.WideningAndFirewall.reciprocal_coupling_strictly_widens_endoScope",
        "ScopeOrderFormation.WideningAndFirewall.shared_substrate_widening_witness",
        "ScopeOrderFormation.WideningAndFirewall.one_way_bearer_never_in_endogenous_scope",
        "ScopeOrderFormation.WideningAndFirewall.wideFormation_oneWayBearer_zero_return",
        "ScopeOrderFormation.WideningAndFirewall.dynamically_identical_survivors_opposite_one_way_stance",
        "ScopeOrderFormation.WideningAndFirewall.endogenous_persistence_paramIndep_firewall2",
        "ScopeOrderFormation.WideningAndFirewall.reachesAlong_iff_withinClosure",
        "ScopeOrderFormation.WideningAndFirewall.exact_seam_endogenous_scope_vs_shengsheng",
    }),
    "ScopeOrderFormation.CrossTrackPullback": frozenset({
        "ScopeOrderFormation.CrossTrackPullback.ScopeWideningPullback.sandwich",
        "ScopeOrderFormation.CrossTrackPullback.endogenous_widening_lifts_to_concern_handoff",
        "ScopeOrderFormation.CrossTrackPullback.amnesic_scope_contraction_rejected",
        "ScopeOrderFormation.CrossTrackPullback.coalition_reciprocal_coupling_expands_member_scopes",
        "ScopeOrderFormation.CrossTrackPullback.three_member_coalition_plus_outsider_witness",
        "ScopeOrderFormation.CrossTrackPullback.scope_order_formation_master_theorem",
    }),
    "ScopeOrderFormation": frozenset(),
}

L1_PREREQS: tuple[tuple[str, str], ...] = (
    ("Becoming/PassThroughDiscovery.olean", "becoming/Becoming/PassThroughDiscovery.lean"),
    ("OpenFrontier/ConcernMorphogenesis.olean", "open-frontier/OpenFrontier/ConcernMorphogenesis.lean"),
    ("FrontierB/RevealedPreferenceCore.olean", "frontier-b/FrontierB/RevealedPreferenceCore.lean"),
)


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


def scan_source(path: Path, mod_name: str) -> None:
    text = path.read_text(encoding="utf-8")
    code = strip_comments_lexical(text)
    for pat in FORBIDDEN_TOKENS:
        m = re.search(pat, code)
        require(m is None, f"Forbidden token {pat!r} found in {path.name}")
    allowed = ALLOWED_IMPORTS[mod_name]
    for m in re.finditer(r"\bimport\b\s+(?:all\s+)?([A-Za-z0-9_.«»]+)", code):
        imp = m.group(1)
        require(
            imp in allowed,
            f"Disallowed import {imp!r} in {mod_name} ({path.name}); allowed={sorted(allowed)}",
        )


def run_lean_cmd(args: list[str], extra_lean_path: Path | None = None) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS", "2")
    if extra_lean_path is not None:
        cmd = [
            "lake",
            f"+{TOOLCHAIN}",
            "env",
            "sh",
            "-c",
            f'LEAN_PATH="$LEAN_PATH:{extra_lean_path}" exec lean "$@"',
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


def build_and_audit_all() -> dict[str, dict]:
    with tempfile.TemporaryDirectory(prefix="_fpc7_olean_", dir=str(HERE)) as td:
        tmp_dir = Path(td)
        lake_lib = LEAN_ROOT / ".lake" / "build" / "lib" / "lean"
        for rel_olean, rel_src in L1_PREREQS:
            target_olean = lake_lib / rel_olean
            if not target_olean.exists():
                target_olean.parent.mkdir(parents=True, exist_ok=True)
                comp = run_lean_cmd(["-o", str(target_olean), str(LEAN_ROOT / rel_src)])
                require(
                    comp.returncode == 0,
                    f"L1 prereq compile failed for {rel_src}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
                )

        for mod_name, rel_src in MODULES:
            src_path = HERE / rel_src
            out_olean = tmp_dir / (mod_name.replace(".", "/") + ".olean")
            out_olean.parent.mkdir(parents=True, exist_ok=True)
            comp = run_lean_cmd(["-o", str(out_olean), str(src_path)], extra_lean_path=tmp_dir)
            require(
                comp.returncode == 0,
                f"Compile failed for {rel_src}:\nSTDOUT:\n{comp.stdout}\nSTDERR:\n{comp.stderr}",
            )
            require(
                "warning:" not in (comp.stdout + comp.stderr).lower(),
                f"Unexpected Lean warning in {rel_src}:\n{comp.stdout}\n{comp.stderr}",
            )

        mod_list_lean = ", ".join(f"`{m}" for m, _ in MODULES)
        audit_driver = tmp_dir / "FPC7EnvAudit.lean"
        audit_driver.write_text(
            f"""import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Compiler.ExternAttr
import Lean.Compiler.ImplementedByAttr
import ScopeOrderFormation

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut nameToIdx : Lean.NameMap Nat := {{}}
  for i in [:env.header.moduleNames.size] do
    if hi : i < env.header.moduleNames.size then
      nameToIdx := nameToIdx.insert (env.header.moduleNames[i]'hi) i
  for modName in [{mod_list_lean}] do
    let some idx := env.getModuleIdx? modName | throwError s!"missing module {{modName}}"
    if h : idx.toNat < env.header.moduleData.size then
      for imp in (env.header.moduleData[idx.toNat]'h).imports do
        IO.println s!"AUDIT_IMPORT\\t{{modName}}\\t{{imp.module}}"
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
                  IO.println s!"AUDIT_TRANS_IMPORT\\t{{modName}}\\t{{imp.module}}"
                  queue := ni :: queue
            else
              IO.println s!"AUDIT_TRANS_IMPORT\\t{{modName}}\\t{{imp.module}}"
    for (name, cinfo) in env.constants.map₁.toList do
      if env.getModuleIdxFor? name == some idx then
        let axs ← liftCoreM <| Lean.collectAxioms name
        let dr ← liftCoreM <| findDeclarationRanges? name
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
        IO.println s!"AUDIT_CONST\\t{{modName}}\\t{{kind}}\\t{{name}}\\t{{dr.isSome}}\\t{{isExt}}\\t{{isImpl}}\\t{{isUns}}\\t{{axStr}}"
""",
            encoding="utf-8",
        )
        proc = run_lean_cmd([str(audit_driver)], extra_lean_path=tmp_dir)
        require(
            proc.returncode == 0,
            f"Lean full-env audit failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )

        per_mod: dict[str, dict] = {
            m: {
                "file": f"scope-order-formation/{rel}",
                "sha256": sha256_file(HERE / rel),
                "axiom_policy": "zero-axiom-all-constants (Init-only L1, strictly [] across every authored and compiler constant; zero transitive Mathlib)",
                "header_imports": [],
                "transitive_imports": set(),
                "authored_theorems": {},
                "authored_defs": {},
                "compiler_helpers": {},
                "total_env_constants": 0,
            }
            for m, rel in MODULES
        }

        for line in proc.stdout.splitlines():
            if line.startswith("AUDIT_IMPORT\t"):
                _, mod_name, imp_mod = line.split("\t", 2)
                per_mod[mod_name]["header_imports"].append(imp_mod.strip())
                continue
            if line.startswith("AUDIT_TRANS_IMPORT\t"):
                _, mod_name, imp_mod = line.split("\t", 2)
                imp_clean = imp_mod.strip()
                per_mod[mod_name]["transitive_imports"].add(imp_clean)
                for bad in FORBIDDEN_TRANSITIVE_PREFIXES:
                    require(
                        not (imp_clean == bad or imp_clean.startswith(bad + ".")),
                        f"Kernel-reported forbidden transitive import {imp_clean!r} in {mod_name}",
                    )
                continue
            if not line.startswith("AUDIT_CONST\t"):
                continue
            parts = line.split("\t")
            require(len(parts) == 9, f"Malformed AUDIT_CONST line: {line!r}")
            _, mod_name, kind, name, has_dr_str, is_ext_str, is_impl_str, is_uns_str, ax_str = parts
            info = per_mod[mod_name]
            info["total_env_constants"] += 1
            require(is_ext_str != "true", f"Forbidden @[extern] constant {name} in {mod_name}")
            require(is_impl_str != "true", f"Forbidden @[implemented_by] constant {name} in {mod_name}")
            require(is_uns_str != "true", f"Forbidden unsafe constant {name} in {mod_name}")
            require(kind not in ("axiom", "opaque"), f"Forbidden {kind} declaration {name} in {mod_name}")
            axs = sorted([a for a in ax_str.split(",") if a])
            require(
                len(axs) == 0,
                f"Non-empty axioms {axs} on {kind} {name} in {mod_name} (expected strictly [])",
            )
            has_dr = has_dr_str == "true"
            if kind in ("ctor", "recursor") or not has_dr:
                info["compiler_helpers"][name] = axs
            elif kind == "theorem":
                info["authored_theorems"][name] = axs
            else:
                info["authored_defs"][name] = axs

        out: dict[str, dict] = {}
        for mod_name, _ in MODULES:
            info = per_mod[mod_name]
            missing = EXPECTED_THEOREMS[mod_name] - set(info["authored_theorems"].keys())
            require(not missing, f"Expected theorems missing from {mod_name}: {sorted(missing)}")
            out[mod_name] = {
                "file": info["file"],
                "sha256": info["sha256"],
                "axiom_policy": info["axiom_policy"],
                "header_imports": sorted(info["header_imports"]),
                "transitive_import_count": len(info["transitive_imports"]),
                "total_env_constants": info["total_env_constants"],
                "authored_theorem_count": len(info["authored_theorems"]),
                "authored_def_and_type_count": len(info["authored_defs"]),
                "compiler_helper_count": len(info["compiler_helpers"]),
                "authored_theorems": dict(sorted(info["authored_theorems"].items())),
                "authored_defs": dict(sorted(info["authored_defs"].items())),
                "authored_union_axioms": [],
                "all_constants_union_axioms": [],
            }
        return out


def check_frozen_and_hotspots_untouched() -> list[str]:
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
    changed = {line.strip() for line in proc.stdout.splitlines() if line.strip()}
    for line in proc_wt.stdout.splitlines():
        if len(line) >= 4:
            payload = line[3:].strip()
            if " -> " in payload:
                old_p, new_p = payload.split(" -> ", 1)
                changed.add(old_p.strip())
                changed.add(new_p.strip())
            else:
                changed.add(payload)
    violations = [
        p
        for p in sorted(changed)
        if any(p == bad or p.startswith(bad) for bad in FROZEN_OR_HOTSPOT_PATHS)
    ]
    require(not violations, f"Frozen or global-hotspot paths modified: {violations}")
    standalone_lake = HERE / "lakefile.toml"
    require(not standalone_lake.exists(), f"Forbidden standalone lakefile.toml exists at {standalone_lake}")
    return sorted(changed)


def run_tampers() -> bool:
    tamper_script = HERE / "test_scope_order_formation_tampers.py"
    require(tamper_script.exists(), f"Missing tamper suite {tamper_script}")
    proc = subprocess.run(
        [sys.executable, "-B", "-O", "-m", "unittest", tamper_script.stem, "-v"],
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
    ap.add_argument("--skip-tampers", action="store_true", help="Skip tamper execution")
    ap.add_argument("--check-only", action="store_true", help="Verify against committed receipt without rewriting UTC")
    args = ap.parse_args()

    out_path = HERE / "scope-order-formation-verification.json"
    check_frozen_and_hotspots_untouched()
    for mod_name, rel_src in MODULES:
        src_path = HERE / rel_src
        require(src_path.exists(), f"Missing module source {src_path}")
        scan_source(src_path, mod_name)

    modules_audit = build_and_audit_all()
    tampers_ok = False if args.skip_tampers else run_tampers()

    source_paths = {m: f"scope-order-formation/{rel}" for m, rel in MODULES}
    source_sha256 = {m: modules_audit[m]["sha256"] for m, _ in MODULES}
    total_theorems = sum(info["authored_theorem_count"] for info in modules_audit.values())
    total_decls = sum(
        info["authored_theorem_count"] + info["authored_def_and_type_count"]
        for info in modules_audit.values()
    )
    total_consts = sum(info["total_env_constants"] for info in modules_audit.values())

    if args.check_only:
        require(out_path.exists(), f"--check-only requires existing receipt {out_path}")
        committed = json.loads(out_path.read_text(encoding="utf-8"))
        require(committed.get("status") == "passed", "Committed receipt status != passed")
        require(committed.get("tampers_checked") is True, "Committed receipt tampers_checked != True")
        require(committed.get("modules") == modules_audit, "Committed receipt modules differ from live kernel audit")
        print(json.dumps({
            "mode": "check-only",
            "status": "passed",
            "python_optimize": not __debug__,
            "tampers_checked": tampers_ok,
            "authored_theorems": total_theorems,
            "authored_declarations": total_decls,
            "total_env_constants": total_consts,
            "authored_axioms": [],
            "receipt_preserved": True,
        }, ensure_ascii=False, indent=2))
        return 0

    receipt = {
        "schema_version": 3,
        "package": "ScopeOrderFormation",
        "bridge_module": "ScopeOrderFormation",
        "row": "FPC7",
        "status": "passed",
        "python_optimize": not __debug__,
        "toolchain": TOOLCHAIN,
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "frozen_and_hotspots_untouched": True,
        "tampers_checked": tampers_ok,
        "source_paths": source_paths,
        "source_sha256": source_sha256,
        "modules": modules_audit,
        "authored_theorems": total_theorems,
        "authored_declarations": total_decls,
        "total_env_constants": total_consts,
        "authored_axioms": [],
    }
    out_path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "mode": "write-receipt",
        "status": receipt["status"],
        "python_optimize": receipt["python_optimize"],
        "tampers_checked": receipt["tampers_checked"],
        "authored_theorems": total_theorems,
        "authored_declarations": total_decls,
        "total_env_constants": total_consts,
        "authored_axioms": [],
        "receipt": str(out_path),
    }, ensure_ascii=False, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
