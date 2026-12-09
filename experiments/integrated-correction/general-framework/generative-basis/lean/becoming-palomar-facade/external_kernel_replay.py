#!/usr/bin/env python3
"""External kernel replay and independent fresh-process Lean kernel replay verifier.

1. Discovers external verification binaries on PATH using `shutil.which`:
   `lean4export`, `nanoda_bin`, `con-leche`, `con-ron`, `comparator`.
   Honestly records `not_installed` for any missing binary and never fabricates
   an external replay result.
2. When `comparator` and/or `lean4export` + (`nanoda_bin` | `con-leche` | `con-ron`)
   are installed on PATH, executes them against an isolated Challenge/Solution staging.
3. Always executes an independent fresh-process Lean 4.30.0-rc2 kernel replay
   (`lean --stdin`) that loads compiled `BecomingPalomarChallenge.olean` and
   `BecomingPalomarFacade.olean` in separate `Environment`s and checks for all 14
   `BecomingPalomar.*` theorems:
     - `Lean.Kernel.check` on every proof term
     - `Lean.Kernel.isDefEq` and `Meta.isDefEq` against `Challenge.lean.template`
     - `Lean.collectAxioms` matches `comparator.json` `permitted_axioms` (`[]`)
     - transitive proof closure contains zero `sorryAx` and zero `.axiomInfo` constants
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
COMPARATOR_JSON = HERE / "comparator.json"
REPLAY_RECEIPT_JSON = HERE / "external-kernel-replay.json"

EXTERNAL_BINARIES = (
    ("lean4export", "lean4export"),
    ("nanoda_bin", "nanoda_bin"),
    ("con_leche", "con-leche"),
    ("con_ron", "con-ron"),
    ("comparator", "comparator"),
)

EPISTEMIC_BOUNDARIES = {
    "verify_non_entailment": {
        "symbol": "验 ⊭",
        "code": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "statement": (
            "Kernel replay (fresh Lean kernel or external kernel) establishes formal "
            "type-checking and Challenge-to-Solution definitional equality; finite logs "
            "never certify empirical premise satisfaction."
        ),
    },
    "ought_non_entailment": {
        "symbol": "独 ⊭",
        "code": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "statement": (
            "Purely dynamical theorems replayed by the kernel do not entail normative "
            "choices without an explicit normative stance."
        ),
    },
}


def _load_cbpf():
    if str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    import check_becoming_palomar_facade as cbpf  # noqa: E402
    return cbpf


def discover_external_binaries() -> tuple[dict[str, str], dict[str, str | None]]:
    status: dict[str, str] = {}
    resolved: dict[str, str | None] = {}
    for key, exe in EXTERNAL_BINARIES:
        found = shutil.which(exe)
        status[key] = "installed" if found else "not_installed"
        resolved[key] = found
    return status, resolved


def _build_fresh_replay_script(theorem_names: list[str], permitted_axioms: list[str]) -> str:
    lean_names = ",\n    ".join(f"`{name}" for name in theorem_names)
    perm_names = ", ".join(f'"{a}"' for a in permitted_axioms)
    return f"""import Lean
open Lean

partial def collectProjNames (e : Expr) (acc : NameSet) : NameSet :=
  match e with
  | .app f a => collectProjNames a (collectProjNames f acc)
  | .lam _ t b _ => collectProjNames b (collectProjNames t acc)
  | .forallE _ t b _ => collectProjNames b (collectProjNames t acc)
  | .letE _ t v b _ => collectProjNames b (collectProjNames v (collectProjNames t acc))
  | .mdata _ inner => collectProjNames inner acc
  | .proj t _ inner => collectProjNames inner (acc.insert t)
  | _ => acc

def exprRefs (e : Expr) : Array Name := Id.run do
  let mut s : NameSet := {{}}
  for c in e.getUsedConstants do
    s := s.insert c
  s := collectProjNames e s
  let mut out : Array Name := #[]
  for c in s do
    out := out.push c
  return out

def directRefs (ci : ConstantInfo) : Array Name :=
  let tRefs := exprRefs ci.type
  let vRefs := match ci with
    | .defnInfo v => exprRefs v.value
    | .thmInfo v => exprRefs v.value
    | .opaqueInfo v => exprRefs v.value
    | .inductInfo v => v.ctors.toArray
    | .ctorInfo v => #[v.induct]
    | .recInfo v =>
      let ruleRefs := v.rules.toArray.foldl (fun acc r => acc ++ exprRefs r.rhs) #[]
      v.all.toArray ++ ruleRefs
    | _ => #[]
  tRefs ++ vRefs

def replayMain : IO Unit := do
  initSearchPath (← findSysroot)
  let envChal ← importModules #[{{ module := `BecomingPalomarChallenge }}] {{}} 0
  let envSol ← importModules #[{{ module := `BecomingPalomarFacade }}] {{}} 0
  let targets : Array Name := #[
    {lean_names}
  ]
  let permitted : Array String := #[{perm_names}]
  let ctx : Core.Context := {{ fileName := "<fresh-kernel-replay>", fileMap := default }}

  let action : CoreM Unit := do
    let env ← getEnv
    for n in targets do
      match envChal.find? n, env.find? n with
      | none, _ =>
        IO.println (Json.mkObj [("kind", Json.str "error"), ("message", Json.str s!"Missing in Challenge: {{n}}")] |>.compress)
      | _, none =>
        IO.println (Json.mkObj [("kind", Json.str "error"), ("message", Json.str s!"Missing in Solution: {{n}}")] |>.compress)
      | some ciC, some ciS =>
        let lvlMatch := ciC.levelParams == ciS.levelParams
        let axs := (← collectAxioms n).toList.map (·.toString)
        let axOk := axs.all (fun a => permitted.contains a)
        let metaDefEq ← (Meta.isDefEq ciC.type ciS.type : Meta.MetaM Bool).run'
        let (isThm, kCheckOk, kTypeDefEq, kProofDefEq, errMsg) ← match ciS with
          | .thmInfo v =>
            match Kernel.check env {{}} v.value with
            | .error e =>
              let msg ← e.toMessageData (← getOptions) |>.toString
              pure (true, false, false, false, msg)
            | .ok infTy =>
              let k1 := match Kernel.isDefEq env {{}} ciC.type ciS.type with
                | .ok b => b
                | .error _ => false
              let k2 := match Kernel.isDefEq env {{}} infTy ciC.type with
                | .ok b => b
                | .error _ => false
              pure (true, true, k1, k2, "")
          | _ =>
            pure (false, false, false, false, "not a theorem declaration")
        IO.println (Json.mkObj [
          ("kind", Json.str "theorem_replay"),
          ("name", Json.str n.toString),
          ("is_theorem", Json.bool isThm),
          ("level_params_match", Json.bool lvlMatch),
          ("meta_is_def_eq", Json.bool metaDefEq),
          ("kernel_check_ok", Json.bool kCheckOk),
          ("kernel_type_is_def_eq", Json.bool kTypeDefEq),
          ("kernel_proof_is_def_eq", Json.bool kProofDefEq),
          ("axioms", Json.arr (axs.toArray.map Json.str)),
          ("axioms_permitted", Json.bool axOk),
          ("error", Json.str errMsg)
        ] |>.compress)

    -- Transitive closure scan for sorryAx or AxiomInfo
    let mut queue := targets
    let mut visited : Std.HashSet Name := {{}}
    let mut qi : Nat := 0
    let mut sorryFound := false
    let mut axiomInfos : Array String := #[]
    while qi < queue.size do
      let n := queue[qi]!
      qi := qi + 1
      if visited.contains n then
        continue
      visited := visited.insert n
      if n == `sorryAx then
        sorryFound := true
      let some ci := env.find? n | continue
      match ci with
      | .axiomInfo _ => axiomInfos := axiomInfos.push n.toString
      | _ => pure ()
      for r in directRefs ci do
        if !visited.contains r then
          queue := queue.push r
    IO.println (Json.mkObj [
      ("kind", Json.str "closure_audit"),
      ("visited_constants", Json.num visited.size),
      ("sorry_ax_found", Json.bool sorryFound),
      ("axiom_info_constants", Json.arr (axiomInfos.map Json.str))
    ] |>.compress)

  let (_, _) ← action.toIO ctx {{ env := envSol }}

#eval replayMain
"""


def _run_installed_external_tools(
    pkg_dir: Path,
    out_dir: Path,
    env: dict[str, str],
    comp_data: dict,
    resolved: dict[str, str | None],
) -> tuple[bool, dict[str, str], list[str]]:
    """Run external kernel checkers if installed on PATH."""
    results: dict[str, str] = {}
    errors: list[str] = []
    executed_any = False

    theorem_names = list(comp_data.get("theorem_names", []))
    comp_exe = resolved.get("comparator")
    if comp_exe:
        executed_any = True
        stage = out_dir / "comparator_stage"
        stage.mkdir(parents=True, exist_ok=True)
        (stage / "Challenge.lean").write_text(
            (pkg_dir / "Challenge.lean.template").read_text(encoding="utf-8"),
            encoding="utf-8",
        )
        shutil.copy2(pkg_dir / "BecomingPalomarFacade.lean", stage / "BecomingPalomarFacade.lean")
        stage_comp = dict(comp_data)
        stage_comp["challenge_module"] = "Challenge"
        (stage / "comparator.json").write_text(json.dumps(stage_comp, indent=2), encoding="utf-8")
        proc = subprocess.run(
            [comp_exe],
            cwd=str(stage),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc.returncode == 0:
            results["comparator"] = "passed"
        else:
            msg = proc.stderr.strip() or proc.stdout.strip() or f"exit {proc.returncode}"
            results["comparator"] = f"failed: {msg}"
            errors.append(f"comparator failed: {msg}")
    else:
        results["comparator"] = "skipped_not_installed"

    export_exe = resolved.get("lean4export")
    kernel_exes = [
        (k, resolved.get(k))
        for k in ("nanoda_bin", "con_leche", "con_ron")
        if resolved.get(k)
    ]
    if export_exe and kernel_exes:
        export_file = out_dir / "BecomingPalomarFacade.export"
        proc_exp = subprocess.run(
            [export_exe, "BecomingPalomarFacade", "--", *theorem_names],
            cwd=str(out_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc_exp.returncode != 0:
            msg = proc_exp.stderr.strip() or proc_exp.stdout.strip() or f"exit {proc_exp.returncode}"
            results["lean4export"] = f"failed: {msg}"
            errors.append(f"lean4export failed: {msg}")
        else:
            export_file.write_text(proc_exp.stdout, encoding="utf-8")
            results["lean4export"] = "passed"
            for key, exe_path in kernel_exes:
                executed_any = True
                if exe_path is None:
                    continue
                proc_k = subprocess.run(
                    [exe_path, str(export_file)],
                    cwd=str(out_dir),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                if proc_k.returncode == 0:
                    results[key] = "passed"
                else:
                    msg = proc_k.stderr.strip() or proc_k.stdout.strip() or f"exit {proc_k.returncode}"
                    results[key] = f"failed: {msg}"
                    errors.append(f"{key} replay failed: {msg}")
    else:
        if not export_exe:
            results["lean4export"] = "skipped_not_installed"
        for key in ("nanoda_bin", "con_leche", "con_ron"):
            if resolved.get(key) is None:
                results[key] = "skipped_not_installed"
            elif key not in results:
                results[key] = "skipped_missing_lean4export"

    return executed_any, results, errors


def run_external_replay(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    prepped_deps_dir: Path | None = None,
    write_receipt: bool = True,
) -> dict:
    errors: list[str] = []
    comp_path = pkg_dir / "comparator.json"
    if not comp_path.is_file():
        comp_path = COMPARATOR_JSON
    if not comp_path.is_file():
        return {"status": "failed", "errors": ["Missing comparator.json"]}

    comp_data = json.loads(comp_path.read_text(encoding="utf-8"))
    theorem_names: list[str] = list(comp_data.get("theorem_names", []))
    permitted_axioms: list[str] = list(comp_data.get("permitted_axioms", []))

    sol_path = pkg_dir / "BecomingPalomarFacade.lean"
    tmpl_path = pkg_dir / "Challenge.lean.template"
    if not sol_path.is_file():
        return {"status": "failed", "errors": ["Missing BecomingPalomarFacade.lean"]}
    if not tmpl_path.is_file():
        return {"status": "failed", "errors": ["Missing Challenge.lean.template"]}

    ext_status, resolved = discover_external_binaries()
    cbpf = _load_cbpf()
    stdlib_dir = cbpf.find_lean_stdlib_dir(lean_bin)

    with tempfile.TemporaryDirectory(prefix="afp1_replay_") as tmp:
        out_dir = Path(tmp)
        if prepped_deps_dir is not None and prepped_deps_dir.is_dir():
            shutil.copytree(prepped_deps_dir, out_dir, dirs_exist_ok=True)
        else:
            dep_errors = cbpf.prepare_becoming_deps(pkg_dir, out_dir, lean_bin, becoming_oleans, stdlib_dir)
            if dep_errors:
                return {"status": "failed", "errors": dep_errors}

        path_parts = [str(out_dir)]
        if stdlib_dir is not None:
            path_parts.append(str(stdlib_dir))
        env = dict(os.environ)
        env["LEAN_PATH"] = os.pathsep.join(path_parts)
        env["LEAN_NUM_THREADS"] = "1"

        sol_olean = out_dir / "BecomingPalomarFacade.olean"
        proc_sol = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(sol_olean), str(sol_path)],
            cwd=str(pkg_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc_sol.returncode != 0:
            return {
                "status": "failed",
                "errors": [f"Solution compile failed: {proc_sol.stderr.strip() or proc_sol.stdout.strip()}"],
            }

        chal_src = out_dir / "BecomingPalomarChallenge.lean"
        chal_src.write_text(tmpl_path.read_text(encoding="utf-8"), encoding="utf-8")
        chal_olean = out_dir / "BecomingPalomarChallenge.olean"
        proc_chal = subprocess.run(
            [lean_bin, "-DwarningAsError=false", "-o", str(chal_olean), str(chal_src)],
            cwd=str(out_dir),
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc_chal.returncode != 0:
            return {
                "status": "failed",
                "errors": [f"Challenge compile failed: {proc_chal.stderr.strip() or proc_chal.stdout.strip()}"],
            }

        ext_executed, ext_results, ext_errors = _run_installed_external_tools(
            pkg_dir, out_dir, env, comp_data, resolved
        )
        errors.extend(ext_errors)

        replay_script = _build_fresh_replay_script(theorem_names, permitted_axioms)
        proc_replay = subprocess.run(
            [lean_bin, "--stdin"],
            cwd=str(out_dir),
            env=env,
            input=replay_script,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc_replay.returncode != 0:
            errors.append(
                f"Fresh-process Lean replay failed: {proc_replay.stderr.strip() or proc_replay.stdout.strip()}"
            )
            return {"status": "failed", "errors": errors}

    theorem_reports: dict[str, dict] = {}
    closure_audit: dict = {}
    for line in proc_replay.stdout.splitlines():
        s = line.strip()
        if not s.startswith("{"):
            continue
        obj = json.loads(s)
        kind = obj.get("kind")
        if kind == "error":
            errors.append(obj.get("message", "Unknown replay error"))
        elif kind == "theorem_replay":
            theorem_reports[obj["name"]] = obj
        elif kind == "closure_audit":
            closure_audit = obj

    for tname in theorem_names:
        rep = theorem_reports.get(tname)
        if rep is None:
            errors.append(f"Missing replay report for {tname}")
            continue
        if not rep.get("is_theorem"):
            errors.append(f"{tname}: not a theorem in Solution")
        if not rep.get("level_params_match"):
            errors.append(f"{tname}: universe levelParams mismatch vs Challenge")
        if not rep.get("meta_is_def_eq"):
            errors.append(f"{tname}: Meta.isDefEq failed vs Challenge")
        if not rep.get("kernel_check_ok"):
            errors.append(f"{tname}: Lean.Kernel.check failed: {rep.get('error')}")
        if not rep.get("kernel_type_is_def_eq"):
            errors.append(f"{tname}: Lean.Kernel.isDefEq(Challenge.type, Solution.type) failed")
        if not rep.get("kernel_proof_is_def_eq"):
            errors.append(f"{tname}: Lean.Kernel.isDefEq(inferType proof, Challenge.type) failed")
        if not rep.get("axioms_permitted"):
            errors.append(f"{tname}: forbidden axioms {rep.get('axioms')} outside permitted {permitted_axioms}")

    if closure_audit.get("sorry_ax_found"):
        errors.append("sorryAx found in transitive closure during fresh-process replay")
    if closure_audit.get("axiom_info_constants"):
        errors.append(f"AxiomInfo constants found in closure: {closure_audit.get('axiom_info_constants')}")

    if errors:
        return {
            "status": "failed",
            "errors": errors,
            "external_binaries_status": ext_status,
            "external_replay_executed": ext_executed,
            "external_replay_results": ext_results,
        }

    replay_mode = "external_plus_fresh_lean_kernel" if ext_executed else "fresh_lean_kernel_isdefeq_fallback"
    note = (
        "External kernel replay executed on installed PATH binaries alongside fresh-process Lean kernel replay."
        if ext_executed
        else (
            "External non-Lean kernel binaries (lean4export, nanoda_bin, con-leche, con-ron, comparator) "
            "are not installed on PATH; no external replay was fabricated. Verification executed an "
            "independent fresh-process Lean 4.30.0-rc2 Kernel.check + Kernel.isDefEq + Meta.isDefEq + "
            "0-axiom replay comparing Challenge.lean.template against BecomingPalomarFacade.lean."
        )
    )

    payload = {
        "schema_version": 1,
        "package": "BecomingPalomarFacade",
        "toolchain": "leanprover/lean4:v4.30.0-rc2",
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "status": "passed",
        "replay_mode": replay_mode,
        "external_binaries_status": ext_status,
        "external_replay_executed": ext_executed,
        "external_replay_results": ext_results,
        "honest_note": note,
        "fresh_lean_replay": {
            "theorems_checked": len(theorem_names),
            "permitted_axioms": permitted_axioms,
            "closure_visited_constants": closure_audit.get("visited_constants", 0),
            "sorry_ax_found": closure_audit.get("sorry_ax_found", False),
            "axiom_info_constants": closure_audit.get("axiom_info_constants", []),
            "theorems": [theorem_reports[t] for t in theorem_names],
        },
        "epistemic_boundaries": EPISTEMIC_BOUNDARIES,
    }

    if write_receipt:
        REPLAY_RECEIPT_JSON.write_text(
            json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )

    return {
        "status": "passed",
        "errors": [],
        "payload": payload,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Run external/fresh-process kernel replay for BecomingPalomarFacade.")
    parser.add_argument("--no-write", action="store_true", help="Do not write external-kernel-replay.json.")
    args = parser.parse_args()

    cbpf = _load_cbpf()
    lean_bin = cbpf.find_lean_binary()
    becoming_oleans = cbpf.find_becoming_olean_dir()
    res = run_external_replay(
        pkg_dir=HERE,
        lean_bin=lean_bin,
        becoming_oleans=becoming_oleans,
        write_receipt=not args.no_write,
    )
    if res["status"] != "passed":
        print(json.dumps({"status": "failed", "errors": res["errors"]}, indent=2), file=sys.stderr)
        return 1
    p = res["payload"]
    print(json.dumps({
        "status": p["status"],
        "replay_mode": p["replay_mode"],
        "external_binaries_status": p["external_binaries_status"],
        "external_replay_executed": p["external_replay_executed"],
        "theorems_checked": p["fresh_lean_replay"]["theorems_checked"],
        "closure_visited_constants": p["fresh_lean_replay"]["closure_visited_constants"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
