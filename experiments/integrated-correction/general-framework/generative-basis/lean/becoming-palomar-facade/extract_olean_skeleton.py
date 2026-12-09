#!/usr/bin/env python3
"""Compiled .olean Environment inspection and dominator-tree minimal skeleton extractor.

Inspects compiled BecomingPalomarFacade.olean and BecomingPalomarChallenge.olean directly
via Lean 4.30.0-rc2 (`lean --stdin`) over `Environment`, `ConstantInfo`, and `Expr` ASTs
(never regex scraping). Computes:
  1. Exact transitive constant closure for all 14 `BecomingPalomar.*` theorems.
  2. Dominator-tree ownership folding and minimal core dependency skeleton.
  3. Cross-check of `Challenge.lean.template` vs `BecomingPalomarFacade.lean` via
     `Meta.isDefEq`, `Meta.check`, and `Lean.collectAxioms`.
  4. Exact ratio of minimal skeleton vs full 619-module core in `becoming-verification.json`.

Emits `olean-skeleton.json` and `MINIMAL-SKELETON.md`.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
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
LEAN_ROOT = HERE.parent
COMPARATOR_JSON = HERE / "comparator.json"
BECOMING_VERIFICATION_JSON = LEAN_ROOT / "becoming" / "becoming-verification.json"
SKELETON_JSON = HERE / "olean-skeleton.json"
SKELETON_MD = HERE / "MINIMAL-SKELETON.md"

EPISTEMIC_BOUNDARIES = {
    "verify_non_entailment": {
        "symbol": "验 ⊭",
        "code": "NEVER_CERTIFIED_BY_FINITE_LOGS",
        "statement": (
            "A green .olean closure audit and empty #print axioms establish formal type-checking "
            "and Challenge-to-Solution definitional equality under Init alone; finite verification "
            "logs never certify empirical premise satisfaction on real systems."
        ),
    },
    "ought_non_entailment": {
        "symbol": "独 ⊭",
        "code": "NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS",
        "statement": (
            "Purely structural/dynamical theorems in the minimal kernel skeleton do not entail "
            "normative choices or goals without an explicit normative stance (ParamIndep.cannot_entail)."
        ),
    },
}


def _load_cbpf():
    if str(HERE) not in sys.path:
        sys.path.insert(0, str(HERE))
    import check_becoming_palomar_facade as cbpf  # noqa: E402
    return cbpf


def _build_lean_inspector_script(theorem_names: list[str]) -> str:
    lean_names = ",\n    ".join(f"`{name}" for name in theorem_names)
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

def mergeRefs (a b : Array Name) : Array Name := Id.run do
  let mut s : NameSet := {{}}
  for x in a do s := s.insert x
  for x in b do s := s.insert x
  let mut out : Array Name := #[]
  for x in s do out := out.push x
  return out

def cinfoKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "defn"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def directParts (ci : ConstantInfo) : (Array Name × Array Name) :=
  let tRefs := exprRefs ci.type
  let vRefs := match ci with
    | .defnInfo v => exprRefs v.value
    | .thmInfo v => exprRefs v.value
    | .opaqueInfo v => exprRefs v.value
    | .inductInfo v => v.ctors.toArray
    | .ctorInfo v => #[v.induct]
    | .recInfo v =>
      let ruleRefs := v.rules.toArray.foldl (fun acc r => mergeRefs acc (exprRefs r.rhs)) #[]
      mergeRefs v.all.toArray ruleRefs
    | _ => #[]
  (tRefs, vRefs)

def isExternalMod (modName : Name) : Bool :=
  let s := modName.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Lean" || s.startsWith "Lean."

def inspectAll : IO Unit := do
  initSearchPath (← findSysroot)
  let envChal ← importModules #[{{ module := `BecomingPalomarChallenge }}] {{}} 0
  let envSol ← importModules #[{{ module := `BecomingPalomarFacade }}] {{}} 0
  let roots : Array Name := #[
    {lean_names}
  ]

  -- Emit module inventory from compiled Environment header
  let mut modArr : Array Json := #[]
  for m in envSol.header.moduleNames do
    modArr := modArr.push (Json.mkObj [
      ("module", Json.str m.toString),
      ("external", Json.bool (isExternalMod m))
    ])
  IO.println (Json.mkObj [("kind", Json.str "modules"), ("modules", Json.arr modArr)] |>.compress)

  let ctx : Core.Context := {{ fileName := "<olean-skeleton>", fileMap := default }}
  let action : CoreM Unit := do
    let env ← getEnv
    -- 1. Target theorem checks (Challenge vs Solution isDefEq + Meta.check + axioms)
    for n in roots do
      match envChal.find? n, env.find? n with
      | none, _ =>
        IO.println (Json.mkObj [("kind", Json.str "error"), ("message", Json.str s!"Missing in Challenge: {{n}}")] |>.compress)
      | _, none =>
        IO.println (Json.mkObj [("kind", Json.str "error"), ("message", Json.str s!"Missing in Solution: {{n}}")] |>.compress)
      | some ciC, some ciS =>
        let kindStr := cinfoKind ciS
        let lvlMatch := ciC.levelParams == ciS.levelParams
        let typeExact := ciC.type == ciS.type
        let axs := (← collectAxioms n).toList.map (·.toString)
        let (typeDefEq, proofOk, proofTypeDefEq) ← match ciS with
          | .thmInfo v =>
            let metaAct : Meta.MetaM (Bool × Bool × Bool) := do
              let td ← Meta.isDefEq ciC.type ciS.type
              Meta.check v.value
              let inf ← Meta.inferType v.value
              let pd ← Meta.isDefEq inf ciC.type
              return (td, true, pd)
            metaAct.run'
          | _ =>
            let metaAct : Meta.MetaM Bool := Meta.isDefEq ciC.type ciS.type
            let td ← metaAct.run'
            pure (td, false, false)
        let (tRefs, vRefs) := directParts ciS
        IO.println (Json.mkObj [
          ("kind", Json.str "target"),
          ("name", Json.str n.toString),
          ("cinfo", Json.str kindStr),
          ("level_params", Json.arr (ciS.levelParams.toArray.map (fun p => Json.str p.toString))),
          ("level_params_match", Json.bool lvlMatch),
          ("type_exact_eq", Json.bool typeExact),
          ("type_def_eq", Json.bool typeDefEq),
          ("proof_meta_checked", Json.bool proofOk),
          ("proof_type_def_eq", Json.bool proofTypeDefEq),
          ("axioms", Json.arr (axs.toArray.map Json.str)),
          ("type_refs", Json.arr (tRefs.map (fun r => Json.str r.toString))),
          ("value_refs", Json.arr (vRefs.map (fun r => Json.str r.toString)))
        ] |>.compress)

    -- 2. Full transitive constant closure over compiled .olean Environment
    let mut queue : Array Name := roots
    let mut visited : Std.HashSet Name := {{}}
    let mut qi : Nat := 0
    while qi < queue.size do
      let n := queue[qi]!
      qi := qi + 1
      if visited.contains n then
        continue
      visited := visited.insert n
      let some ci := env.find? n | continue
      let (tRefs, vRefs) := directParts ci
      let allRefs := mergeRefs tRefs vRefs
      for r in allRefs do
        if !visited.contains r then
          queue := queue.push r
      let (modName, isProj) := match env.getModuleIdxFor? n with
        | some idx =>
          let m := env.header.moduleNames[idx]!
          (m.toString, !isExternalMod m)
        | none => ("<kernel>", false)
      let axs ←
        if isProj then do
          let a ← collectAxioms n
          pure (a.toList.map (·.toString))
        else
          pure []
      IO.println (Json.mkObj [
        ("kind", Json.str "const"),
        ("name", Json.str n.toString),
        ("cinfo", Json.str (cinfoKind ci)),
        ("module", Json.str modName),
        ("is_project", Json.bool isProj),
        ("axioms", Json.arr (axs.toArray.map Json.str)),
        ("type_refs", Json.arr (tRefs.map (fun r => Json.str r.toString))),
        ("value_refs", Json.arr (vRefs.map (fun r => Json.str r.toString))),
        ("refs", Json.arr (allRefs.map (fun r => Json.str r.toString)))
      ] |>.compress)

  let (_, _) ← action.toIO ctx {{ env := envSol }}

#eval inspectAll
"""


def compute_dominator_tree(root: str, adj: dict[str, list[str]]) -> dict[str, str]:
    """Cooper-Harvey-Kennedy iterative dominator algorithm on reachable subgraph."""
    visited: set[str] = set()
    postorder: list[str] = []

    def dfs(u: str) -> None:
        stack: list[tuple[str, int]] = [(u, 0)]
        visited.add(u)
        while stack:
            node, idx = stack[-1]
            nbrs = adj.get(node, [])
            if idx < len(nbrs):
                stack[-1] = (node, idx + 1)
                v = nbrs[idx]
                if v not in visited and v in adj:
                    visited.add(v)
                    stack.append((v, 0))
            else:
                postorder.append(node)
                stack.pop()

    dfs(root)
    rpo = list(reversed(postorder))
    rpo_num = {node: i for i, node in enumerate(rpo)}

    preds: dict[str, list[str]] = defaultdict(list)
    for u in rpo:
        for v in adj.get(u, []):
            if v in rpo_num:
                preds[v].append(u)

    idom: dict[str, str] = {root: root}

    def intersect(b1: str, b2: str) -> str:
        f1, f2 = b1, b2
        while f1 != f2:
            while rpo_num[f1] > rpo_num[f2]:
                f1 = idom[f1]
            while rpo_num[f2] > rpo_num[f1]:
                f2 = idom[f2]
        return f1

    changed = True
    while changed:
        changed = False
        for b in rpo:
            if b == root:
                continue
            processed_preds = [p for p in preds[b] if p in idom]
            if not processed_preds:
                continue
            new_idom = processed_preds[0]
            for p in processed_preds[1:]:
                new_idom = intersect(p, new_idom)
            if idom.get(b) != new_idom:
                idom[b] = new_idom
                changed = True
    return idom


def _reachable_from(start_nodes: list[str], adj: dict[str, list[str]]) -> set[str]:
    seen: set[str] = set()
    stack = list(start_nodes)
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        for v in adj.get(u, []):
            if v not in seen:
                stack.append(v)
    return seen


def _format_pct(num: int, den: int) -> str:
    if den == 0:
        return "0.00%"
    return f"{(100.0 * num / den):.2f}%"


def _render_markdown(payload: dict) -> str:
    ratio = payload["core_comparison"]
    thm_rows = payload["theorems"]
    shared = payload["dominator_tree"]["shared_spine_constants"]
    unused_mods = ratio["imported_project_modules_unused_in_closure"]

    lines = [
        "# Minimal `.olean` Core Dependency Skeleton (`BecomingPalomarFacade`)",
        "",
        "Generated directly by [`extract_olean_skeleton.py`](extract_olean_skeleton.py) via Lean 4.30.0-rc2 `lean --stdin` meta-inspection of compiled `.olean` `Environment`, `ConstantInfo`, and `Expr` AST references (zero regex scraping).",
        "",
        "## 1. Ratio vs Full `Becoming` Core (`becoming-verification.json`)",
        "",
        "| Metric | Minimal Skeleton (`BecomingPalomarFacade`) | Full `Becoming` Core | Ratio | Share |",
        "|---|---:|---:|---:|---:|",
        (
            f"| Core Modules (excl. facade) | {ratio['minimal_core_module_count']} | "
            f"{ratio['full_core_module_count']} | "
            f"`{ratio['minimal_core_module_count']}/{ratio['full_core_module_count']}` | "
            f"{_format_pct(ratio['minimal_core_module_count'], ratio['full_core_module_count'])} |"
        ),
        (
            f"| Kernel Modules (excl. facade) | {ratio['minimal_core_module_count']} | "
            f"{ratio['full_kernel_module_count']} | "
            f"`{ratio['minimal_core_module_count']}/{ratio['full_kernel_module_count']}` | "
            f"{_format_pct(ratio['minimal_core_module_count'], ratio['full_kernel_module_count'])} |"
        ),
        (
            f"| Core `.olean` Constants (excl. facade) | {ratio['minimal_core_constant_count']} | "
            f"{ratio['full_core_declaration_count']} | "
            f"`{ratio['minimal_core_constant_count']}/{ratio['full_core_declaration_count']}` | "
            f"{_format_pct(ratio['minimal_core_constant_count'], ratio['full_core_declaration_count'])} |"
        ),
        (
            f"| Matched Core Declarations (in `becoming-verification.json`) | {ratio['minimal_core_matched_declaration_count']} | "
            f"{ratio['full_core_declaration_count']} | "
            f"`{ratio['minimal_core_matched_declaration_count']}/{ratio['full_core_declaration_count']}` | "
            f"{_format_pct(ratio['minimal_core_matched_declaration_count'], ratio['full_core_declaration_count'])} |"
        ),
        (
            f"| Total Closure Constants (incl. `Init` + facade) | {payload['closure_summary']['total_closure_constant_count']} | — | — | — |"
        ),
        "",
        f"- **Minimal Core Modules ({ratio['minimal_core_module_count']}):** "
        + ", ".join(f"`{m}`" for m in ratio["minimal_core_modules"]),
        f"- **Imported Project Modules Unused in `.olean` Constant Closure ({len(unused_mods)}):** "
        + (", ".join(f"`{m}`" for m in unused_mods) if unused_mods else "none"),
        f"- **Baseline Receipt:** `becoming/becoming-verification.json` (`utc={ratio['baseline_utc']}`, `core_closure={ratio['full_core_module_count']}`, `spine_modules={ratio['full_spine_module_count']}`)",
        "",
        "## 2. `Challenge.lean.template` vs `BecomingPalomarFacade.lean` Audit",
        "",
        f"- **Theorems Checked:** {len(thm_rows)}/14",
        f"- **Exact `Meta.isDefEq` Match:** {sum(1 for t in thm_rows if t['type_def_eq'])}/14",
        f"- **Proof `Meta.check` + `isDefEq` Match:** {sum(1 for t in thm_rows if t['proof_recheck_def_eq'])}/14",
        f"- **Zero Axioms (`#print axioms` / `collectAxioms` = `[]`):** {sum(1 for t in thm_rows if not t['axioms'])}/14",
        f"- **`sorryAx` Anywhere in Transitive Closure:** {payload['closure_summary']['sorry_ax_present']}",
        "",
        "## 3. Dominator-Tree Per-Theorem Breakdown (14 `BecomingPalomar.*` Theorems)",
        "",
        "| Theorem | All Closure | Project Closure | Core Closure | Dominated (Owned) | Axioms | `isDefEq` | Core Modules |",
        "|---|---:|---:|---:|---:|---|---|---|",
    ]

    for row in thm_rows:
        short = row["name"].split(".", 1)[-1]
        core_mods_str = ", ".join(f"`{m}`" for m in row["core_modules"])
        ax_str = "`[]`" if not row["axioms"] else ", ".join(row["axioms"])
        eq_str = "pass" if (row["type_def_eq"] and row["proof_recheck_def_eq"] and row["level_params_match"]) else "FAIL"
        lines.append(
            f"| `{short}` | {row['transitive_all_count']} | {row['transitive_project_count']} | "
            f"{row['transitive_core_count']} | {row['dominated_constant_count']} | {ax_str} | {eq_str} | {core_mods_str} |"
        )

    lines.extend([
        "",
        "## 4. Shared Dominator-Tree Spine (`idom = __ROOT__`)",
        "",
        f"Constants reachable from multiple headline theorems (shared core spine, {len(shared)} constants):",
        "",
        "| Constant | Kind | Module | Reached By (# Theorems) |",
        "|---|---|---|---:|",
    ])
    for item in shared:
        lines.append(
            f"| `{item['name']}` | `{item['cinfo']}` | `{item['module']}` | {item['reached_by_theorem_count']} |"
        )

    lines.extend([
        "",
        "## 5. Epistemic Boundaries (`验 ⊭` & `独 ⊭`)",
        "",
        f"- **验 ⊭ (`{EPISTEMIC_BOUNDARIES['verify_non_entailment']['code']}`):** {EPISTEMIC_BOUNDARIES['verify_non_entailment']['statement']}",
        f"- **独 ⊭ (`{EPISTEMIC_BOUNDARIES['ought_non_entailment']['code']}`):** {EPISTEMIC_BOUNDARIES['ought_non_entailment']['statement']}",
        "",
    ])
    return "\n".join(lines)


def run_skeleton_extraction(
    pkg_dir: Path,
    lean_bin: str,
    becoming_oleans: Path,
    prepped_deps_dir: Path | None = None,
    write_outputs: bool = True,
) -> dict:
    errors: list[str] = []
    comp_path = pkg_dir / "comparator.json"
    if not comp_path.is_file():
        comp_path = COMPARATOR_JSON
    if not comp_path.is_file():
        return {"status": "failed", "errors": ["Missing comparator.json"]}

    comp_data = json.loads(comp_path.read_text(encoding="utf-8"))
    theorem_names: list[str] = list(comp_data.get("theorem_names", []))
    if len(theorem_names) != 14:
        errors.append(f"Expected 14 theorem_names in comparator.json, found {len(theorem_names)}")

    sol_path = pkg_dir / "BecomingPalomarFacade.lean"
    tmpl_path = pkg_dir / "Challenge.lean.template"
    if not sol_path.is_file():
        return {"status": "failed", "errors": ["Missing BecomingPalomarFacade.lean"]}
    if not tmpl_path.is_file():
        return {"status": "failed", "errors": ["Missing Challenge.lean.template"]}

    cbpf = _load_cbpf()
    stdlib_dir = cbpf.find_lean_stdlib_dir(lean_bin)

    with tempfile.TemporaryDirectory(prefix="afp1_skeleton_") as tmp:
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
                "errors": [f"Challenge template compile failed: {proc_chal.stderr.strip() or proc_chal.stdout.strip()}"],
            }

        lean_script = _build_lean_inspector_script(theorem_names)
        proc_meta = subprocess.run(
            [lean_bin, "--stdin"],
            cwd=str(out_dir),
            env=env,
            input=lean_script,
            capture_output=True,
            text=True,
            check=False,
        )
        if proc_meta.returncode != 0:
            return {
                "status": "failed",
                "errors": [f"Lean meta-inspection failed: {proc_meta.stderr.strip() or proc_meta.stdout.strip()}"],
            }

    env_modules: list[dict] = []
    targets: dict[str, dict] = {}
    consts: dict[str, dict] = {}
    for line in proc_meta.stdout.splitlines():
        s = line.strip()
        if not s.startswith("{"):
            continue
        obj = json.loads(s)
        kind = obj.get("kind")
        if kind == "modules":
            env_modules = obj.get("modules", [])
        elif kind == "error":
            errors.append(obj.get("message", "Unknown Lean error"))
        elif kind == "target":
            targets[obj["name"]] = obj
        elif kind == "const":
            consts[obj["name"]] = obj

    for name in theorem_names:
        if name not in targets:
            errors.append(f"Target theorem missing from Lean meta-inspection: {name}")
            continue
        t = targets[name]
        if t.get("cinfo") != "thm":
            errors.append(f"{name}: expected thmInfo, found {t.get('cinfo')}")
        if not t.get("level_params_match"):
            errors.append(f"{name}: levelParams mismatch between Challenge and Solution")
        if not t.get("type_def_eq"):
            errors.append(f"{name}: Meta.isDefEq failed between Challenge and Solution types")
        if not t.get("proof_meta_checked") or not t.get("proof_type_def_eq"):
            errors.append(f"{name}: proof term Meta.check/isDefEq against Challenge failed")
        if t.get("axioms"):
            errors.append(f"{name}: non-empty axioms {t.get('axioms')}")

    sorry_ax_present = "sorryAx" in consts
    if sorry_ax_present:
        errors.append("sorryAx present in compiled .olean transitive closure")

    forbidden_axioms_in_closure: list[str] = []
    for cname, cdata in sorted(consts.items()):
        if cdata.get("cinfo") == "axiom":
            forbidden_axioms_in_closure.append(cname)
        if cdata.get("is_project") and cdata.get("axioms"):
            errors.append(f"Project constant {cname} depends on axioms {cdata['axioms']}")
    if forbidden_axioms_in_closure:
        errors.append(f"AxiomInfo constants present in closure: {forbidden_axioms_in_closure}")

    if errors:
        return {"status": "failed", "errors": errors}

    # Build adjacency graphs directly from compiled .olean Expr refs
    adj_all: dict[str, list[str]] = {
        cname: sorted(set(cdata.get("refs", [])))
        for cname, cdata in consts.items()
    }
    project_consts = {cname: cdata for cname, cdata in consts.items() if cdata.get("is_project")}
    adj_project: dict[str, list[str]] = {
        cname: sorted({r for r in cdata.get("refs", []) if r in project_consts})
        for cname, cdata in project_consts.items()
    }

    root_id = "__ROOT__"
    adj_dom = dict(adj_project)
    adj_dom[root_id] = list(theorem_names)
    idom = compute_dominator_tree(root_id, adj_dom)

    dom_children: dict[str, list[str]] = defaultdict(list)
    for node, parent in sorted(idom.items()):
        if node != root_id:
            dom_children[parent].append(node)

    # For each project node, find its owning headline theorem if strictly dominated by one
    theorem_set = set(theorem_names)
    dominated_by_theorem: dict[str, list[str]] = {t: [] for t in theorem_names}
    shared_spine_nodes: list[str] = []
    for node in sorted(project_consts):
        if node in theorem_set:
            continue
        cur = node
        owner: str | None = None
        while cur != root_id:
            parent = idom.get(cur, root_id)
            if parent in theorem_set:
                owner = parent
                break
            cur = parent
        if owner is not None:
            dominated_by_theorem[owner].append(node)
        else:
            shared_spine_nodes.append(node)

    # Per-theorem transitive closures
    reached_by_map: dict[str, list[str]] = defaultdict(list)
    theorem_summaries: list[dict] = []
    for tname in theorem_names:
        reach_all = _reachable_from([tname], adj_all)
        reach_proj = _reachable_from([tname], adj_project)
        for p in reach_proj:
            if p not in theorem_set:
                reached_by_map[p].append(tname)
        reach_core = {c for c in reach_proj if consts[c]["module"] != "BecomingPalomarFacade"}
        core_mods = sorted({consts[c]["module"] for c in reach_core})
        tdata = targets[tname]
        theorem_summaries.append({
            "name": tname,
            "cinfo": tdata["cinfo"],
            "level_params": tdata["level_params"],
            "level_params_match": tdata["level_params_match"],
            "type_exact_eq": tdata["type_exact_eq"],
            "type_def_eq": tdata["type_def_eq"],
            "proof_recheck_def_eq": tdata["proof_type_def_eq"],
            "axioms": tdata["axioms"],
            "direct_type_refs": sorted(tdata["type_refs"]),
            "direct_value_refs": sorted(tdata["value_refs"]),
            "transitive_all_count": len(reach_all),
            "transitive_project_count": len(reach_proj),
            "transitive_core_count": len(reach_core),
            "dominated_constant_count": len(dominated_by_theorem[tname]),
            "dominated_constants": sorted(dominated_by_theorem[tname]),
            "core_modules": core_mods,
        })

    # Union minimal core modules & constants
    imported_project_modules = sorted({
        m["module"]
        for m in env_modules
        if not m.get("external") and m["module"] != "BecomingPalomarFacade"
    })
    minimal_project_modules = sorted({c["module"] for c in project_consts.values()})
    minimal_core_modules = [m for m in minimal_project_modules if m != "BecomingPalomarFacade"]
    unused_imported_modules = [m for m in imported_project_modules if m not in minimal_core_modules]
    minimal_core_consts = sorted(c for c, d in project_consts.items() if d["module"] != "BecomingPalomarFacade")

    # Compare against becoming-verification.json
    baseline_utc = "unavailable"
    full_core_module_count = 619
    full_spine_module_count = 616
    full_kernel_module_count = 9
    full_core_declaration_count = 0
    matched_decls: list[str] = []
    if BECOMING_VERIFICATION_JSON.is_file():
        bdata = json.loads(BECOMING_VERIFICATION_JSON.read_text(encoding="utf-8"))
        baseline_utc = str(bdata.get("utc", "unknown"))
        full_core_module_count = len(bdata.get("core_closure", [])) or 619
        full_spine_module_count = len(bdata.get("spine_modules", [])) or 616
        full_kernel_module_count = len(bdata.get("kernel_modules", [])) or 9
        all_baseline_decls: set[str] = set()
        for mod_entry in bdata.get("modules", []):
            for decl in mod_entry.get("declarations", []):
                dname = decl.get("name")
                if dname:
                    all_baseline_decls.add(dname)
                    full_core_declaration_count += 1
        matched_decls = sorted(c for c in minimal_core_consts if c in all_baseline_decls)

    shared_spine_summary = [
        {
            "name": node,
            "cinfo": project_consts[node]["cinfo"],
            "module": project_consts[node]["module"],
            "reached_by_theorem_count": len(reached_by_map[node]),
            "reached_by_theorems": sorted(reached_by_map[node]),
        }
        for node in sorted(shared_spine_nodes)
    ]

    module_breakdown: dict[str, dict] = {}
    for mod in minimal_project_modules:
        mod_consts = sorted(c for c, d in project_consts.items() if d["module"] == mod)
        module_breakdown[mod] = {
            "constant_count": len(mod_consts),
            "constants": mod_consts,
        }

    payload = {
        "schema_version": 1,
        "package": "BecomingPalomarFacade",
        "toolchain": "leanprover/lean4:v4.30.0-rc2",
        "extraction_method": "compiled_olean_lean_stdin_environment_expr_ast",
        "utc": datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ"),
        "epistemic_boundaries": EPISTEMIC_BOUNDARIES,
        "closure_summary": {
            "theorem_count": len(theorem_names),
            "total_closure_constant_count": len(consts),
            "project_closure_constant_count": len(project_consts),
            "minimal_core_constant_count": len(minimal_core_consts),
            "external_init_constant_count": len(consts) - len(project_consts),
            "sorry_ax_present": sorry_ax_present,
            "axiom_info_constants_in_closure": forbidden_axioms_in_closure,
            "all_theorems_zero_axioms": True,
            "all_theorems_challenge_is_def_eq": True,
        },
        "core_comparison": {
            "baseline_file": "becoming/becoming-verification.json",
            "baseline_utc": baseline_utc,
            "full_core_module_count": full_core_module_count,
            "full_spine_module_count": full_spine_module_count,
            "full_kernel_module_count": full_kernel_module_count,
            "full_core_declaration_count": full_core_declaration_count,
            "imported_project_module_count": len(imported_project_modules),
            "imported_project_modules": imported_project_modules,
            "minimal_core_module_count": len(minimal_core_modules),
            "minimal_core_modules": minimal_core_modules,
            "imported_project_modules_unused_in_closure": unused_imported_modules,
            "minimal_core_constant_count": len(minimal_core_consts),
            "minimal_core_matched_declaration_count": len(matched_decls),
            "minimal_core_matched_declarations": matched_decls,
            "module_ratio_vs_full_core": round(len(minimal_core_modules) / full_core_module_count, 6) if full_core_module_count else 0.0,
            "module_ratio_vs_kernel": round(len(minimal_core_modules) / full_kernel_module_count, 6) if full_kernel_module_count else 0.0,
            "constant_ratio_vs_full_core_decls": round(len(minimal_core_consts) / full_core_declaration_count, 6) if full_core_declaration_count else 0.0,
            "matched_decl_ratio_vs_full_core_decls": round(len(matched_decls) / full_core_declaration_count, 6) if full_core_declaration_count else 0.0,
        },
        "theorems": theorem_summaries,
        "dominator_tree": {
            "root": root_id,
            "shared_spine_count": len(shared_spine_summary),
            "shared_spine_constants": shared_spine_summary,
            "idom": {k: idom[k] for k in sorted(idom)},
            "children": {k: sorted(v) for k, v in sorted(dom_children.items())},
        },
        "modules": module_breakdown,
    }

    if write_outputs:
        SKELETON_JSON.write_text(
            json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
        SKELETON_MD.write_text(_render_markdown(payload), encoding="utf-8")

    return {
        "status": "passed",
        "errors": [],
        "payload": payload,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Extract .olean dominator-tree minimal skeleton for BecomingPalomarFacade.")
    parser.add_argument("--no-write", action="store_true", help="Do not write olean-skeleton.json or MINIMAL-SKELETON.md.")
    args = parser.parse_args()

    cbpf = _load_cbpf()
    lean_bin = cbpf.find_lean_binary()
    becoming_oleans = cbpf.find_becoming_olean_dir()
    res = run_skeleton_extraction(
        pkg_dir=HERE,
        lean_bin=lean_bin,
        becoming_oleans=becoming_oleans,
        write_outputs=not args.no_write,
    )
    if res["status"] != "passed":
        print(json.dumps({"status": "failed", "errors": res["errors"]}, indent=2), file=sys.stderr)
        return 1
    p = res["payload"]
    print(json.dumps({
        "status": "passed",
        "theorem_count": p["closure_summary"]["theorem_count"],
        "total_closure_constant_count": p["closure_summary"]["total_closure_constant_count"],
        "minimal_core_constant_count": p["closure_summary"]["minimal_core_constant_count"],
        "minimal_core_module_count": p["core_comparison"]["minimal_core_module_count"],
        "full_core_module_count": p["core_comparison"]["full_core_module_count"],
        "module_ratio_vs_full_core": p["core_comparison"]["module_ratio_vs_full_core"],
        "shared_spine_count": p["dominator_tree"]["shared_spine_count"],
        "wrote_outputs": not args.no_write,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
