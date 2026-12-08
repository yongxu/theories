"""Opaque-box E2E tests for E2E-A5: CompilerTarget.lean, Target A Compiler & DaoliDSL.

Covers 20 blueprint cases:
  - Tier 1 F12 (T1-F12-01..05): 4-lib lakefile split, 0-axiom/12-prefix .olean audit,
    Daoli.EN.Target rfl mirror parity, polymorphic coupledPairScale, DL6 392-constant pins.
  - Tier 1 F13 (T1-F13-01..05): Target A [S1] compilation, missing-premise localization,
    Fin n witness emission, Firewall 2 E-FW2-SMUGGLE/独不推义 emission, DaoliDSL isolation.
  - Tier 2 F12 (T2-F12-01..05): Forbidden import rejection, EN mirror bijective parity,
    historical Nat signature preservation, DL6 env_decls_audited (227, 85, 80),
    STRATUM3_GLYPHS & hijack-prefix tamper rejection.
  - Tier 2 F13 (T2-F13-01..05): Lexical/.olean escape rejection, DaoliDSL containment,
    vacuous-law Firewall 2 no-fabrication guard, multi-law premise localization,
    Fin n zero-propext tamper rejection.

Pure Python 3.11+ stdlib (-B -O safe, zero assert statements, zero _BANNED_WORDS).
"""

from __future__ import annotations

import json
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path
from typing import Any

from ._opaque_harness import (
    compile_lean_snippet,
    find_lean_toolchain_dir,
    find_repo_root,
    lean_jobs,
    lean_slot_context,
    lean_timeout,
    loads_exact_json,
    read_plan_v21,
    resolve_pinned_lean_env,
    run_daoli_cli,
    scan_banned_words,
    should_skip_live_lean,
)

ALLOWED_ZERO_AXIOM_CORE_IMPORTS = (
    "Becoming.",
    "Becoming",
    "GenerativeCore",
    "Depletion",
    "RelationalRenewal",
    "InquirySufficiency",
    "ScaleIrreducibility.Core",
    "ScaleIrreducibility.CoreTheory",
    "ScaleIrreducibility.CoreCatalytic",
    "ScaleIrreducibility.CoreWitnesses",
    "GenerativeViability.Core",
    "GenerativeViability.CoreTheory",
    "GenerativeViability.CoreComposition",
    "GenerativeViability.CoreWitnesses",
    "OpenOntology.Core",
    "OpenOntology.CoreTheory",
    "OpenOntology.CoreBridges",
    "OpenOntology.CoreWitnesses",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureClocks",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture",
    "ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses",
    "Init",
    "Std",
    "DaoliNativeKernel",
)

FORBIDDEN_CORE_PREFIXES = (
    "Lean",
    "Mathlib",
    "OperationalSpace",
    "DaoliDSL",
    "CompilerTarget.Periphery",
    "CompilerTarget.Way",
    "SeeingTheWay",
    "QuantumOperatorLayer",
    "FreeEnergy",
)

STRATUM3_GLYPHS = frozenset({"生", "计", "愿"})
FORBIDDEN_HIJACK_PREFIXES = ("Lean.", "Init.", "IO.", "Std.", "System.")
EXPECTED_FOUR_LIBS = (
    "CompilerTarget",
    "DaoliDSL",
    "CompilerTarget.Periphery",
    "CompilerTarget.Way",
)


def _strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            i += 1
        elif src[i : i + 2] == "--":
            nl = src.find("\n", i)
            if nl == -1:
                break
            i = nl
        else:
            out.append(src[i])
            i += 1
    return "".join(out)


def _load_lakefile(lean_dir: Path) -> dict[str, Any]:
    lakefile = lean_dir / "lakefile.toml"
    if not lakefile.is_file():
        raise FileNotFoundError(f"Missing lakefile.toml at {lakefile}")
    return tomllib.loads(lakefile.read_text(encoding="utf-8"))


def _lean_libs_by_name(lake_cfg: dict[str, Any]) -> dict[str, dict[str, Any]]:
    libs = lake_cfg.get("lean_lib", [])
    return {
        str(entry["name"]): entry
        for entry in libs
        if isinstance(entry, dict) and "name" in entry
    }


def _resolve_lib_root_files(lean_dir: Path, lib_entry: dict[str, Any]) -> list[Path]:
    src_dir = (lean_dir / str(lib_entry.get("srcDir", "."))).resolve()
    roots = lib_entry.get("roots") or [lib_entry["name"]]
    out: list[Path] = []
    for r in roots:
        rel = Path(*str(r).split("."))
        cand = src_dir / f"{rel}.lean"
        if cand.is_file():
            out.append(cand)
        else:
            out.append(src_dir / str(r))
    return out


def _import_check_daoli_native(lean_dir: Path):
    checker_path = lean_dir / "daoli-l2" / "check_daoli_native.py"
    if not checker_path.is_file():
        raise FileNotFoundError(f"Missing check_daoli_native.py at {checker_path}")
    import importlib.util

    spec = importlib.util.spec_from_file_location("_e2e_check_daoli_native", checker_path)
    if spec is None or spec.loader is None:
        raise ImportError(f"Cannot load {checker_path}")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _is_allowed_core_mod(mod: str) -> bool:
    for pref in ALLOWED_ZERO_AXIOM_CORE_IMPORTS:
        if pref.endswith("."):
            if mod.startswith(pref):
                return True
        elif mod == pref or mod.startswith(pref + "."):
            return True
    return False


def _run_lake_build(lean_dir: Path, targets: list[str], timeout: int = 180) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["lake", "+leanprover/lean4:v4.30.0-rc2", "build", *targets],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        timeout=timeout,
    )


def _audit_lean_module_two_process(
    root: Path,
    lean_file: Path,
    extra_probe_lean: str = "",
    timeout: int = 120,
) -> tuple[bool, list[str], dict[str, Any]]:
    """Compile a candidate Lean file into an isolated .olean and inspect it in Process 2."""
    lean_bin, lake_lean_path = resolve_pinned_lean_env(root)
    mod_name = f"E2EAudit_{secrets.token_hex(5)}"
    nonce = f"E2E_{secrets.token_hex(12)}"
    errors: list[str] = []
    info: dict[str, Any] = {
        "modules": set(),
        "decls": {},
        "axioms": {},
        "custom_axioms": [],
        "mirrors": [],
        "raw_stdout": "",
        "raw_stderr": "",
    }

    with tempfile.TemporaryDirectory(prefix="e2e_a5_audit_") as tmp:
        tmp_p = Path(tmp)
        src_copy = tmp_p / f"{mod_name}.lean"
        olean_p = tmp_p / f"{mod_name}.olean"
        shutil.copyfile(lean_file, src_copy)

        env = os.environ.copy()
        env["LEAN_PATH"] = f"{tmp_p}:{lake_lean_path}"

        with lean_slot_context(root):
            p1 = subprocess.run(
                [lean_bin, "-j", lean_jobs(), "-DwarningAsError=true", "-R", str(tmp_p), "-o", str(olean_p), str(src_copy)],
                cwd=str(tmp_p),
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout,
            )
        if p1.returncode != 0 or not olean_p.is_file():
            errors.append(f"Process 1 failed ({p1.returncode}): {p1.stdout}\n{p1.stderr}")
            return False, errors, info

        probe = f"""import Lean.Elab.Command
import {mod_name}

{extra_probe_lean}

#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let env ← _root_.Lean.MonadEnv.getEnv
  let some targetIdx := env.getModuleIdx? `{mod_name}
    | throwError "missing imported target module {mod_name}"
  let md := env.header.moduleData[targetIdx.toNat]!
  _root_.IO.println "{nonce}:BEGIN"

  let mut visited : _root_.Std.HashSet _root_.Lean.Name := {{}}
  let mut queue : List _root_.Lean.Name := (md.imports.toList.map (·.module))
  while !queue.isEmpty do
    let m := queue.head!
    queue := queue.tail!
    if !visited.contains m then
      visited := visited.insert m
      _root_.IO.println s!"{nonce}:MODULE:{{m}}"
      if let some mIdx := env.getModuleIdx? m then
        for imp in env.header.moduleData[mIdx.toNat]!.imports do
          if !visited.contains imp.module then
            queue := imp.module :: queue

  for n in md.constNames do
    match env.find? n with
    | some (.thmInfo _) =>
      let axs ← _root_.Lean.collectAxioms n
      let axCsv := _root_.String.intercalate "," (axs.toList.map _root_.ToString.toString)
      _root_.IO.println s!"{nonce}:DECL:THM:{{n}}"
      _root_.IO.println s!"{nonce}:AXIOMS:{{n}}={{axCsv}}"
    | some (.axiomInfo _) =>
      _root_.IO.println s!"{nonce}:DECL:AXIOM:{{n}}"
      _root_.IO.println s!"{nonce}:CUSTOM_AXIOM:{{n}}"
    | some (.defnInfo _) =>
      _root_.IO.println s!"{nonce}:DECL:DEF:{{n}}"
    | some _ =>
      _root_.IO.println s!"{nonce}:DECL:OTHER:{{n}}"
    | none =>
      _root_.IO.println s!"{nonce}:DECL:NONE:{{n}}"

  _root_.IO.println "{nonce}:END"
"""
        with lean_slot_context(root):
            p2 = subprocess.run(
                [lean_bin, "-j", lean_jobs(), "-DwarningAsError=true", "--stdin"],
                cwd=str(tmp_p),
                env=env,
                input=probe,
                capture_output=True,
                text=True,
                timeout=timeout,
            )
        info["raw_stdout"] = p2.stdout
        info["raw_stderr"] = p2.stderr
        if p2.returncode != 0:
            errors.append(f"Process 2 failed ({p2.returncode}): {p2.stdout}\n{p2.stderr}")
            return False, errors, info

    lines = p2.stdout.splitlines()
    begin_tag = f"{nonce}:BEGIN"
    end_tag = f"{nonce}:END"
    if begin_tag not in lines or end_tag not in lines:
        errors.append("Missing audit frame markers")
        return False, errors, info
    b_idx = lines.index(begin_tag)
    e_idx = lines.index(end_tag)
    for ln in lines[b_idx + 1 : e_idx]:
        if not ln.startswith(f"{nonce}:"):
            continue
        rest = ln[len(nonce) + 1 :]
        tag, _, payload = rest.partition(":")
        if tag == "MODULE":
            info["modules"].add(payload)
        elif tag == "DECL":
            kind, _, fqn = payload.partition(":")
            info["decls"][fqn] = kind
        elif tag == "AXIOMS":
            thm_fqn, _, ax_csv = payload.partition("=")
            info["axioms"][thm_fqn] = [x for x in ax_csv.split(",") if x]
        elif tag == "CUSTOM_AXIOM":
            info["custom_axioms"].append(payload)

    return True, errors, info


def _extract_lean_code_from_compile_result(payload: Any, tmp_dir: Path) -> str | None:
    if isinstance(payload, dict):
        for key in (
            "lean_source",
            "lean_code",
            "generated_lean",
            "witness_lean",
            "dubutuiyi_lean",
            "lean_theorem",
            "lean_output",
            "code",
        ):
            val = payload.get(key)
            if isinstance(val, str) and val.strip():
                return val
        for key in ("output_path", "lean_path", "witness_path", "generated_file"):
            p_val = payload.get(key)
            if isinstance(p_val, str) and Path(p_val).is_file():
                return Path(p_val).read_text(encoding="utf-8")
        for sub_key in ("witness", "certificate", "artifact", "firewall2_certificate", "result"):
            sub = payload.get(sub_key)
            if isinstance(sub, dict):
                found = _extract_lean_code_from_compile_result(sub, tmp_dir)
                if found:
                    return found
    for f in sorted(tmp_dir.glob("*.lean")):
        return f.read_text(encoding="utf-8")
    return None


def _make_quotient_blindness_ir_spec(*, include_closed: bool = True) -> dict[str, Any]:
    premises = [
        {"op": "atom", "name": "hAgree"},
        {"op": "atom", "name": "hYes"},
        {"op": "atom", "name": "hNo"},
    ]
    if include_closed:
        premises.append({"op": "atom", "name": "hClosed"})
    return {
        "schema_version": "typed_ir_v1",
        "case_id": "e2e_a5_quotient_blindness",
        "stage": "compile",
        "declarations": [
            {
                "kind": "sys",
                "id": "S_qb",
                "carrier": {"kind": "Nat"},
                "scale_sort": "natOrderedScale",
            },
            {
                "kind": "law",
                "id": "quotient_blindness_inst",
                "stratum": "S1/0ax",
                "resolved_ref": "quotient_blindness",
                "params": {
                    "U": "Type",
                    "R": "U -> U -> Prop",
                    "P": "U -> Prop",
                    "C": "U -> Prop",
                    "u1": "U",
                    "u2": "U",
                },
                "premises": premises,
                "conclusion": {"op": "raw_conclusion", "text": "¬ (∀ u, C u ↔ P u)"},
            },
        ],
        "query": {
            "kind": "compile",
            "law_id": "quotient_blindness_inst",
            "system_id": "S_qb",
            "theorem": "Daoli.Target.同盲不可两全",
        },
    }


def _make_cross_species_ir_spec(*, include_standpoint: bool = True) -> dict[str, Any]:
    names = [
        "hInit",
        "hPass",
        "hObsCompat",
        "hRelEdge",
        "hCov",
        "hSub",
        "hPStep",
        "hProjInit",
        "hQStep",
        "hOpen",
        "hRev",
    ]
    if include_standpoint:
        names.insert(6, "hNoSelfOther")
    return {
        "schema_version": "typed_ir_v1",
        "case_id": "e2e_a5_cross_species",
        "stage": "compile",
        "declarations": [
            {
                "kind": "law",
                "id": "cross_species_inst",
                "stratum": "S1/0ax",
                "resolved_ref": "cross_species_convergence",
                "premises": [{"op": "atom", "name": nm} for nm in names],
                "conclusion": {"op": "SeeingTheWayBundle"},
            }
        ],
        "query": {
            "kind": "compile",
            "law_id": "cross_species_inst",
            "theorem": "Daoli.Target.Way.跨种同道收敛",
        },
    }


def _make_fw2_smuggle_ir_spec(
    *,
    dep_target: bool = True,
    vacuous_law: bool = False,
    cert_mode: bool = False,
) -> dict[str, Any]:
    target_sig = "D -> V -> Prop" if dep_target else "V -> Prop"
    premises = (
        [{"op": "bool", "value": False}]
        if vacuous_law
        else [{"op": "ge", "left": "d", "right": 0}]
    )
    conclusion = (
        {"op": "bool", "value": True}
        if vacuous_law
        else {"op": "eq", "left": "v", "right": 0}
    )
    law_decl: dict[str, Any] = {
        "kind": "law",
        "id": "entailment",
        "stratum": "S1/0ax",
        "premises": premises,
        "conclusion": conclusion,
        "params": {"d": "D", "v": "V"},
        "target_type": target_sig,
    }
    if cert_mode and not vacuous_law:
        law_decl["param_indep_cert"] = {"d": 1, "v": 0, "v0": 1}
        stage = "refute"
        query: dict[str, Any] = {
            "kind": "param_indep",
            "law_id": "entailment",
            "theorem": "ParamIndep.cannot_entail_dep",
        }
    else:
        law_decl["target_stratum"] = "S3"
        stage = "compile"
        query = {"kind": "typecheck", "law_id": "entailment"}

    return {
        "schema_version": "typed_ir_v1",
        "case_id": "e2e_a5_fw2_smuggle",
        "stage": stage,
        "declarations": [
            {
                "kind": "sys",
                "id": "D",
                "carrier": {"kind": "Fin", "n": 2},
                "scale_sort": "natOrderedScale",
                "enums": [".small", ".frontier"],
            },
            {
                "kind": "sys",
                "id": "V",
                "carrier": {"kind": "Fin", "n": 2},
                "scale_sort": "natOrderedScale",
                "enums": [".生生", ".closed"],
            },
            law_decl,
        ],
        "query": query,
    }


def _make_refutable_fin_n_ir_spec() -> dict[str, Any]:
    return {
        "schema_version": "typed_ir_v1",
        "case_id": "G19_e2e_a5_fin4",
        "stage": "compile",
        "declarations": [
            {
                "kind": "sys",
                "id": "S",
                "carrier": {"kind": "Fin", "n": "n"},
                "scale_sort": "natOrderedScale",
                "relation_variables": ["R"],
                "predicate_variables": ["P"],
            },
            {
                "kind": "law",
                "id": "whole",
                "stratum": "S1/0ax",
                "premises": [
                    {"op": "irreflexive", "rel": "R"},
                    {"op": "serial", "rel": "R"},
                    {"op": "asymmetric", "rel": "R"},
                    {"op": "closed", "rel": "R", "predicate": "P"},
                    {"op": "exists_p", "predicate": "P"},
                ],
                "conclusion": {"op": "forall_p", "predicate": "P"},
            },
        ],
        "query": {
            "kind": "bounded_synthesis",
            "system_id": "S",
            "law_id": "whole",
            "bound_n": 4,
            "smt": "off",
        },
    }


class TestE2EA5CompilerTargetAAndDSL(unittest.TestCase):
    """Opaque-box tests for F12 (CompilerTarget.lean) and F13 (Target A & DaoliDSL)."""

    # ------------------------------------------------------------------
    # Tier 1: Feature F12 — CompilerTarget.lean Public Facade & Daoli.EN.Target
    # ------------------------------------------------------------------

    def test_t1_f12_01_lakefile_four_lib_split_and_compiler_target_build(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        lake_cfg = _load_lakefile(lean_dir)
        libs = _lean_libs_by_name(lake_cfg)

        for lib_name in EXPECTED_FOUR_LIBS:
            self.assertIn(lib_name, libs, f"Missing [[lean_lib]] {lib_name!r} in lakefile.toml")

        ct_files = _resolve_lib_root_files(lean_dir, libs["CompilerTarget"])
        self.assertTrue(ct_files, "CompilerTarget has no resolved root Lean files")
        for fp in ct_files:
            self.assertTrue(fp.is_file(), f"Missing CompilerTarget source: {fp}")
            self.assertEqual(scan_banned_words(fp.read_text(encoding="utf-8")), [])

        if should_skip_live_lean("CompilerTarget.olean", repo_root=root, require_lake_build=True):
            self.skipTest("EXACT_LEAN=0: skipping lake build of 4-library split")
        proc = _run_lake_build(lean_dir, list(EXPECTED_FOUR_LIBS))
        self.assertEqual(
            proc.returncode,
            0,
            f"lake build of 4-library split failed:\n{proc.stdout}\n{proc.stderr}",
        )

        # Verify CompilerTarget compiles standalone with -DwarningAsError=true and 0 sorry
        for fp in ct_files:
            src = fp.read_text(encoding="utf-8")
            self.assertNotRegex(_strip_lean_comments(src), r"\bsorry\b")
            comp = compile_lean_snippet(root, src, module_name="E2ECTStandalone")
            self.assertEqual(
                comp.returncode,
                0,
                f"CompilerTarget failed -DwarningAsError=true:\n{comp.stdout}\n{comp.stderr}",
            )

    def test_t1_f12_02_compiler_target_olean_zero_axioms_and_12_prefix_imports(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        libs = _lean_libs_by_name(_load_lakefile(lean_dir))
        self.assertIn("CompilerTarget", libs)
        ct_files = _resolve_lib_root_files(lean_dir, libs["CompilerTarget"])
        self.assertTrue(ct_files)
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for two-process audit")

        for fp in ct_files:
            ok, errs, info = _audit_lean_module_two_process(root, fp)
            self.assertTrue(ok, f"Two-process .olean audit failed for {fp}: {errs}")
            self.assertEqual(info["custom_axioms"], [], f"Custom axioms found: {info['custom_axioms']}")

            bad_mods = sorted(m for m in info["modules"] if not _is_allowed_core_mod(m))
            self.assertEqual(
                bad_mods,
                [],
                f"CompilerTarget transitive imports exceed 12-prefix allowlist: {bad_mods}",
            )

            theorems = {k: v for k, v in info["axioms"].items()}
            self.assertTrue(theorems, "CompilerTarget exported zero theorems")
            for thm_fqn, axs in theorems.items():
                self.assertEqual(axs, [], f"Theorem {thm_fqn} has non-empty axioms {axs}")

        consumer = compile_lean_snippet(root, "import CompilerTarget\nsection\nend\n", module_name="E2EConsumer")
        self.assertEqual(
            consumer.returncode,
            0,
            f"Independent consumer `import CompilerTarget` failed:\n{consumer.stdout}\n{consumer.stderr}",
        )

    def test_t1_f12_03_daoli_en_target_rfl_mirror_parity(self) -> None:
        root = find_repo_root()
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for EN mirror probe")
        lean_bin, lake_lean_path = resolve_pinned_lean_env(root)
        nonce = f"MIRROR_{secrets.token_hex(8)}"
        probe = f"""import Lean.Elab.Command
import CompilerTarget

#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let env ← _root_.Lean.MonadEnv.getEnv
  let some ctIdx := env.getModuleIdx? `CompilerTarget
    | throwError "CompilerTarget module not loaded"
  let md := env.header.moduleData[ctIdx.toNat]!
  let mut enList : List _root_.Lean.Name := []
  for n in md.constNames do
    let s := toString n
    if s.startsWith "Daoli.EN.Target." then
      enList := n :: enList
  _root_.IO.println s!"{nonce}:EN_COUNT={{enList.length}}"
  for enName in enList do
    let some (.defnInfo enVal) := env.find? enName
      | _root_.IO.println s!"{nonce}:ERR:{{enName}}:not_defn"
        continue
    match enVal.value with
    | .const natName lvls =>
      let some natInfo := env.find? natName
        | _root_.IO.println s!"{nonce}:ERR:{{enName}}:missing_nat:{{natName}}"
          continue
      if enVal.levelParams.length != natInfo.levelParams.length then
        _root_.IO.println s!"{nonce}:ERR:{{enName}}:lvl_mismatch"
      else if lvls != enVal.levelParams.map _root_.Lean.Level.param then
        _root_.IO.println s!"{nonce}:ERR:{{enName}}:lvl_param_order"
      else
        let canon := (List.range enVal.levelParams.length).map (fun i => _root_.Lean.Level.param (_root_.Lean.Name.mkSimple s!"_u{{i}}"))
        let tEn := enVal.type.instantiateLevelParams enVal.levelParams canon
        let tNat := natInfo.type.instantiateLevelParams natInfo.levelParams canon
        if tEn == tNat then
          _root_.IO.println s!"{nonce}:OK:{{enName}}={{natName}}"
        else
          _root_.IO.println s!"{nonce}:ERR:{{enName}}:type_mismatch"
    | _ =>
      _root_.IO.println s!"{nonce}:ERR:{{enName}}:body_not_const_alias"
"""
        with tempfile.TemporaryDirectory(prefix="e2e_en_mirror_") as tmp:
            env = os.environ.copy()
            env["LEAN_PATH"] = lake_lean_path
            with lean_slot_context(root):
                proc = subprocess.run(
                    [lean_bin, "-j", lean_jobs(), "-DwarningAsError=true", "--stdin"],
                    cwd=tmp,
                    env=env,
                    input=probe,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
            self.assertEqual(proc.returncode, 0, f"Mirror probe failed:\n{proc.stdout}\n{proc.stderr}")

        ok_lines = [ln for ln in proc.stdout.splitlines() if ln.startswith(f"{nonce}:OK:")]
        err_lines = [ln for ln in proc.stdout.splitlines() if ln.startswith(f"{nonce}:ERR:")]
        self.assertEqual(err_lines, [], f"Daoli.EN.Target mirror parity errors: {err_lines}")
        self.assertGreater(len(ok_lines), 0, "Expected non-empty Daoli.EN.Target mirrors")

    def test_t1_f12_04_coupled_pair_scale_and_cyclic_invariant_polymorphic(self) -> None:
        root = find_repo_root()
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for polymorphic coupledPairScale probe")
        snippet = """import CompilerTarget

section
open Becoming.Kernel.DissipativeOpen
open Becoming.Kernel.Modal

def testIntScale : OrderedScale Int where
  le := (· ≤ ·)
  add := (· + ·)
  zero := 0
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  add_le_add := fun h1 h2 => Int.add_le_add h1 h2
  add_zero := Int.add_zero
  zero_add := Int.zero_add

theorem test_int_interchange : Interchange testIntScale := by
  intro a b c d
  change (a + b) + (c + d) = (a + c) + (b + d)
  rw [Int.add_assoc, Int.add_left_comm b c d, ← Int.add_assoc]

theorem test_int_right_cancellative : RightCancellative testIntScale := by
  intro a b c h
  change a + c ≤ b + c at h
  exact Int.le_of_add_le_add_right h

def pairNatScale : OrderedScale (Nat × Nat) where
  le a b := a.1 ≤ b.1 ∧ a.2 ≤ b.2
  add a b := (a.1 + b.1, a.2 + b.2)
  zero := (0, 0)
  le_refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun h1 h2 => ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  add_le_add := fun h1 h2 => ⟨Nat.add_le_add h1.1 h2.1, Nat.add_le_add h1.2 h2.2⟩
  add_zero a := Eq.trans
    (congrArg (fun x => (x, a.2 + 0)) (Nat.add_zero a.1))
    (congrArg (a.1, ·) (Nat.add_zero a.2))
  zero_add a := Eq.trans
    (congrArg (fun x => (x, 0 + a.2)) (Nat.zero_add a.1))
    (congrArg (a.1, ·) (Nat.zero_add a.2))

theorem test_pair_interchange : Interchange pairNatScale := by
  intro a b c d
  change ((a.1 + b.1) + (c.1 + d.1), (a.2 + b.2) + (c.2 + d.2)) =
    ((a.1 + c.1) + (b.1 + d.1), (a.2 + c.2) + (b.2 + d.2))
  exact Eq.trans
    (congrArg (·, (a.2 + b.2) + (c.2 + d.2))
      (Eq.trans (Nat.add_assoc a.1 b.1 (c.1 + d.1))
        (Eq.trans (congrArg (a.1 + ·) (Nat.add_left_comm b.1 c.1 d.1))
          (Nat.add_assoc a.1 c.1 (b.1 + d.1)).symm)))
    (congrArg (((a.1 + c.1) + (b.1 + d.1)), ·)
      (Eq.trans (Nat.add_assoc a.2 b.2 (c.2 + d.2))
        (Eq.trans (congrArg (a.2 + ·) (Nat.add_left_comm b.2 c.2 d.2))
          (Nat.add_assoc a.2 c.2 (b.2 + d.2)).symm)))

theorem test_pair_right_cancellative : RightCancellative pairNatScale := by
  intro _ _ _ h
  exact ⟨natOrderedScale_rightCancellative h.1, natOrderedScale_rightCancellative h.2⟩

theorem nat_pair_check
    (D₁ : DiscreteDissipative Nat natOrderedScale Nat Nat Nat)
    (D₂ : DiscreteDissipative Nat natOrderedScale Nat Nat Nat)
    (Allow : (Nat × Nat) → (Nat × Nat) → Prop)
    (R : Nat)
    (hN : ∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) →
      D₁.inRate u₁ (D₁.out x₁ u₁) + D₂.inRate u₂ (D₂.out x₂ u₂) ≤
      D₁.outRate u₁ (D₁.out x₁ u₁) + D₂.outRate u₂ (D₂.out x₂ u₂)) :
    let D₁₂_sys := Daoli.EN.Target.coupledPairScale natOrderedScale natOrderedScale_interchange D₁ D₂
    let D₁₂ := D₁₂_sys.toProcess Allow
    Closed (procStepRel D₁₂) (fun p => D₁.storage p.1 + D₂.storage p.2 ≤ R) := by
  exact (Daoli.EN.Target.cyclic_pair_scale_invariant natOrderedScale natOrderedScale_interchange
    natOrderedScale_rightCancellative D₁ D₂ R Allow hN).1

theorem pair_nat_check
    (D₁ : DiscreteDissipative (Nat × Nat) pairNatScale Nat Nat Nat)
    (D₂ : DiscreteDissipative (Nat × Nat) pairNatScale Nat Nat Nat)
    (Allow : (Nat × Nat) → (Nat × Nat) → Prop)
    (R : Nat × Nat)
    (hN : ∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) →
      pairNatScale.le
        (pairNatScale.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
        (pairNatScale.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) :
    let D₁₂_sys := Daoli.EN.Target.coupledPairScale pairNatScale test_pair_interchange D₁ D₂
    let D₁₂ := D₁₂_sys.toProcess Allow
    Closed (procStepRel D₁₂) (fun p => pairNatScale.le (pairNatScale.add (D₁.storage p.1) (D₂.storage p.2)) R) := by
  exact (Daoli.EN.Target.cyclic_pair_scale_invariant pairNatScale test_pair_interchange
    test_pair_right_cancellative D₁ D₂ R Allow hN).1

theorem int_pair_check
    (D₁ : DiscreteDissipative Int testIntScale Int Int Int)
    (D₂ : DiscreteDissipative Int testIntScale Int Int Int)
    (Allow : (Int × Int) → (Int × Int) → Prop)
    (R : Int)
    (hN : ∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) →
      testIntScale.le
        (testIntScale.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
        (testIntScale.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) :
    let D₁₂_sys := Daoli.EN.Target.coupledPairScale testIntScale test_int_interchange D₁ D₂
    let D₁₂ := D₁₂_sys.toProcess Allow
    Closed (procStepRel D₁₂) (fun p => testIntScale.le (testIntScale.add (D₁.storage p.1) (D₂.storage p.2)) R) := by
  exact (Daoli.EN.Target.cyclic_pair_scale_invariant testIntScale test_int_interchange
    test_int_right_cancellative D₁ D₂ R Allow hN).1

#print axioms nat_pair_check
#print axioms pair_nat_check
#print axioms int_pair_check
end
"""
        proc = compile_lean_snippet(root, snippet, module_name="E2ECoupledPoly")
        self.assertEqual(
            proc.returncode,
            0,
            f"Polymorphic coupledPairScale check failed:\n{proc.stdout}\n{proc.stderr}",
        )
        self.assertNotIn("sorryAx", proc.stdout)
        self.assertEqual(proc.stdout.count("does not depend on any axioms"), 2)

    def test_t1_f12_05_dl6_392_constant_pins_and_env_decls_audited(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        checker = lean_dir / "daoli-l2" / "check_daoli_native.py"
        receipt_p = lean_dir / "daoli-l2" / "daoli-native-verification.json"

        if not should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=root):
            proc = subprocess.run(
                [sys.executable, "-B", str(checker), "--check-only"],
                cwd=str(lean_dir),
                capture_output=True,
                text=True,
                timeout=lean_timeout(600),
            )
            self.assertEqual(proc.returncode, 0, f"check_daoli_native.py failed:\n{proc.stdout}\n{proc.stderr}")
            self.assertIn("decls=227", proc.stdout)
            self.assertIn("decls=85", proc.stdout)
            self.assertIn("decls=80", proc.stdout)

        receipt = loads_exact_json(receipt_p.read_text(encoding="utf-8"))
        self.assertEqual(receipt["total_theorems"], 61)
        self.assertEqual(receipt["total_abbrevs_pinned"], 58)
        self.assertEqual(receipt["total_unexpanders_roundtripped"], 52)
        decls_counts = [
            receipt["files"][k]["env_decls_audited"]
            for k in (
                "daoli-l2/DaoliNativeKernel.lean",
                "daoli-l2/DaoliNativePeriphery.lean",
                "daoli-l2/DaoliNativeSynthesis.lean",
            )
        ]
        self.assertEqual(decls_counts, [227, 85, 80])
        self.assertEqual(sum(decls_counts), 392)

    # ------------------------------------------------------------------
    # Tier 1: Feature F13 — Target A Compiler & Isolated DaoliDSL
    # ------------------------------------------------------------------

    def test_t1_f13_01_target_a_compiles_valid_s1_quotient_blindness_zero_axioms(self) -> None:
        root = find_repo_root()
        spec = _make_quotient_blindness_ir_spec(include_closed=True)
        with tempfile.TemporaryDirectory(prefix="e2e_t1_f13_01_") as td:
            td_p = Path(td)
            spec_p = td_p / "qb_valid.json"
            spec_p.write_text(json.dumps(spec), encoding="utf-8")

            skip_lean = should_skip_live_lean("CompilerTarget.olean", repo_root=root)
            compile_args = ["compile", str(spec_p), "--no-verify-lean", "--json"] if skip_lean else ["compile", str(spec_p), "--json"]
            proc = run_daoli_cli(root, compile_args)
            self.assertEqual(
                proc.returncode,
                0,
                f"Target A compile failed on valid [S1] claim:\n{proc.stdout}\n{proc.stderr}",
            )
            payload = loads_exact_json(proc.stdout)
            lean_code = _extract_lean_code_from_compile_result(payload, td_p)
            self.assertIsNotNone(lean_code, f"No Lean source returned by compile: {payload}")
            self.assertIn("CompilerTarget", lean_code)
            self.assertNotRegex(lean_code, r"\bsorry\b")

            thm_names = re.findall(r"(?:theorem|lemma)\s+(«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)", lean_code)
            self.assertTrue(thm_names, f"No theorem declaration found in Target A output:\n{lean_code}")
            if not skip_lean:
                ax_probe = lean_code + "\n" + "\n".join(f"#print axioms {nm}" for nm in thm_names) + "\n"
                comp = compile_lean_snippet(root, ax_probe, module_name="E2ETargetAQB")
                self.assertEqual(comp.returncode, 0, f"Lean compile failed:\n{comp.stdout}\n{comp.stderr}")
                self.assertEqual(comp.stdout.count("does not depend on any axioms"), len(thm_names))

    def test_t1_f13_02_target_a_localizes_missing_premise(self) -> None:
        root = find_repo_root()
        spec = _make_quotient_blindness_ir_spec(include_closed=False)
        with tempfile.TemporaryDirectory(prefix="e2e_t1_f13_02_") as td:
            spec_p = Path(td) / "qb_missing_closed.json"
            spec_p.write_text(json.dumps(spec), encoding="utf-8")

            proc = run_daoli_cli(root, ["compile", str(spec_p), "--json"])
            self.assertNotEqual(proc.returncode, 0, "Expected compile failure when hClosed is omitted")
            combined = f"{proc.stdout}\n{proc.stderr}"
            self.assertRegex(combined, r"hClosed|Closed|闭")
            payload = loads_exact_json(proc.stdout)
            serialized = json.dumps(payload, ensure_ascii=False)
            self.assertRegex(serialized, r"missing|localized|premise|hClosed")

    def test_t1_f13_03_target_a_emits_compilable_fin_n_witness_theorem(self) -> None:
        root = find_repo_root()
        spec = _make_refutable_fin_n_ir_spec()
        with tempfile.TemporaryDirectory(prefix="e2e_t1_f13_03_") as td:
            td_p = Path(td)
            spec_p = td_p / "fin4_refute.json"
            spec_p.write_text(json.dumps(spec), encoding="utf-8")

            skip_lean = should_skip_live_lean("CompilerTarget.olean", repo_root=root)
            compile_args = ["compile", str(spec_p), "--bound-n", "4", "--json"]
            if skip_lean:
                compile_args.append("--no-verify-lean")
            proc = run_daoli_cli(root, compile_args)
            self.assertIn(proc.returncode, (0, 3), f"Unexpected exit code:\n{proc.stdout}\n{proc.stderr}")
            payload = loads_exact_json(proc.stdout)
            if not skip_lean:
                lean_code = _extract_lean_code_from_compile_result(payload, td_p)
                self.assertIsNotNone(lean_code, f"No Fin n witness theorem emitted: {payload}")
                self.assertNotRegex(lean_code, r"\bsorry\b|\bnative_decide\b|Nat\.lt_of_sub_eq_succ")
                self.assertRegex(lean_code, r"Fin\s+4|Fin\s+\d+")

                thm_names = re.findall(r"(?:theorem)\s+(«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)", lean_code)
                self.assertTrue(thm_names, "No witness theorem name emitted")
                ax_probe = lean_code + "\n" + "\n".join(f"#print axioms {nm}" for nm in thm_names) + "\n"
                comp = compile_lean_snippet(root, ax_probe, module_name="E2EFinNWitness")
                self.assertEqual(comp.returncode, 0, f"Emitted Fin n witness failed Lean:\n{comp.stdout}\n{comp.stderr}")
                self.assertEqual(comp.stdout.count("does not depend on any axioms"), len(thm_names))
            else:
                self.assertEqual(payload.get("verdict"), "REFUTED", payload)

    def test_t1_f13_04_target_a_firewall2_blocks_s1_to_s3_and_emits_dubutuiyi(self) -> None:
        root = find_repo_root()
        for dep in (False, True):
            with self.subTest(dep_target=dep):
                static_spec = _make_fw2_smuggle_ir_spec(dep_target=dep, vacuous_law=False, cert_mode=False)
                cert_spec = _make_fw2_smuggle_ir_spec(dep_target=dep, vacuous_law=False, cert_mode=True)
                with tempfile.TemporaryDirectory(prefix="e2e_t1_f13_04_") as td:
                    td_p = Path(td)
                    static_p = td_p / "fw2_static.json"
                    cert_p = td_p / "fw2_cert.json"
                    static_p.write_text(json.dumps(static_spec), encoding="utf-8")
                    cert_p.write_text(json.dumps(cert_spec), encoding="utf-8")

                    proc = run_daoli_cli(root, ["compile", str(static_p), "--json"])
                    self.assertEqual(
                        proc.returncode,
                        4,
                        f"Expected exit 4 for E-FW2-SMUGGLE:\n{proc.stdout}\n{proc.stderr}",
                    )
                    payload = loads_exact_json(proc.stdout)
                    blob = json.dumps(payload, ensure_ascii=False)
                    self.assertTrue(
                        "E-FW2-SMUGGLE" in blob or "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN" in blob,
                        f"Missing Firewall 2 error code in {blob}",
                    )
                    self.assertIn("firewall2_note", payload)
                    self.assertIsNone(_extract_lean_code_from_compile_result(payload, td_p))

                    skip_lean = should_skip_live_lean("CompilerTarget.olean", repo_root=root)
                    refute_args = ["refute", str(cert_p), "--no-verify-lean", "--json"] if skip_lean else ["refute", str(cert_p), "--json"]
                    cert_proc = run_daoli_cli(root, refute_args)
                    self.assertEqual(
                        cert_proc.returncode,
                        3,
                        f"Expected exit 3 for ParamIndep cert:\n{cert_proc.stdout}\n{cert_proc.stderr}",
                    )
                    cert_payload = loads_exact_json(cert_proc.stdout)
                    self.assertEqual(cert_payload.get("verdict"), "REFUTED")
                    if not skip_lean:
                        lean_code = _extract_lean_code_from_compile_result(cert_payload, td_p)
                        self.assertIsNotNone(lean_code, f"Expected 独不推义 Lean theorem in {cert_payload}")
                        self.assertNotRegex(lean_code, r"\bsorry\b")
                        self.assertRegex(lean_code, r"cannot_entail|独不推义")

                        thm_names = re.findall(r"(?:theorem)\s+(«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)", lean_code)
                        self.assertTrue(thm_names)
                        ax_probe = lean_code + "\n" + "\n".join(f"#print axioms {nm}" for nm in thm_names) + "\n"
                        comp = compile_lean_snippet(root, ax_probe, module_name="E2EDuBuTuiYi")
                        self.assertEqual(comp.returncode, 0, f"独不推义 theorem failed Lean:\n{comp.stdout}\n{comp.stderr}")
                        self.assertEqual(comp.stdout.count("does not depend on any axioms"), len(thm_names))

    def test_t1_f13_05_daoli_dsl_unidirectional_import_and_isolation(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        libs = _lean_libs_by_name(_load_lakefile(lean_dir))
        self.assertIn("DaoliDSL", libs)
        self.assertIn("CompilerTarget", libs)
        dsl_files = _resolve_lib_root_files(lean_dir, libs["DaoliDSL"])
        self.assertTrue(dsl_files)
        dsl_text = "\n".join(f.read_text(encoding="utf-8") for f in dsl_files if f.is_file())
        self.assertRegex(dsl_text, r"\bimport\s+CompilerTarget\b")
        if should_skip_live_lean("CompilerTarget.olean", "DaoliDSL.olean", repo_root=root, require_lake_build=True):
            self.skipTest("EXACT_LEAN=0: skipping lake build DaoliDSL")

        proc = _run_lake_build(lean_dir, ["DaoliDSL"])
        self.assertEqual(proc.returncode, 0, f"lake build DaoliDSL failed:\n{proc.stdout}\n{proc.stderr}")

        ct_files = _resolve_lib_root_files(lean_dir, libs["CompilerTarget"])
        for fp in ct_files:
            ok, errs, info = _audit_lean_module_two_process(root, fp)
            self.assertTrue(ok, f"CompilerTarget audit failed: {errs}")
            for mod in info["modules"]:
                self.assertFalse(
                    mod == "DaoliDSL" or mod.startswith("DaoliDSL.") or mod.startswith("Daoli.DSL"),
                    f"CompilerTarget imports DaoliDSL module {mod!r}",
                )

        dsl_probe = """import DaoliDSL

theorem e2e_dsl_probe {U : Type} {R : U → U → Prop} {P C : U → Prop} {u₁ u₂ : U}
    (hA : R u₁ u₂) (hY : P u₁) (hN : ¬ P u₂) (hC : Becoming.Kernel.Modal.Closed R C) :
    ¬ (∀ u, C u ↔ P u) :=
  Daoli.EN.Target.quotient_blindness_no_exact_cert hA hY hN hC

#print axioms e2e_dsl_probe
"""
        comp = compile_lean_snippet(root, dsl_probe, module_name="E2EDSLProbe")
        self.assertEqual(comp.returncode, 0, f"DaoliDSL probe failed:\n{comp.stdout}\n{comp.stderr}")
        self.assertIn("does not depend on any axioms", comp.stdout)

    # ------------------------------------------------------------------
    # Tier 2: Feature F12 — Boundary, Corner & Negative-Tamper Cases
    # ------------------------------------------------------------------

    def test_t2_f12_01_compiler_target_forbids_lean_mathlib_periphery_way_dsl(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        libs = _lean_libs_by_name(_load_lakefile(lean_dir))
        ct_files = _resolve_lib_root_files(lean_dir, libs["CompilerTarget"])
        self.assertTrue(ct_files)
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for transitive closure audit")

        for fp in ct_files:
            ok, errs, info = _audit_lean_module_two_process(root, fp)
            self.assertTrue(ok, f"CompilerTarget audit failed: {errs}")
            for mod in info["modules"]:
                for bad_pref in FORBIDDEN_CORE_PREFIXES:
                    self.assertFalse(
                        mod == bad_pref or mod.startswith(bad_pref + "."),
                        f"Forbidden module {mod!r} found in CompilerTarget transitive closure",
                    )

        with tempfile.TemporaryDirectory(prefix="e2e_t2_f12_01_") as td:
            tamper_fp = Path(td) / "TamperCore.lean"
            tamper_fp.write_text("import Mathlib.Data.Real.Basic\ntheorem t : True := trivial\n", encoding="utf-8")
            ok, _errs, info = _audit_lean_module_two_process(root, tamper_fp)
            if ok:
                bad_mods = [m for m in info["modules"] if not _is_allowed_core_mod(m)]
                self.assertTrue(bad_mods, "Mathlib import should violate 12-prefix core allowlist")

    def test_t2_f12_02_daoli_en_target_mirror_rejects_unmirrored_or_mismatched(self) -> None:
        root = find_repo_root()
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for EN mirror bijection check")
        lean_bin, lake_lean_path = resolve_pinned_lean_env(root)
        nonce = f"BIJ_{secrets.token_hex(8)}"
        probe = f"""import Lean.Elab.Command
import CompilerTarget

#eval show _root_.Lean.Elab.Command.CommandElabM Unit from do
  let env ← _root_.Lean.MonadEnv.getEnv
  let some ctIdx := env.getModuleIdx? `CompilerTarget
    | throwError "CompilerTarget not loaded"
  let md := env.header.moduleData[ctIdx.toNat]!
  let mut enTargets : _root_.Std.HashSet _root_.Lean.Name := {{}}
  let mut natThms : List _root_.Lean.Name := []
  for n in md.constNames do
    let s := toString n
    if s.startsWith "Daoli.EN.Target." then
      if let some (.defnInfo dVal) := env.find? n then
        if let .const target _ := dVal.value then
          enTargets := enTargets.insert target
    else if s.startsWith "Daoli.Target." then
      let hasInternalSeg := (s.splitOn ".").any (fun seg => seg.startsWith "_")
      let isStructAux := env.isProjectionFn n || s.endsWith ".sizeOf_spec" || s.endsWith ".injEq" || s.endsWith ".inj"
      if !hasInternalSeg && !isStructAux then
        if let some (.thmInfo _) := env.find? n then
          natThms := n :: natThms
  for t in natThms do
    if !enTargets.contains t then
      _root_.IO.println s!"{nonce}:UNMIRRORED:{{t}}"
  _root_.IO.println s!"{nonce}:CHECKED:{{natThms.length}}:{{enTargets.size}}"
"""
        with tempfile.TemporaryDirectory(prefix="e2e_t2_f12_02_") as td:
            env = os.environ.copy()
            env["LEAN_PATH"] = lake_lean_path
            with lean_slot_context(root):
                proc = subprocess.run(
                    [lean_bin, "-j", lean_jobs(), "-DwarningAsError=true", "--stdin"],
                    cwd=td,
                    env=env,
                    input=probe,
                    capture_output=True,
                    text=True,
                    timeout=120,
                )
            self.assertEqual(proc.returncode, 0, f"Mirror bijective probe failed:\n{proc.stdout}\n{proc.stderr}")

        unmirrored = [ln for ln in proc.stdout.splitlines() if ln.startswith(f"{nonce}:UNMIRRORED:")]
        self.assertEqual(unmirrored, [], f"Unmirrored Daoli.Target theorems found: {unmirrored}")

        bad_mirror = compile_lean_snippet(
            root,
            "import CompilerTarget\nexample : (fun (n : Nat) => n = n) = (fun (n : Nat) => n ≤ n) := rfl\n",
            module_name="E2EBadMirror",
        )
        self.assertNotEqual(bad_mirror.returncode, 0)

    def test_t2_f12_03_coupled_pair_scale_preserves_historical_nat_signatures(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        dissipative_lean = lean_dir / "becoming" / "Becoming" / "Kernel" / "DissipativeOpen.lean"
        self.assertTrue(dissipative_lean.is_file())
        hist_src = dissipative_lean.read_text(encoding="utf-8")
        self.assertIn("theorem cyclic_pair_dissipative_invariant", hist_src)
        self.assertIn("DiscreteDissipative Nat natOrderedScale", hist_src)
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for negative Lean check")

        bad_poly = compile_lean_snippet(
            root,
            """import CompilerTarget
open Becoming.Kernel.DissipativeOpen
theorem missing_rc {V : Type} (M : OrderedScale V) (hI : Interchange M)
    {X₁ U₁ Y₁ X₂ U₂ Y₂ : Type}
    (D₁ : DiscreteDissipative V M X₁ U₁ Y₁) (D₂ : DiscreteDissipative V M X₂ U₂ Y₂)
    (Allow : (X₁ × X₂) → (U₁ × U₂) → Prop) (R : V)
    (hN : ∀ x₁ x₂ u₁ u₂, Allow (x₁, x₂) (u₁, u₂) →
      M.le (M.add (D₁.inRate u₁ (D₁.out x₁ u₁)) (D₂.inRate u₂ (D₂.out x₂ u₂)))
           (M.add (D₁.outRate u₁ (D₁.out x₁ u₁)) (D₂.outRate u₂ (D₂.out x₂ u₂)))) :=
  Daoli.EN.Target.cyclic_pair_scale_invariant M hI D₁ D₂ Allow R hN
""",
            module_name="E2EMissingRC",
        )
        self.assertNotEqual(bad_poly.returncode, 0)

    def test_t2_f12_04_dl6_daoli_native_kernel_pins_and_605_modules_intact(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        checker = lean_dir / "daoli-l2" / "check_daoli_native.py"
        dag_tool = root / "tools" / "research" / "daoli_glyph_dag.py"
        dag_json = root / "theories" / "becoming" / "results" / "data" / "daoli-glyph-dag.json"

        dag_data = loads_exact_json(dag_json.read_text(encoding="utf-8"))
        self.assertEqual(len(dag_data.get("roots", [])), 30)
        if str(dag_data.get("schema_version", "")) >= "3.0.0":
            expected_formal = 269
        elif "lexical_substrate" in dag_data:
            expected_formal = 253
        else:
            expected_formal = 233
        self.assertEqual(len(dag_data.get("roots", [])) + len(dag_data.get("derived", [])), expected_formal)

        dag_proc = subprocess.run(
            [sys.executable, "-B", str(dag_tool)],
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=120,
        )
        self.assertEqual(dag_proc.returncode, 0, f"daoli_glyph_dag.py failed:\n{dag_proc.stdout}\n{dag_proc.stderr}")

        if not should_skip_live_lean("Becoming/Kernel/Modal.olean", repo_root=root):
            native_proc = subprocess.run(
                [sys.executable, "-B", str(checker), "--check-only"],
                cwd=str(lean_dir),
                capture_output=True,
                text=True,
                timeout=lean_timeout(600),
            )
            self.assertEqual(native_proc.returncode, 0, f"check_daoli_native.py failed:\n{native_proc.stdout}\n{native_proc.stderr}")
            self.assertIn("decls=227", native_proc.stdout)
            self.assertIn("decls=85", native_proc.stdout)
            self.assertIn("decls=80", native_proc.stdout)

    def test_t2_f12_05_compiler_target_rejects_stratum3_glyphs_and_hijack_prefixes(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        libs = _lean_libs_by_name(_load_lakefile(lean_dir))
        ct_files = _resolve_lib_root_files(lean_dir, libs["CompilerTarget"])
        self.assertTrue(ct_files)
        if should_skip_live_lean("CompilerTarget.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget.olean unavailable for stratum-3/hijack audit")

        for fp in ct_files:
            ok, errs, info = _audit_lean_module_two_process(root, fp)
            self.assertTrue(ok, f"CompilerTarget audit failed: {errs}")
            for decl_fqn in info["decls"]:
                self.assertEqual(set(decl_fqn) & STRATUM3_GLYPHS, set(), f"Stratum-3 glyph in {decl_fqn}")
                if decl_fqn != "Lean.Parser.Category.daoliPreList":
                    self.assertFalse(decl_fqn.startswith(FORBIDDEN_HIJACK_PREFIXES), f"Hijack prefix in {decl_fqn}")

        for tag, bad_decl in (
            ("stratum3", "def «愿_leak» : Prop := True\n"),
            ("hijack_lean", "def _root_.Lean.CompilerTargetFoo : Prop := True\n"),
            ("hijack_io", "def _root_.IO.EvilTamper : Prop := True\n"),
        ):
            with self.subTest(tamper=tag):
                with tempfile.TemporaryDirectory(prefix=f"e2e_t2_f12_05_{tag}_") as td:
                    tamper_fp = Path(td) / "TamperMod.lean"
                    tamper_fp.write_text(bad_decl, encoding="utf-8")
                    ok, _errs, info = _audit_lean_module_two_process(root, tamper_fp)
                    self.assertTrue(ok)
                    violations = [
                        d for d in info["decls"]
                        if (set(d) & STRATUM3_GLYPHS) or d.startswith(FORBIDDEN_HIJACK_PREFIXES)
                    ]
                    self.assertTrue(violations, f"Failed to detect {tag} tamper in {info['decls']}")

    # ------------------------------------------------------------------
    # Tier 2: Feature F13 — Boundary, Corner & Negative-Tamper Cases
    # ------------------------------------------------------------------

    def test_t2_f13_01_target_a_rejects_sorry_axiom_unsafe_eval_run_cmd_raw_str(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        cdn = _import_check_daoli_native(lean_dir)

        tampers = {
            "sorry": "theorem bad : True := by sorry\n",
            "sorryAx": "theorem bad : False := sorryAx False\n",
            "admit": "theorem bad : True := by admit\n",
            "axiom": "axiom bad_ax : False\n",
            "unsafe": "unsafe def bad_u : Nat := 0\n",
            "implemented_by": "@[implemented_by bad_impl] def bad_f : Nat := 0\n",
            "initialize": "initialize bad_init : IO.Ref Nat ← IO.mkRef 0\n",
            "run_cmd": "run_cmd pure ()\n",
            "#eval": "#eval (1 + 1)\n",
            "#guard_msgs": "#guard_msgs in #check Nat\n",
            "raw_string": 'scoped notation "x" => r#"raw"#\n',
            "plain_string": 'def bad_s : String := "escape"\n',
        }
        for name, snippet in tampers.items():
            with self.subTest(tamper=name):
                code_no_str, lex_errs = cdn.strip_native_lean_source(snippet)
                tok_hit = cdn.FORBIDDEN_SOURCE_TOKENS_RE.search(code_no_str)
                self.assertTrue(
                    bool(lex_errs or tok_hit),
                    f"Forbidden construct {name!r} slipped past lexical guard",
                )

    def test_t2_f13_02_daoli_dsl_cannot_leak_into_compiler_target_olean(self) -> None:
        root = find_repo_root()
        lean_dir = find_lean_toolchain_dir(root)
        libs = _lean_libs_by_name(_load_lakefile(lean_dir))
        ct_files = _resolve_lib_root_files(lean_dir, libs["CompilerTarget"])
        self.assertTrue(ct_files)
        if should_skip_live_lean("CompilerTarget.olean", "DaoliDSL.olean", repo_root=root):
            self.skipTest("EXACT_LEAN=0: CompilerTarget/DaoliDSL .olean unavailable")

        for fp in ct_files:
            ok, errs, info = _audit_lean_module_two_process(root, fp)
            self.assertTrue(ok, f"CompilerTarget audit failed: {errs}")
            self.assertFalse(
                any(m == "DaoliDSL" or m.startswith("DaoliDSL.") for m in info["modules"]),
                "DaoliDSL leaked into CompilerTarget transitive imports",
            )

        with tempfile.TemporaryDirectory(prefix="e2e_t2_f13_02_") as td:
            bad_core = Path(td) / "LeakCore.lean"
            bad_core.write_text("import DaoliDSL\ntheorem ok : True := trivial\n", encoding="utf-8")
            ok, _errs, info = _audit_lean_module_two_process(root, bad_core)
            if ok:
                bad_mods = [m for m in info["modules"] if not _is_allowed_core_mod(m)]
                self.assertTrue(bad_mods, "Import of DaoliDSL must fail 12-prefix Core allowlist")

    def test_t2_f13_03_target_a_blocks_s1_to_s3_and_rejects_vacuous_witness_fabrication(self) -> None:
        root = find_repo_root()
        spec_static = _make_fw2_smuggle_ir_spec(dep_target=True, vacuous_law=False, cert_mode=False)
        spec_cert = _make_fw2_smuggle_ir_spec(dep_target=True, vacuous_law=False, cert_mode=True)
        with tempfile.TemporaryDirectory(prefix="e2e_t2_f13_03a_") as td:
            td_p = Path(td)
            p_static = td_p / "smuggle_static.json"
            p_cert = td_p / "smuggle_cert.json"
            p_static.write_text(json.dumps(spec_static), encoding="utf-8")
            p_cert.write_text(json.dumps(spec_cert), encoding="utf-8")

            proc_static = run_daoli_cli(root, ["compile", str(p_static), "--json"])
            self.assertEqual(proc_static.returncode, 4, f"Expected exit 4:\n{proc_static.stdout}\n{proc_static.stderr}")
            payload_static = loads_exact_json(proc_static.stdout)
            self.assertEqual(payload_static.get("verdict"), "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN")
            self.assertIsNone(_extract_lean_code_from_compile_result(payload_static, td_p))

            skip_lean = should_skip_live_lean("CompilerTarget.olean", repo_root=root)
            refute_args = ["refute", str(p_cert), "--no-verify-lean", "--json"] if skip_lean else ["refute", str(p_cert), "--json"]
            proc = run_daoli_cli(root, refute_args)
            self.assertEqual(proc.returncode, 3, f"Expected exit 3:\n{proc.stdout}\n{proc.stderr}")
            payload = loads_exact_json(proc.stdout)
            self.assertEqual(payload.get("verdict"), "REFUTED")
            if not skip_lean:
                lean_code = _extract_lean_code_from_compile_result(payload, td_p)
                self.assertIsNotNone(lean_code)
                comp = compile_lean_snippet(root, lean_code, module_name="E2EFW2Real")
                self.assertEqual(comp.returncode, 0, f"Lean compile failed:\n{comp.stdout}\n{comp.stderr}")

        spec_vac = _make_fw2_smuggle_ir_spec(dep_target=True, vacuous_law=True, cert_mode=False)
        with tempfile.TemporaryDirectory(prefix="e2e_t2_f13_03b_") as td:
            td_p = Path(td)
            p_vac = td_p / "smuggle_vacuous.json"
            p_vac.write_text(json.dumps(spec_vac), encoding="utf-8")
            proc_vac = run_daoli_cli(root, ["compile", str(p_vac), "--json"])
            self.assertEqual(proc_vac.returncode, 4, f"Expected exit 4:\n{proc_vac.stdout}\n{proc_vac.stderr}")
            payload_vac = loads_exact_json(proc_vac.stdout)
            blob_vac = json.dumps(payload_vac, ensure_ascii=False)
            self.assertTrue("E-FW2-SMUGGLE" in blob_vac or "COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN" in blob_vac)
            lean_vac = _extract_lean_code_from_compile_result(payload_vac, td_p)
            self.assertIsNone(lean_vac, f"Vacuous Firewall 2 claim must NOT fabricate witness theorem: {lean_vac}")

    def test_t2_f13_04_target_a_localizes_missing_premise_for_multiple_laws(self) -> None:
        root = find_repo_root()
        cases = [
            ("quotient_blindness", _make_quotient_blindness_ir_spec(include_closed=False), r"hClosed|Closed|闭"),
            ("cross_species", _make_cross_species_ir_spec(include_standpoint=False), r"hNoSelfOther|StandpointInvariant"),
        ]
        for label, spec, expected_rx in cases:
            with self.subTest(law=label):
                with tempfile.TemporaryDirectory(prefix=f"e2e_t2_f13_04_{label}_") as td:
                    sp = Path(td) / f"{label}.json"
                    sp.write_text(json.dumps(spec), encoding="utf-8")
                    proc = run_daoli_cli(root, ["compile", str(sp), "--json"])
                    self.assertNotEqual(proc.returncode, 0)
                    combined = f"{proc.stdout}\n{proc.stderr}"
                    self.assertRegex(combined, expected_rx)

    def test_t2_f13_05_target_a_compiles_fin_n_witness_and_rejects_propext_tamper(self) -> None:
        root = find_repo_root()
        spec = _make_refutable_fin_n_ir_spec()
        with tempfile.TemporaryDirectory(prefix="e2e_t2_f13_05_") as td:
            td_p = Path(td)
            sp = td_p / "fin4.json"
            sp.write_text(json.dumps(spec), encoding="utf-8")
            skip_lean = should_skip_live_lean("CompilerTarget.olean", repo_root=root)
            compile_args = ["compile", str(sp), "--bound-n", "4", "--json"]
            if skip_lean:
                compile_args.append("--no-verify-lean")
            proc = run_daoli_cli(root, compile_args)
            self.assertIn(proc.returncode, (0, 3))
            payload = loads_exact_json(proc.stdout)
            if not skip_lean:
                lean_code = _extract_lean_code_from_compile_result(payload, td_p)
                self.assertIsNotNone(lean_code)

                thm_names = re.findall(r"(?:theorem)\s+(«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)", lean_code)
                self.assertTrue(thm_names)
                comp = compile_lean_snippet(
                    root,
                    lean_code + "\n" + "\n".join(f"#print axioms {nm}" for nm in thm_names) + "\n",
                    module_name="E2ETargetAFin4",
                )
                self.assertEqual(comp.returncode, 0, f"Valid Fin 4 witness failed:\n{comp.stdout}\n{comp.stderr}")
                self.assertEqual(comp.stdout.count("does not depend on any axioms"), len(thm_names))
            else:
                self.assertEqual(payload.get("verdict"), "REFUTED", payload)

        if not skip_lean:
            propext_probe = """theorem propext_tamper : ¬ ((1 : Fin 2) = 0) := by decide
#print axioms propext_tamper
"""
            comp_bad = compile_lean_snippet(root, propext_probe, module_name="E2EPropextTamper")
            self.assertEqual(comp_bad.returncode, 0)
            self.assertIn("propext", comp_bad.stdout)
            self.assertNotIn("does not depend on any axioms", comp_bad.stdout)


if __name__ == "__main__":
    unittest.main()
