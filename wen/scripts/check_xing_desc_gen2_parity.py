#!/usr/bin/env python3
"""Gen-2 shared-vector parity harness: XingDescCheck <-> daoli-wen-li <-> daoli-kernel-v2.

Pure Python 3 stdlib only, `python3 -B -O` safe, zero floats, zero host paths.

Workflow:
1. Runs `cargo run --quiet --manifest-path wen/Cargo.toml -p daoli-wen-referee
   --example xing_gen2_parity_probe` to emit the neutral Gen-2 JSON vector suite
   (`xing-gen2-vectors/v1`) together with live `daoli-wen-li` and `daoli-kernel-v2`
   verdicts.
2. Writes a temporary Lean 4 runner importing `Dao.Core.WenSemantics.XingDescCheck`
   and executes `cd formal && ./lakew env lean --run <tmp_runner.lean> <tmp_vectors.json>`
   blind to the Rust verdicts.
3. Compares all three kernels on every vector and classifies each vector honestly as:
   - `PARITY_AGREE`: all applicable kernels agree (including pure-LI referee verification
     and non-LI referee refusal).
   - `DOCUMENTED_DIVERGENCE`: known, explicitly pinned architectural divergence whose exact
     3-way verdict tuple matches the documented root cause.
   - `UNEXPECTED_MISMATCH`: any unpinned mismatch OR any drift in a pinned divergence.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

REPO_ROOT = Path(__file__).resolve().parents[2]
FORMAL_DIR = REPO_ROOT / "formal"
DEFAULT_REPORT_REL = Path("wen") / "spec" / "xing_gen2_parity_report.json"
REPORT_SCHEMA = "xing-gen2-parity-report/v1"
VECTORS_SCHEMA = "xing-gen2-vectors/v1"
LEAN_VERDICTS_SCHEMA = "xing-gen2-lean-verdicts/v1"
MIN_VECTOR_COUNT = 24

# Explicitly pinned genuine Lean-vs-Rust divergences. Every entry locks the exact 3-way
# verdict tuple `(lean_accepted, rust_wen_li_accepted, rust_kernel_v2_accepted)` so any
# change in behavior on either side is caught mechanically instead of silently masked.
DOCUMENTED_DIVERGENCES: dict[str, dict[str, object]] = {
    "univ_level_split_13_params_divergence": {
        "divergence_id": "DIV-GEN2-LEVEL-SPLIT-12-VS-32",
        "expected_lean": False,
        "expected_rust_wen_li": True,
        "expected_rust_kernel_v2": True,
        "root_cause": (
            "XingDescCheck.maxSplitParams = 12 fails closed above 12 distinct imax-RHS "
            "universe parameters (returning false, which does not prove semantic "
            "inequality), whereas daoli-wen-li/src/level.rs allows up to 32 split "
            "parameters and daoli-kernel-v2 evaluates up to KernelBudget.max_level_branches."
        ),
        "lean_behavior": "levelEqDec fails closed (false) at 13 imax-RHS params > 12",
        "rust_wen_li_behavior": "level_eq evaluates 2^13 = 8192 branches (13 <= 32) -> accept",
        "rust_kernel_v2_behavior": "verify_unit_cone evaluates 8192 branches -> accept",
    },
    "eta_untyped_nbe_wrong_dom_divergence": {
        "divergence_id": "DIV-GEN2-ETA-TYPED-VS-UNTYPED-NBE",
        "expected_lean": False,
        "expected_rust_wen_li": True,
        "expected_rust_kernel_v2": True,
        "root_cause": (
            "XingDescCheck.dConvFuel performs type-directed eta at the expected Pi domain "
            "Nat and refuses beta reduction when var 0 : Nat fails dCheckFuel against the "
            "lambda's mismatched Bool domain; daoli-wen-li::nbe::conv_ (probe::conv_closed) "
            "and daoli-kernel-v2::is_def_eq_with_ctx perform untyped Lam-vs-Neu eta that "
            "ignores the domain mismatch (sound only because full type checking rejects "
            "ill-typed lambdas beforehand, as locked by "
            "eta_wrong_dom_rejected_by_full_typechecker)."
        ),
        "lean_behavior": "dConvFuel (type-directed eta) rejects mismatched lambda domain",
        "rust_wen_li_behavior": "probe::conv_closed (untyped NbE eta) accepts Lam vs Neu",
        "rust_kernel_v2_behavior": "is_def_eq_with_ctx (untyped Lam-vs-other eta) accepts",
    },
    "hidden_inductive_body_boundary": {
        "divergence_id": "DIV-GEN2-BODY-HIDDEN-IND",
        "expected_lean": False,
        "expected_rust_wen_li": True,
        "expected_rust_kernel_v2": True,
        "root_cause": (
            "daoli-wen-li admits Body::Hidden(Xing::Ind) as an opaque type (blocking "
            "ExtCtor/ExtRec with LiError::HiddenInductive) and daoli-wen-referee linearizes "
            "it as ItemKind::Inductive { shown: false }; Lean XingDesc separates DescIndEnv "
            "(always transparent inductive descriptors) from DSig (isHidden constants only) "
            "and has no hidden-inductive representation."
        ),
        "lean_behavior": "DescIndEnv has no isHidden flag on IndDesc (unrepresentable)",
        "rust_wen_li_behavior": "admits Body::Hidden(Ind), blocks ctor/rec with HiddenInductive",
        "rust_kernel_v2_behavior": "linearizes and verifies opaque Inductive { shown: false }",
    },
}

_LEAN_GEN2_RUNNER = """import Lean
import Dao.Core.WenSemantics.XingDescCheck

open Lean
open Dao.Core.WenSemantics.XingUnifiedMeta (XingLevel WallMask natEqBool natBle)
open Dao.Core.WenSemantics.XingDesc
open Dao.Core.WenSemantics.XingDescCheck

private def parseNat (j : Json) (field : String) : Except String Nat := do
  let v ← j.getObjVal? field
  v.getNat?

private def parseBool (j : Json) (field : String) : Except String Bool := do
  let v ← j.getObjVal? field
  v.getBool?

private def parseStr (j : Json) (field : String) : Except String String := do
  let v ← j.getObjVal? field
  v.getStr?

private def parseArr (j : Json) (field : String) : Except String (Array Json) := do
  let v ← j.getObjVal? field
  v.getArr?

private partial def parseLevel (j : Json) : Except String XingLevel := do
  let k ← parseStr j "k"
  match k with
  | "zero" => pure .zero
  | "param" => pure (.param (← parseNat j "i"))
  | "succ" => pure (.succ (← parseLevel (← j.getObjVal? "a")))
  | "max" =>
    pure (.max (← parseLevel (← j.getObjVal? "a")) (← parseLevel (← j.getObjVal? "b")))
  | "imax" =>
    pure (.imax (← parseLevel (← j.getObjVal? "a")) (← parseLevel (← j.getObjVal? "b")))
  | other => throw s!"unknown level tag: {other}"

private def parseLevels (j : Json) (field : String) : Except String (List XingLevel) := do
  (← parseArr j field).toList.mapM parseLevel

private partial def parseDTm (j : Json) : Except String DTm := do
  let k ← parseStr j "k"
  match k with
  | "var" => pure (.var (← parseNat j "i"))
  | "sort" => pure (.sort (← parseLevel (← j.getObjVal? "l")))
  | "const" => pure (.const (← parseNat j "id") (← parseLevels j "lvls"))
  | "ind" => pure (.ind (← parseNat j "tag") (← parseLevels j "lvls"))
  | "pi" => pure (.pi (← parseDTm (← j.getObjVal? "dom")) (← parseDTm (← j.getObjVal? "cod")))
  | "lam" => pure (.lam (← parseDTm (← j.getObjVal? "dom")) (← parseDTm (← j.getObjVal? "body")))
  | "app" => pure (.app (← parseDTm (← j.getObjVal? "fun")) (← parseDTm (← j.getObjVal? "arg")))
  | "let" =>
    pure (.letBind
      (← parseDTm (← j.getObjVal? "ty"))
      (← parseDTm (← j.getObjVal? "val"))
      (← parseDTm (← j.getObjVal? "body")))
  | "fix" => pure (.fix (← parseDTm (← j.getObjVal? "ty")) (← parseDTm (← j.getObjVal? "body")))
  | "ctor" =>
    pure (.ctor (← parseNat j "tag") (← parseNat j "ci") (← parseLevels j "lvls"))
  | "rec" => pure (.recTm (← parseNat j "tag") (← parseLevels j "lvls"))
  | other => throw s!"unknown DTm tag: {other}"

private partial def parseRawTm (j : Json) : Except String RawTm := do
  let k ← parseStr j "k"
  match k with
  | "self_ind" => pure .selfInd
  | "var" => pure (.var (← parseNat j "i"))
  | "sort" => pure (.sort (← parseLevel (← j.getObjVal? "l")))
  | "pi" =>
    pure (.pi (← parseRawTm (← j.getObjVal? "dom")) (← parseRawTm (← j.getObjVal? "cod")))
  | "app" =>
    pure (.app (← parseRawTm (← j.getObjVal? "fun")) (← parseRawTm (← j.getObjVal? "arg")))
  | other => throw s!"unknown RawTm tag: {other}"

private def parseCtxEntry (j : Json) : Except String DCtxEntry := do
  let k ← parseStr j "k"
  match k with
  | "bind" => pure (.bind (← parseDTm (← j.getObjVal? "ty")))
  | "defn" =>
    pure (.defn (← parseDTm (← j.getObjVal? "ty")) (← parseDTm (← j.getObjVal? "val")))
  | other => throw s!"unknown ctx entry: {other}"

private def parseTelEntry (j : Json) : Except String (DTm × XingLevel) := do
  pure (← parseDTm (← j.getObjVal? "ty"), ← parseLevel (← j.getObjVal? "lvl"))

private def parseDescField (j : Json) : Except String DescField := do
  let k ← parseStr j "k"
  match k with
  | "plain" =>
    pure (.plain (← parseDTm (← j.getObjVal? "ty")) (← parseLevel (← j.getObjVal? "lvl")))
  | "rec" => do
    let bs ← (← parseArr j "binders").toList.mapM parseTelEntry
    let ris ← (← parseArr j "ret_indices").toList.mapM parseDTm
    pure (.recField bs ris)
  | other => throw s!"unknown DescField tag: {other}"

private def parseCtorDesc (j : Json) : Except String CtorDesc := do
  let fs ← (← parseArr j "fields").toList.mapM parseDescField
  let ris ← (← parseArr j "ret_indices").toList.mapM parseDTm
  pure { fields := fs, retIndices := ris }

private def parseIndDesc (j : Json) : Except String (Nat × IndDesc) := do
  let tag ← parseNat j "tag"
  let univParams ← parseNat j "univ_params"
  let params ← (← parseArr j "params").toList.mapM parseTelEntry
  let indices ← (← parseArr j "indices").toList.mapM parseTelEntry
  let resultLvl ← parseLevel (← j.getObjVal? "result_lvl")
  let ctors ← (← parseArr j "ctors").toList.mapM parseCtorDesc
  let largeElim ← parseBool j "large_elim"
  pure (tag, { univParams, params, indices, resultLvl, ctors, largeElim })

private def wallOfBits (bits : Nat) : WallMask :=
  { yan  := (bits &&& 1) != 0
  , yuan := (bits &&& 2) != 0
  , wen  := (bits &&& 4) != 0
  , yun  := (bits &&& 8) != 0 }

private structure ConstRec where
  id : Nat
  arity : Nat
  ty : DTm
  defTm : Option DTm
  isHidden : Bool
  wall : WallMask

private def parseConstRec (j : Json) : Except String ConstRec := do
  let id ← parseNat j "id"
  let arity ← parseNat j "arity"
  let ty ← parseDTm (← j.getObjVal? "ty")
  let defJson ← j.getObjVal? "def"
  let defTm ← if defJson.isNull then pure none else pure (some (← parseDTm defJson))
  let isHidden ← parseBool j "is_hidden"
  let wallBits ← parseNat j "wall"
  pure { id, arity, ty, defTm, isHidden, wall := wallOfBits wallBits }

private def buildEnv (entries : List (Nat × IndDesc)) : DescIndEnv :=
  fun tag =>
    match entries.find? (fun p => p.1 == tag) with
    | some (_, d) => some d
    | none => none

private def buildSig (recs : List ConstRec) : DSig :=
  { arity := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.arity
      | none => 0
  , tyOf := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => some r.ty
      | none => none
  , defOf := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.defTm
      | none => none
  , isHidden := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.isHidden
      | none => false
  , wallOf := fun id =>
      match recs.find? (fun r => r.id == id) with
      | some r => r.wall
      | none => WallMask.li }

-- Computable raw-constructor strict positivity & literal parameter uniformity deciders
-- mirroring `XingDesc.RawStrictlyPositiveAndUniform`.
private def collectRawAppsAux : RawTm → List RawTm → RawTm × List RawTm
  | .app f a, acc => collectRawAppsAux f (a :: acc)
  | t, acc => (t, acc)

private def collectRawApps (t : RawTm) : RawTm × List RawTm :=
  collectRawAppsAux t []

private def checkLiteralParamsBool (numParams depth : Nat) (pArgs : List RawTm) : Bool :=
  natBle numParams depth &&
  natEqBool pArgs.length numParams &&
  (List.range numParams).all fun i =>
    match listGetOpt pArgs i with
    | some (.var k) => natEqBool k (depth - 1 - i)
    | _ => false

private def checkRawFieldOk (numParams : Nat) : Nat → RawTm → Bool
  | depth, t =>
    if !rawMentionsSelf t then
      true
    else
      match t with
      | .pi dom cod => (!rawMentionsSelf dom) && checkRawFieldOk numParams (depth + 1) cod
      | _ =>
        match collectRawApps t with
        | (.selfInd, args) =>
          let pArgs := listTake numParams args
          let iArgs := args.drop numParams
          checkLiteralParamsBool numParams depth pArgs && rawListNoSelf iArgs
        | _ => false

private def checkRawFieldsOk (numParams : Nat) : Nat → RawTm → Bool
  | depth, .pi dom cod =>
    checkRawFieldOk numParams depth dom && checkRawFieldsOk numParams (depth + 1) cod
  | depth, ret =>
    match collectRawApps ret with
    | (.selfInd, args) =>
      let pArgs := listTake numParams args
      let iArgs := args.drop numParams
      checkLiteralParamsBool numParams depth pArgs && rawListNoSelf iArgs
    | _ => false

private def checkRawCtorOk (numParams : Nat) : Nat → Nat → RawTm → Bool
  | 0, depth, body => checkRawFieldsOk numParams depth body
  | rem + 1, depth, .pi dom cod =>
    (!rawMentionsSelf dom) && checkRawCtorOk numParams rem (depth + 1) cod
  | _ + 1, _, _ => false

-- Computable `CtorUnivOk` check using `XingDescCheck.levelEqDec` and `levelLeqDec`.
private def fieldUnivOkBool (resLvl : XingLevel) : DescField → Bool
  | .plain _ lvl => levelLeqDec lvl resLvl
  | .recField binders _ => binders.all (fun bl => levelLeqDec bl.2 resLvl)

private def ctorUnivOkBool (resLvl : XingLevel) (c : CtorDesc) : Bool :=
  levelEqDec resLvl .zero || c.fields.all (fieldUnivOkBool resLvl)

private def levelCanBeZeroBool : XingLevel → Bool
  | .zero => true
  | .param _ => true
  | .succ _ => false
  | .max a b => levelCanBeZeroBool a && levelCanBeZeroBool b
  | .imax a b => levelCanBeZeroBool b || levelCanBeZeroBool a

private def fieldIsPropBool : DescField → Bool
  | .plain _ lvl => levelEqDec lvl .zero
  | .recField _ _ => false

private def largeElimOkBool (d : IndDesc) : Bool :=
  if !d.largeElim then
    true
  else if !levelCanBeZeroBool d.resultLvl then
    true
  else
    match d.ctors with
    | [] => true
    | [c] => c.fields.all fieldIsPropBool
    | _ => false

private def checkIndDescWfBool (tag : Nat) (d : IndDesc) : Bool :=
  telWfBool tag d.univParams 0 d.params &&
  telWfBool tag d.univParams d.params.length d.indices &&
  lvlParamsLt d.univParams d.resultLvl &&
  ctorsDescWfBool tag d.univParams d.params.length d.indices.length d.ctors &&
  d.ctors.all (ctorUnivOkBool d.resultLvl) &&
  largeElimOkBool d

private def evalVector (env : DescIndEnv) (sig : DSig) (fuel : Nat) (vj : Json) :
    Except String Json := do
  let id ← parseStr vj "id"
  let kind ← parseStr vj "kind"
  let wallBits ← parseNat vj "wall"
  let w := wallOfBits wallBits
  let ctx ← (← parseArr vj "ctx").toList.mapM parseCtxEntry
  let payload ← vj.getObjVal? "payload"
  let (accepted, reason) ←
    match kind with
    | "term" => do
      let term ← parseDTm (← payload.getObjVal? "term")
      let expTy ← parseDTm (← payload.getObjVal? "expected_ty")
      match dSortOfFuel env sig w ctx fuel expTy with
      | none => pure (false, "dSortOfFuel_expected_ty_rejected")
      | some _ =>
        if dCheckFuel env sig w ctx fuel term expTy then
          pure (true, "dCheckFuel_accepted")
        else
          pure (false, "dCheckFuel_rejected")
    | "conv" => do
      let lhs ← parseDTm (← payload.getObjVal? "lhs")
      let rhs ← parseDTm (← payload.getObjVal? "rhs")
      let convTy ← parseDTm (← payload.getObjVal? "conv_ty")
      if dConvFuel env sig w ctx fuel lhs rhs convTy then
        pure (true, "dConvFuel_accepted")
      else
        pure (false, "dConvFuel_rejected")
    | "raw_conv" => do
      let lhs ← parseDTm (← payload.getObjVal? "lhs")
      let rhs ← parseDTm (← payload.getObjVal? "rhs")
      let convTy ← parseDTm (← payload.getObjVal? "conv_ty")
      if dConvFuel env sig w ctx fuel lhs rhs convTy then
        pure (true, "dConvFuel_raw_accepted")
      else
        pure (false, "dConvFuel_raw_rejected")
    | "raw_ind_decl" => do
      let numParams ← parseNat payload "num_params"
      let ctors ← (← parseArr payload "ctors").toList.mapM parseRawTm
      if ctors.all (checkRawCtorOk numParams numParams 0) then
        pure (true, "raw_strict_pos_and_uniform_accepted")
      else
        pure (false, "raw_strict_pos_or_param_uniform_rejected")
    | "ind_desc_wf" => do
      let (tag, indDesc) ← parseIndDesc payload
      if checkIndDescWfBool tag indDesc then
        pure (true, "ind_desc_wf_accepted")
      else
        pure (false, "ind_desc_wf_rejected")
    | "hidden_ind_decl" =>
      pure (false, "desc_ind_env_has_no_hidden_ind")
    | other => throw s!"unknown vector kind: {other}"
  pure <| Json.mkObj [
    ("id", Json.str id),
    ("kind", Json.str kind),
    ("accepted", Json.bool accepted),
    ("reason", Json.str reason)
  ]

def main (args : List String) : IO UInt32 := do
  let path ← match args with
    | [p] => pure p
    | _ =>
      IO.eprintln "usage: gen2_runner.lean <vectors.json>"
      return 2
  let raw ← IO.FS.readFile path
  let doc ← match Json.parse raw with
    | .ok j => pure j
    | .error e =>
      IO.eprintln s!"json parse error: {e}"
      return 2
  let result : Except String Json := do
    let fuel ← parseNat doc "fuel"
    let envEntries ← (← parseArr doc "env").toList.mapM parseIndDesc
    let sigRecs ← (← parseArr doc "sig").toList.mapM parseConstRec
    let env := buildEnv envEntries
    let sig := buildSig sigRecs
    let vecs ← parseArr doc "vectors"
    let verdicts ← vecs.toList.mapM (evalVector env sig fuel)
    pure <| Json.mkObj [
      ("schema", Json.str "xing-gen2-lean-verdicts/v1"),
      ("total", Json.num verdicts.length),
      ("verdicts", Json.arr verdicts.toArray)
    ]
  match result with
  | .ok out =>
    IO.println out.pretty
    return 0
  | .error e =>
    IO.eprintln s!"runner error: {e}"
    return 1
"""


def _cargo_env() -> dict[str, str]:
    env = dict(os.environ)
    cargo_bin = str(Path.home() / ".cargo" / "bin")
    path_parts = env.get("PATH", "").split(os.pathsep) if env.get("PATH") else []
    if cargo_bin not in path_parts:
        env["PATH"] = cargo_bin + (os.pathsep + env["PATH"] if env.get("PATH") else "")
    return env


def run_rust_gen2_probe(repo_root: Path = REPO_ROOT) -> tuple[str, dict]:
    cmd = [
        "cargo",
        "run",
        "--quiet",
        "--manifest-path",
        str(repo_root / "wen" / "Cargo.toml"),
        "-p",
        "daoli-wen-referee",
        "--example",
        "xing_gen2_parity_probe",
    ]
    proc = subprocess.run(
        cmd,
        cwd=str(repo_root),
        env=_cargo_env(),
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"xing_gen2_parity_probe failed (rc={proc.returncode}): {proc.stderr.strip()}"
        )
    data = json.loads(proc.stdout)
    if data.get("schema") != VECTORS_SCHEMA:
        raise RuntimeError(f"unexpected vector schema: {data.get('schema')}")
    return proc.stdout, data


def run_lean_gen2_runner(raw_vectors_json: str, repo_root: Path = REPO_ROOT) -> dict:
    formal_dir = repo_root / "formal"
    with tempfile.TemporaryDirectory(prefix="xing_gen2_parity_") as tmpdir:
        tmp = Path(tmpdir)
        vec_path = tmp / "vectors.json"
        runner_path = tmp / "xing_gen2_runner.lean"
        vec_path.write_text(raw_vectors_json, encoding="utf-8")
        runner_path.write_text(_LEAN_GEN2_RUNNER, encoding="utf-8")
        cmd = [
            str(formal_dir / "lakew"),
            "env",
            "lean",
            "--run",
            str(runner_path),
            str(vec_path),
        ]
        proc = subprocess.run(
            cmd,
            cwd=str(formal_dir),
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(
                f"Lean Gen-2 runner failed (rc={proc.returncode}):\n"
                f"stdout={proc.stdout.strip()}\nstderr={proc.stderr.strip()}"
            )
        data = json.loads(proc.stdout)
        if data.get("schema") != LEAN_VERDICTS_SCHEMA:
            raise RuntimeError(f"unexpected Lean verdict schema: {data.get('schema')}")
        return data


def _sanitize_detail(text: str) -> str:
    return text.replace("\r", " ").replace("\n", " ").strip()


def evaluate_parity(raw_vectors_json: str, rust_doc: dict, lean_doc: dict) -> dict:
    rust_vecs = rust_doc.get("vectors") or []
    lean_map = {v["id"]: v for v in (lean_doc.get("verdicts") or [])}
    seen_ids: set[str] = set()

    results: list[dict] = []
    unexpected_mismatches: list[dict] = []
    categories: dict[str, int] = {}
    parity_agree = 0
    documented_divergence = 0
    pure_li_referee_agreed = 0
    non_li_referee_refused = 0
    rejected_in_both = 0

    for rv in rust_vecs:
        vid = str(rv["id"])
        seen_ids.add(vid)
        cat = str(rv["category"])
        kind = str(rv["kind"])
        wall = int(rv["wall"])
        categories[cat] = categories.get(cat, 0) + 1

        lv = lean_map.get(vid)
        if lv is None:
            unexpected_mismatches.append({"id": vid, "error": "missing lean verdict"})
            continue

        lean_ok = bool(lv["accepted"])
        li_ok = bool(rv["rust_wen_li"]["accepted"])
        kv2 = rv["rust_kernel_v2"]
        kv2_checked = bool(kv2.get("checked"))
        kv2_ok = kv2.get("accepted")

        entry: dict[str, object] = {
            "id": vid,
            "category": cat,
            "kind": kind,
            "wall": wall,
            "lean_accepted": lean_ok,
            "lean_reason": _sanitize_detail(str(lv.get("reason", ""))),
            "rust_wen_li_accepted": li_ok,
            "rust_wen_li_detail": _sanitize_detail(str(rv["rust_wen_li"].get("detail", ""))),
            "rust_kernel_v2_checked": kv2_checked,
            "rust_kernel_v2_accepted": kv2_ok,
            "rust_kernel_v2_detail": _sanitize_detail(str(kv2.get("detail", ""))),
        }

        div_spec = DOCUMENTED_DIVERGENCES.get(vid)
        if div_spec is not None:
            exp_l = div_spec["expected_lean"]
            exp_li = div_spec["expected_rust_wen_li"]
            exp_kv2 = div_spec["expected_rust_kernel_v2"]
            if lean_ok == exp_l and li_ok == exp_li and kv2_ok == exp_kv2:
                entry["classification"] = "DOCUMENTED_DIVERGENCE"
                entry["divergence_id"] = div_spec["divergence_id"]
                entry["root_cause"] = div_spec["root_cause"]
                entry["lean_behavior"] = div_spec["lean_behavior"]
                entry["rust_wen_li_behavior"] = div_spec["rust_wen_li_behavior"]
                entry["rust_kernel_v2_behavior"] = div_spec["rust_kernel_v2_behavior"]
                documented_divergence += 1
            else:
                entry["classification"] = "UNEXPECTED_MISMATCH"
                msg = (
                    f"pinned divergence {div_spec['divergence_id']} drifted: "
                    f"expected (lean={exp_l}, li={exp_li}, kv2={exp_kv2}), "
                    f"got (lean={lean_ok}, li={li_ok}, kv2={kv2_ok})"
                )
                entry["mismatch_error"] = msg
                unexpected_mismatches.append({"id": vid, "error": msg})
            results.append(entry)
            continue

        err: str | None = None
        if lean_ok != li_ok:
            err = f"Lean XingDescCheck ({lean_ok}) != Rust daoli-wen-li ({li_ok})"
        elif li_ok:
            if wall == 0:
                if not kv2_checked or kv2_ok is not True:
                    err = f"pure-LI accepted vector failed daoli-kernel-v2 referee: {kv2}"
                else:
                    pure_li_referee_agreed += 1
            else:
                if not kv2_checked or kv2_ok is not False:
                    err = (
                        f"non-LI (wall={wall}) accepted vector not refused by "
                        f"daoli-kernel-v2 referee: {kv2}"
                    )
                else:
                    non_li_referee_refused += 1
        else:
            rejected_in_both += 1

        if err is None:
            entry["classification"] = "PARITY_AGREE"
            parity_agree += 1
        else:
            entry["classification"] = "UNEXPECTED_MISMATCH"
            entry["mismatch_error"] = err
            unexpected_mismatches.append({"id": vid, "error": err})
        results.append(entry)

    for pinned_id in sorted(DOCUMENTED_DIVERGENCES):
        if pinned_id not in seen_ids:
            unexpected_mismatches.append(
                {"id": pinned_id, "error": "pinned documented divergence missing from vector suite"}
            )

    if len(rust_vecs) != len(lean_map):
        unexpected_mismatches.append(
            {
                "id": "<count>",
                "error": f"vector count mismatch: rust={len(rust_vecs)} lean={len(lean_map)}",
            }
        )

    vectors_sha256 = hashlib.sha256(raw_vectors_json.encode("utf-8")).hexdigest()
    return {
        "schema": REPORT_SCHEMA,
        "vectors_schema": VECTORS_SCHEMA,
        "lean_module": "Dao.Core.WenSemantics.XingDescCheck",
        "rust_crates": ["daoli-wen-li", "daoli-kernel-v2", "daoli-wen-referee"],
        "vectors_sha256": vectors_sha256,
        "env_inductives_count": len(rust_doc.get("env") or []),
        "sig_constants_count": len(rust_doc.get("sig") or []),
        "total_vectors": len(rust_vecs),
        "parity_agree": parity_agree,
        "documented_divergences": documented_divergence,
        "unexpected_mismatches": len(unexpected_mismatches),
        "pure_li_referee_agreed": pure_li_referee_agreed,
        "non_li_referee_refused": non_li_referee_refused,
        "rejected_in_both": rejected_in_both,
        "categories": dict(sorted(categories.items())),
        "mismatch_details": unexpected_mismatches,
        "vectors": results,
    }


def format_report_json(report: dict) -> str:
    return json.dumps(report, indent=2, ensure_ascii=False) + "\n"


def run_live_parity(repo_root: Path = REPO_ROOT) -> dict:
    raw_rust, rust_doc = run_rust_gen2_probe(repo_root=repo_root)
    lean_doc = run_lean_gen2_runner(raw_rust, repo_root=repo_root)
    return evaluate_parity(raw_rust, rust_doc, lean_doc)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="Write the deterministic Gen-2 parity report JSON to disk",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify the on-disk report matches live 3-way execution bit-for-bit",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print the full JSON parity report to stdout",
    )
    parser.add_argument(
        "--report",
        type=Path,
        default=REPO_ROOT / DEFAULT_REPORT_REL,
        help="Target path for --write / --check report JSON",
    )
    args = parser.parse_args(argv)

    report = run_live_parity(repo_root=REPO_ROOT)
    rendered = format_report_json(report)

    if args.write:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(rendered, encoding="utf-8")

    check_ok = True
    if args.check:
        if not args.report.is_file():
            sys.stderr.write(f"error: report missing: {args.report}\n")
            check_ok = False
        else:
            existing = args.report.read_text(encoding="utf-8")
            if existing != rendered:
                sys.stderr.write(
                    f"error: report drift detected in {args.report.name}; "
                    f"re-run with --write\n"
                )
                check_ok = False

    if args.json:
        sys.stdout.write(rendered)
    else:
        summary = (
            f"total={report['total_vectors']} "
            f"parity_agree={report['parity_agree']} "
            f"documented_divergences={report['documented_divergences']} "
            f"unexpected_mismatches={report['unexpected_mismatches']} "
            f"pure_li_referee_agreed={report['pure_li_referee_agreed']} "
            f"non_li_referee_refused={report['non_li_referee_refused']} "
            f"rejected_in_both={report['rejected_in_both']}\n"
        )
        sys.stdout.write(summary)

    ok = (
        check_ok
        and report["unexpected_mismatches"] == 0
        and report["total_vectors"] >= MIN_VECTOR_COUNT
    )
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
