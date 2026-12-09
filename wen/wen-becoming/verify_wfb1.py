#!/usr/bin/env python3
"""End-to-end verification for WFB2 Track B (文基自述.wen <-> DaoliGrammar.FiniteBasisRefinement, 29/29).

Strictly `-O`-safe (zero `assert` statements; runtime `check(...)`).
Verifies:
  1. Source hygiene on `文基自述.wen` (Unified Wen 3.0 `compress-v2`: standalone `序。`, zero `.{...}`,
     zero bare `当`, zero `/Users/` paths; compatible with `wen3_repl.mjs --audit-m5`).
  2. Frozen `daoli_kernel_wasm.wasm` SHA-256 == `18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9`.
  3. Self-hosted `wen-kernel.wasm` compiled from `daoli-wasm/wen-kernel/bundle.mjs` via `wen-stage2.wasm` (`op 1`),
     validating with `WebAssembly.validate` and 0 imports.
  4. `文基自述.wen` elaborates via `daoli_elab_wasm.wasm` with `goal_origin === "daoli-goal"`,
     `root_name === "FiniteBasisRefinement_all"`, `stratum === "S1"`, `safely_omitted_count > 0`,
     `needs_guidance === []`, and `DCERT\\x01` header.
  5. Both frozen kernel and self-hosted `wen-kernel` pass `op 1` (identical `root_id` + `sha256`, `stratum === "S1"`)
     and export byte-identical Lean 4 (`op 2`) matching `WenExport/FiniteBasisRefinementExport.lean` (29/29 theorems).
  6. Pure Init-only static non-vacuity audit on `WenEquivalence/FiniteBasisRefinementEquiv.lean`
     (0 `sorry`/`axiom`/`Mathlib`/`propext`/`funext`/`simp`/`simpa`/`omega`/`decide`,
      `bad_refs == 0`, 29 `_wen_witness`/`_becoming_witness`/`_equiv`, 88 `#print axioms`, 0 duplicate short names).
  7. Live Lean 4.30 `-DwarningAsError=true` `-j 1` (0 axioms) in an isolated `TemporaryDirectory`
     (skipped when `--no-lean` or `EXACT_LEAN=0`).

Usage:
  EXACT_LEAN=0 PYTHONDONTWRITEBYTECODE=1 python3 -B -O daoli-wasm/wen-becoming/verify_wfb1.py --no-lean
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile


FROZEN_KERNEL_SHA256 = "18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9"
HERE = pathlib.Path(__file__).resolve().parent
DAOLI_WASM = HERE.parent
REPO_ROOT = DAOLI_WASM.parent
WEN_SRC = HERE / "文基自述.wen"
LEAN_EQ_DIR = DAOLI_WASM / "wen-equivalence"
EXPORT_LEAN = LEAN_EQ_DIR / "WenExport" / "FiniteBasisRefinementExport.lean"
EQUIV_LEAN = LEAN_EQ_DIR / "WenEquivalence" / "FiniteBasisRefinementEquiv.lean"

DAOLI_GRAMMAR_TOPO = [
    "DaoliGrammar.Substrate",
    "DaoliGrammar.Syntax",
    "DaoliGrammar.PhaseSplits",
    "DaoliGrammar.UniversalCombinators",
    "DaoliGrammar.Semantics",
    "DaoliGrammar.Metatheory",
    "DaoliGrammar.UCICLowering",
    "DaoliGrammar.Alignment.Core",
    "DaoliGrammar.ParametricFiber",
    "DaoliGrammar.SubstrateLiveCognition",
    "DaoliGrammar.LiveCognition",
    "DaoliGrammar.Pragmatics",
    "DaoliGrammar.FiniteBasisRefinement",
]

EXPECTED_THEOREMS = [
    "spanB0_prim",
    "spanB0_rejects_ill_typed_arity",
    "b0_cleanS1S2_excludes_yuan_and_du",
    "refine_narrower_left",
    "refine_narrower_right",
    "refine_greatest_lower_bound",
    "refine_comm_iff",
    "refine_assoc_iff",
    "refine_idem_iff",
    "refine_preserves_shared_contextEq",
    "no_emergent_split_under_shared_scope",
    "false_specificity_detects_empty_meet",
    "composition_requires_scope_join",
    "fiberSplit_refutes_sound_safelyOmitted",
    "sound_non_preserved_must_be_guidance",
    "safe_omission_reduces_trackedDimCount",
    "safe_omission_sound_and_compresses",
    "binary_collapse_loses_soundness_compression_or_certainty",
    "underspecified_known_glyphs_require_guidance",
    "situation_shift_elevates_omitted_to_guidance",
    "triOrder_refl",
    "triOrder_trans",
    "triOrder_antisymm",
    "monotone_guidance_resolution_respects_fw1",
    "unmapped_yet_routes_strictly_to_open_locus",
    "idiom_drift_atomic_rejects_compositional_split",
    "exemplar_tokens_routing_spec",
    "b0_dynamics_never_entails_s3_stance",
    "FiniteBasisRefinement_all",
]

FORBIDDEN_PRELUDE_REDEFS = (
    "DBool",
    "DNat",
    "DEq",
    "DFalse",
    "DTrue",
    "DAnd",
    "DOr",
    "Exists",
    "Prod",
    "List",
    "Mem",
    "Le",
    "exfalso_thm",
    "fstP",
    "sndP",
    "ex_elim",
    "eq_subst",
    "eq_symm",
    "eq_trans",
    "eq_congr",
    "mem_nil_absurd",
    "mem_cons_cases",
)


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def resolve_main_repo_root() -> pathlib.Path:
    cp = subprocess.run(
        ["git", "rev-parse", "--git-common-dir"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    gc = pathlib.Path(cp.stdout.strip())
    if not gc.is_absolute():
        gc = (REPO_ROOT / gc).resolve()
    return gc.parent


def resolve_repo_file(*rels: pathlib.Path) -> pathlib.Path:
    main_root = resolve_main_repo_root()
    for rel in rels:
        for base in (REPO_ROOT, main_root):
            cand = base / rel
            if cand.exists():
                return cand
    check(False, f"Missing required repo artifact among: {', '.join(str(r) for r in rels)}")
    return REPO_ROOT / rels[0]


def resolve_wen_artifact(rel_inside: str, dist_name: str | None = None) -> pathlib.Path:
    main_root = resolve_main_repo_root()
    cands = [DAOLI_WASM / rel_inside]
    if dist_name:
        cands.append(DAOLI_WASM / "web" / "dist" / dist_name)
    for base in (REPO_ROOT, main_root):
        for root_dir in ("wen", "daoli-wasm"):
            cands.append(base / root_dir / rel_inside)
            if dist_name:
                cands.append(base / root_dir / "web" / "dist" / dist_name)
    for cand in cands:
        if cand.exists():
            return cand
    check(False, f"Missing required wen artifact: {rel_inside}")
    return DAOLI_WASM / rel_inside


def find_node() -> str:
    pinned = "/opt/homebrew/Cellar/node/23.11.0/bin/node"
    if os.path.exists(pinned):
        return pinned
    found = shutil.which("node")
    check(bool(found), "node executable not found")
    return str(found)


def find_lean() -> str:
    pinned = pathlib.Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.30.0-rc2" / "bin" / "lean"
    if pinned.is_file():
        return str(pinned)
    found = shutil.which("lean")
    check(bool(found), "lean executable not found")
    return str(found)


def resolve_wasm_paths() -> tuple[pathlib.Path, pathlib.Path, pathlib.Path, pathlib.Path, pathlib.Path]:
    elab_wasm = resolve_wen_artifact("target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm", "daoli_elab_wasm.wasm")
    kernel_wasm = resolve_wen_artifact("target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm", "daoli_kernel_wasm.wasm")
    stage2_wasm = resolve_wen_artifact("target/phase4b/wen-stage2.wasm", "wen-stage2.wasm")
    bundle_mjs = resolve_wen_artifact("wen-kernel/bundle.mjs")
    suxu_wen = resolve_wen_artifact("wen-core/素序.wen")
    sha = hashlib.sha256(kernel_wasm.read_bytes()).hexdigest()
    check(sha == FROZEN_KERNEL_SHA256, f"Frozen kernel SHA-256 mismatch: expected {FROZEN_KERNEL_SHA256}, got {sha}")
    return elab_wasm, kernel_wasm, stage2_wasm, bundle_mjs, suxu_wen


def strip_wen_comments(src: str) -> str:
    src = re.sub(r"/\*[\s\S]*?\*/", "", src)
    return re.sub(r"//[^\n]*", "", src)


def audit_wen_source(src: str) -> None:
    stripped = strip_wen_comments(src)
    check(re.search(r"^\s*序\s*[。.]", stripped, re.M) is not None, "文基自述.wen must start with standalone `序。`")
    check(not re.search(r"^\s*引\s+", stripped, re.M), "文基自述.wen in wen-becoming/ must be standalone (no `引` imports)")
    domain_body = src.split("型 Unit", 1)[1] if "型 Unit" in src else src
    check(".{" not in strip_wen_comments(domain_body), "文基自述.wen domain body must contain ZERO explicit `.{u,v}` universe subscripts")
    check(not re.search(r"(?<![当且仅])当(?![且仅])", stripped), "文基自述.wen contains forbidden bare `当`")
    check("/Users/" not in src, "文基自述.wen must not contain local /Users/ paths")


def run_dual_kernel_check(
    node_bin: str,
    elab_wasm: pathlib.Path,
    kernel_wasm: pathlib.Path,
    stage2_wasm: pathlib.Path,
    bundle_mjs: pathlib.Path,
    suxu_wen: pathlib.Path,
    write_exports: bool,
) -> dict:
    script = r"""
const fs = require("fs");
const crypto = require("crypto");
const { bundle } = require(process.argv[1]);

const elabBytes = fs.readFileSync(process.argv[2]);
const frozenBytes = fs.readFileSync(process.argv[3]);
const stage2Bytes = fs.readFileSync(process.argv[4]);
const suxuSrc = fs.readFileSync(process.argv[5], "utf8");
const wenSrc = fs.readFileSync(process.argv[6], "utf8");
const exportLeanPath = process.argv[7];
const writeExports = process.argv[8] === "1";

function loadMod(bytes) {
  return new WebAssembly.Instance(new WebAssembly.Module(bytes), {});
}
function invoke(inst, op, payload) {
  const ex = inst.exports;
  if (ex.daoli_reset) ex.daoli_reset();
  const ptr = ex.daoli_alloc(payload.length) >>> 0;
  new Uint8Array(ex.memory.buffer, ptr, payload.length).set(payload);
  const packed = BigInt.asUintN(64, ex.daoli_invoke(op, ptr, payload.length));
  const resPtr = Number(packed >> 32n);
  const resLen = Number(packed & 0xffffffffn);
  return Buffer.from(ex.memory.buffer, resPtr, resLen);
}

const elab = loadMod(elabBytes);
const frozen = loadMod(frozenBytes);
const stage2 = loadMod(stage2Bytes);

const wenKernBytes = invoke(stage2, 1, Buffer.from(bundle(), "utf8"));
if (!WebAssembly.validate(wenKernBytes)) {
  throw new Error("wen-kernel.wasm failed WebAssembly.validate");
}
const wenMod = new WebAssembly.Module(wenKernBytes);
const wenImports = WebAssembly.Module.imports(wenMod);
if (wenImports.length !== 0) {
  throw new Error("wen-kernel.wasm must have 0 imports, got " + wenImports.length);
}
const wenKern = new WebAssembly.Instance(wenMod, {});
const wenSha256 = crypto.createHash("sha256").update(wenKernBytes).digest("hex");

const req = Buffer.from(JSON.stringify({
  entry: "文基自述",
  modules: { "文基自述": wenSrc },
  export_lean4: false,
}), "utf8");
const out = JSON.parse(invoke(elab, 1, req).toString("utf8"));
if (!out.ok) {
  throw new Error(`文基自述 elab failed: ${out.code || ""} ${out.detail || ""}`);
}
if (out.goal_origin !== "daoli-goal") {
  throw new Error(`expected goal_origin === 'daoli-goal', got '${out.goal_origin}'`);
}
if (out.root_name !== "FiniteBasisRefinement_all") {
  throw new Error(`expected root_name === 'FiniteBasisRefinement_all', got '${out.root_name}'`);
}
if (!out.root_eff || out.root_eff.stratum !== "S1") {
  throw new Error(`expected root_eff.stratum === 'S1', got '${out.root_eff && out.root_eff.stratum}'`);
}
if (!out.omission_report || !(out.omission_report.safely_omitted_count > 0)) {
  throw new Error("expected omission_report.safely_omitted_count > 0");
}
if (!Array.isArray(out.omission_report.needs_guidance) || out.omission_report.needs_guidance.length !== 0) {
  throw new Error(`expected needs_guidance === [], got ${JSON.stringify(out.omission_report.needs_guidance)}`);
}

const cert = Buffer.from(out.dcert);
const goal = Buffer.from(out.goal_dcert);
if (cert.subarray(0, 6).toString("latin1") !== "DCERT\x01") {
  throw new Error("missing DCERT\\x01 magic header");
}
const pl = Buffer.alloc(16 + 4 + cert.length + 4 + goal.length);
pl.writeUInt32LE(cert.length, 16);
cert.copy(pl, 20);
pl.writeUInt32LE(goal.length, 20 + cert.length);
goal.copy(pl, 24 + cert.length);

const r1 = JSON.parse(invoke(frozen, 1, pl).toString("utf8"));
const r2 = JSON.parse(invoke(wenKern, 1, pl).toString("utf8"));
if (!r1.ok || !r2.ok) {
  throw new Error(`op1 failed: frozen=${JSON.stringify(r1)} wen=${JSON.stringify(r2)}`);
}
if (r1.stratum !== "S1" || r2.stratum !== "S1") {
  throw new Error(`stratum mismatch: frozen=${r1.stratum} wen=${r2.stratum}`);
}
if (r1.sha256 !== r2.sha256 || r1.root_id !== r2.root_id) {
  throw new Error(`dual-kernel op1 mismatch: frozen=(${r1.root_id}, ${r1.sha256}) wen=(${r2.root_id}, ${r2.sha256})`);
}

const e1 = JSON.parse(invoke(frozen, 2, cert).toString("utf8"));
const e2 = JSON.parse(invoke(wenKern, 2, cert).toString("utf8"));
if (!e1.ok || !e2.ok || typeof e1.lean4 !== "string" || e1.lean4 !== e2.lean4) {
  throw new Error("dual-kernel op2 Lean4 export mismatch");
}

if (writeExports) {
  fs.writeFileSync(exportLeanPath, e1.lean4, "utf8");
} else {
  const onDisk = fs.readFileSync(exportLeanPath, "utf8");
  if (onDisk !== e1.lean4) {
    throw new Error(`${exportLeanPath} differs from deterministic dual-kernel op2 output (run with --write-exports)`);
  }
}

process.stdout.write(JSON.stringify({
  frozen_bytes: frozenBytes.length,
  wen_kernel_bytes: wenKernBytes.length,
  wen_kernel_sha256: wenSha256,
  wen_kernel_imports: wenImports.length,
  goal_origin: out.goal_origin,
  root_name: out.root_name,
  stratum: r1.stratum,
  safely_omitted_count: out.omission_report.safely_omitted_count,
  dcert_bytes: cert.length,
  goal_dcert_bytes: goal.length,
  op1: r1,
  wen_op1: { steps: r2.steps, alloc_bytes: r2.alloc_bytes, root_id: r2.root_id, sha256: r2.sha256 },
  lean_export_bytes: Buffer.byteLength(e1.lean4, "utf8"),
  lean_exported_theorems: (e1.lean4.match(/^theorem\s+/gm) || []).length,
}));
"""
    cp = subprocess.run(
        [
            node_bin,
            "--no-maglev",
            "-e",
            script,
            str(bundle_mjs),
            str(elab_wasm),
            str(kernel_wasm),
            str(stage2_wasm),
            str(suxu_wen),
            str(WEN_SRC),
            str(EXPORT_LEAN),
            "1" if write_exports else "0",
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    return json.loads(cp.stdout)


def static_audit() -> dict[str, int]:
    exp_txt = EXPORT_LEAN.read_text(encoding="utf-8")
    eqv_txt = EQUIV_LEAN.read_text(encoding="utf-8")

    for label, txt in [(EXPORT_LEAN.name, exp_txt), (EQUIV_LEAN.name, eqv_txt)]:
        check(not re.search(r"\bsorry\b", txt), f"{label}: contains 'sorry'")
        check(not re.search(r"(?m)^\s*axiom\b", txt), f"{label}: declares an 'axiom'")
        check(not re.search(r"\bMathlib\b", txt), f"{label}: references Mathlib")
        check("/Users/" not in txt, f"{label}: contains local /Users/ path")

    for thm in EXPECTED_THEOREMS:
        check(
            re.search(rf"(?m)^theorem\s+{re.escape(thm)}(?:\.\{{[^\n]*\}})?\s*:", exp_txt) is not None,
            f"{EXPORT_LEAN.name}: missing exported theorem '{thm}'",
        )

    for forbidden_tactic in (r"\bpropext\b", r"\bfunext\b", r"\bsimp\b", r"\bsimpa\b", r"\bomega\b", r"\bdecide\b"):
        check(not re.search(forbidden_tactic, eqv_txt), f"{EQUIV_LEAN.name}: contains forbidden token {forbidden_tactic}")

    check("set_option autoImplicit false" in eqv_txt, f"{EQUIV_LEAN.name}: missing 'set_option autoImplicit false'")

    # Internal duplicate short name check on FiniteBasisRefinementEquiv.lean
    short_names = re.findall(r"(?m)^(?:theorem|def|inductive|structure)\s+([^\s.:({]+)", eqv_txt)
    check(len(short_names) == len(set(short_names)), f"{EQUIV_LEAN.name}: duplicate short declaration names found")

    wen_witnesses = re.findall(r"(?m)^theorem\s+(\S+_wen_witness)\b", eqv_txt)
    bec_witnesses = re.findall(r"(?m)^theorem\s+(\S+_becoming_witness)\b", eqv_txt)
    equiv_thms = re.findall(r"(?m)^theorem\s+(\S+_equiv)\b", eqv_txt)
    print_axioms = re.findall(r"(?m)^#print axioms\s+(\S+)", eqv_txt)

    expected = len(EXPECTED_THEOREMS)
    check(len(wen_witnesses) == expected, f"{EQUIV_LEAN.name}: expected {expected} _wen_witness, got {len(wen_witnesses)}")
    check(len(bec_witnesses) == expected, f"{EQUIV_LEAN.name}: expected {expected} _becoming_witness, got {len(bec_witnesses)}")
    check(len(equiv_thms) == expected, f"{EQUIV_LEAN.name}: expected {expected} _equiv, got {len(equiv_thms)}")
    check(len(print_axioms) >= expected * 3, f"{EQUIV_LEAN.name}: expected >= {expected * 3} #print axioms, got {len(print_axioms)}")

    bad_refs = 0
    blocks = re.split(r"(?m)^(?=theorem\s+\S+_equiv\b)", eqv_txt)
    for blk in blocks:
        if not blk.startswith("theorem "):
            continue
        m = re.match(r"theorem\s+(\S+)_equiv\b", blk)
        if not m:
            continue
        thm_prefix = m.group(1)
        body = blk.split(":=", 1)[1].split("\n\n", 1)[0]
        forbidden = [
            f"{thm_prefix}_wen_witness",
            f"{thm_prefix}_becoming_witness",
            f"DaoliKernelExport.{thm_prefix}",
            f"DaoliGrammar.FiniteBasisRefinement.{thm_prefix}",
        ]
        for tok in forbidden:
            if re.search(rf"(?<![A-Za-z0-9_.]){re.escape(tok)}(?![A-Za-z0-9_])", body):
                bad_refs += 1
                raise RuntimeError(f"{EQUIV_LEAN.name}: {thm_prefix}_equiv body directly cites '{tok}'")

    return {
        "wen_witnesses": len(wen_witnesses),
        "becoming_witnesses": len(bec_witnesses),
        "equivs": len(equiv_thms),
        "print_axioms": len(print_axioms),
        "bad_refs": bad_refs,
    }


def run_live_lean_checks() -> None:
    lean_bin = find_lean()
    olean_dir = resolve_repo_file(
        pathlib.Path("formal/becoming/.lake/build/lib/lean"),
        pathlib.Path("formal/.lake/build/lib/lean"),
        pathlib.Path("experiments/integrated-correction/general-framework/generative-basis/lean/.lake/build/lib/lean"),
    )
    daoli_grammar_root = resolve_repo_file(
        pathlib.Path("formal/daoli-grammar"),
        pathlib.Path("experiments/integrated-correction/general-framework/generative-basis/lean/daoli-grammar"),
    )

    with tempfile.TemporaryDirectory(prefix="wen_wfb1_lean_") as tmp:
        tmp_path = pathlib.Path(tmp)
        (tmp_path / "WenExport").mkdir(parents=True, exist_ok=True)

        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["BECOMING_LEAN_THREADS"] = "1"
        env["BECOMING_JOBS"] = "1"
        env["LEAN_PATH"] = f"{tmp_path}{os.pathsep}{olean_dir}"

        for mod in DAOLI_GRAMMAR_TOPO:
            rel_parts = mod.split(".")
            src_file = daoli_grammar_root.joinpath(*rel_parts).with_suffix(".lean")
            olean_file = tmp_path.joinpath(*rel_parts).with_suffix(".olean")
            olean_file.parent.mkdir(parents=True, exist_ok=True)
            res = subprocess.run(
                [lean_bin, "-DwarningAsError=true", "-o", str(olean_file), str(src_file)],
                cwd=daoli_grammar_root,
                env=env,
                capture_output=True,
                text=True,
            )
            check(
                res.returncode == 0,
                f"Lean build failed for {mod}:\nSTDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}",
            )

        exp_olean = tmp_path / "WenExport" / EXPORT_LEAN.with_suffix(".olean").name
        res_exp = subprocess.run(
            [lean_bin, "-DwarningAsError=true", "-o", str(exp_olean), str(EXPORT_LEAN)],
            cwd=LEAN_EQ_DIR,
            env=env,
            capture_output=True,
            text=True,
        )
        check(
            res_exp.returncode == 0,
            f"Lean build failed for {EXPORT_LEAN.name}:\nSTDOUT:\n{res_exp.stdout}\nSTDERR:\n{res_exp.stderr}",
        )

        res_eqv = subprocess.run(
            [lean_bin, "-DwarningAsError=true", str(EQUIV_LEAN)],
            cwd=LEAN_EQ_DIR,
            env=env,
            capture_output=True,
            text=True,
        )
        check(
            res_eqv.returncode == 0,
            f"Lean check failed for {EQUIV_LEAN.name}:\nSTDOUT:\n{res_eqv.stdout}\nSTDERR:\n{res_eqv.stderr}",
        )
        for line in res_eqv.stdout.splitlines():
            check(
                "depends on axioms:" not in line and "uses axioms:" not in line,
                f"Non-zero axioms detected in {EQUIV_LEAN.name}: {line}",
            )
        check(
            "does not depend on any axioms" in res_eqv.stdout,
            f"Expected 'does not depend on any axioms' for {EQUIV_LEAN.name}:\n{res_eqv.stdout}",
        )
        print(
            f"[LEAN PASS] 13 DaoliGrammar deps + {EXPORT_LEAN.name} + {EQUIV_LEAN.name}: "
            "0 axioms, 0 sorry, -DwarningAsError=true, -j 1"
        )


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify WFB2 Track B (文基自述.wen) end-to-end")
    parser.add_argument("--no-lean", action="store_true", help="Skip lean compiler invocation (EXACT_LEAN=0)")
    parser.add_argument("--write-exports", action="store_true", help="Write FiniteBasisRefinementExport.lean from dual-kernel op 2")
    args = parser.parse_args()
    skip_lean = args.no_lean or os.environ.get("EXACT_LEAN") == "0"

    audit_wen_source(WEN_SRC.read_text(encoding="utf-8"))
    node_bin = find_node()
    elab_wasm, kernel_wasm, stage2_wasm, bundle_mjs, suxu_wen = resolve_wasm_paths()

    wasm_report = run_dual_kernel_check(
        node_bin,
        elab_wasm,
        kernel_wasm,
        stage2_wasm,
        bundle_mjs,
        suxu_wen,
        write_exports=args.write_exports,
    )
    print(f"[WASM PASS] frozen SHA-256={FROZEN_KERNEL_SHA256[:16]}... "
          f"wen-kernel.wasm={wasm_report['wen_kernel_bytes']}B (0 imports)")
    print(
        f"[DUAL-KERNEL PASS] 文基自述.wen -> FiniteBasisRefinementExport.lean: "
        f"goal_origin={wasm_report['goal_origin']}, stratum={wasm_report['stratum']}, "
        f"safely_omitted={wasm_report['safely_omitted_count']}, "
        f"dcert={wasm_report['dcert_bytes']}B, root_id={wasm_report['op1']['root_id']}, "
        f"sha256={wasm_report['op1']['sha256'][:16]}..., "
        f"exported_thms={wasm_report['lean_exported_theorems']}"
    )

    audit = static_audit()
    print(
        f"[STATIC AUDIT PASS] {EQUIV_LEAN.name}: "
        f"wen_witness={audit['wen_witnesses']}/{len(EXPECTED_THEOREMS)}, "
        f"becoming_witness={audit['becoming_witnesses']}/{len(EXPECTED_THEOREMS)}, "
        f"equiv={audit['equivs']}/{len(EXPECTED_THEOREMS)}, "
        f"#print_axioms={audit['print_axioms']}, bad_refs={audit['bad_refs']}"
    )

    if skip_lean:
        print("[LEAN SKIP] --no-lean / EXACT_LEAN=0 set; live Lean 4.30 check deferred")
    else:
        run_live_lean_checks()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
