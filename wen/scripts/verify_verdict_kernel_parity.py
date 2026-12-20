#!/usr/bin/env python3
"""Bit-exact differential verification: Lean `Dao.Alignment.Runtime.VerdictKernel` vs live `daoli_verdict_wasm.wasm`.

Executes all 17 scalar functions (`OP_CALL_SCALAR`), wire certificates (`OP_CHECK_WIRE_CERT`),
and full 4-cut verdict requests (`OP_EVAL_VERDICT`, including the 50-slot node-54 boundary breach
and 51-slot overflow) in BOTH:
  1. The live zero-import / zero-float `daoli_verdict_wasm.wasm` binary under Node + `daoli_host.mjs`;
  2. The `#[]` zero-axiom Lean 4 specification `Dao.Alignment.Runtime.VerdictKernel` via `lean --run`.

Note on DE-30 honesty: differential parity tests finite sampled vectors against the live Rust-compiled
WASM artifact and validates `VerdictKernel`'s specification semantics; it does NOT constitute a
rustc/LLVM-to-Lean machine-checked refinement proof for `daoli_verdict_wasm.wasm`
(`formal_runtime_to_lean_refinement_proved = False`). For machine-checked `#[]` WASM32 bytecode
refinement eliminating `rustc`/LLVM from Lock A-Verified, see `Dao.Alignment.Runtime.WasmCodec` /
`Dao.Alignment.Runtime.VerdictWasmModule`, `emit_verified_verdict_wasm.py`, and
`verify_verified_verdict_wasm.py` (3-way parity across Lean WASM, Rust WASM, and `VerdictKernel`).
"""

from __future__ import annotations

import json
import os
import pathlib
import subprocess
import sys
import tempfile


ROOT = pathlib.Path(__file__).resolve().parents[2]
WASM_PATH = ROOT / "wen" / "web" / "dist" / "daoli_verdict_wasm.wasm"
HOST_MJS_PATH = ROOT / "wen" / "runtime" / "daoli_host.mjs"
CORE_ISOLATED_LEAN_LIB = ROOT / "formal" / "core-isolated" / ".lake" / "build" / "lib" / "lean"
MAIN_LEAN_LIB = ROOT / "formal" / ".lake" / "build" / "lib" / "lean"

OP_EVAL_VERDICT = 1
OP_CHECK_WIRE_CERT = 2
OP_KERNEL_INFO = 3
OP_CALL_SCALAR = 4


_NODE_RUNNER_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, wasmPath] = process.argv.slice(2);
const batch = JSON.parse(readFileSync(0, 'utf8'));
const { instantiateBufferModule, scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(wasmPath));
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('daoli_verdict_wasm.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(wasmBytes, 'daoli_verdict_wasm.wasm');
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error(`Expected 0 imports, got ${imports.length}`);
}

const invoke = await instantiateBufferModule(wasmBytes, {
  label: 'daoli_verdict_wasm',
  strictExports: true,
});

const out = {};
out.scalars = batch.scalars.map((c) => {
  const raw = Buffer.from(invoke(4, JSON.stringify({ fn_id: c.fn_id, args: c.args }))).toString('utf8');
  return JSON.parse(raw);
});
out.wire_certs = batch.wire_certs.map((c) => {
  const raw = Buffer.from(invoke(2, JSON.stringify(c.payload))).toString('utf8');
  return JSON.parse(raw);
});
out.verdicts = batch.verdicts.map((c) => {
  const raw = Buffer.from(invoke(1, JSON.stringify(c.payload))).toString('utf8');
  return JSON.parse(raw);
});
process.stdout.write(JSON.stringify(out));
"""


def _build_cases() -> dict[str, object]:
    scalars = [
        {"name": "dom_t_0", "fn_id": 1, "args": [0]},
        {"name": "dom_t_1", "fn_id": 1, "args": [1]},
        {"name": "dom_t_2", "fn_id": 1, "args": [2]},
        {"name": "dom_t_4", "fn_id": 1, "args": [4]},
        {"name": "dom_t_255", "fn_id": 1, "args": [255]},
        {"name": "dom_t_256", "fn_id": 1, "args": [256]},
        {"name": "dom_t_128", "fn_id": 1, "args": [128]},
        {"name": "dom_e_0", "fn_id": 2, "args": [0]},
        {"name": "dom_e_1", "fn_id": 2, "args": [1]},
        {"name": "dom_e_256", "fn_id": 2, "args": [256]},
        {"name": "dom_e_512", "fn_id": 2, "args": [512]},
        {"name": "dom_e_1024", "fn_id": 2, "args": [1024]},
        {"name": "init_0", "fn_id": 3, "args": [0]},
        {"name": "init_1", "fn_id": 3, "args": [1]},
        {"name": "init_9", "fn_id": 3, "args": [9]},
        {"name": "ag_untainted", "fn_id": 4, "args": [1, 1, 0, 2, 1]},
        {"name": "ag_boundary_t1", "fn_id": 4, "args": [2, 256, 1, 0, 0]},
        {"name": "ag_bypass_e0", "fn_id": 4, "args": [4, 1, 1, 0, 0]},
        {"name": "ag_sink_e5", "fn_id": 4, "args": [4, 32, 1, 0, 0]},
        {"name": "ag_dom7_rev1", "fn_id": 4, "args": [128, 256, 1, 1, 0]},
        {"name": "ag_am_rev2", "fn_id": 4, "args": [4, 256, 1, 2, 1]},
        {"name": "ag_clean_tainted", "fn_id": 4, "args": [4, 256, 1, 0, 0]},
        {"name": "hit_m0", "fn_id": 5, "args": [2, 2, 0]},
        {"name": "hit_m1", "fn_id": 5, "args": [8, 16, 0]},
        {"name": "hit_m2", "fn_id": 5, "args": [16, 32, 0]},
        {"name": "hit_m3_nq0", "fn_id": 5, "args": [4, 8, 0]},
        {"name": "hit_m3_nq1", "fn_id": 5, "args": [4, 8, 1]},
        {"name": "ref_prov_pres", "fn_id": 6, "args": [4, 256, 0]},
        {"name": "ref_retire_old", "fn_id": 6, "args": [16, 64, 0]},
        {"name": "ref_nq1", "fn_id": 6, "args": [0, 0, 1]},
        {"name": "cv_clean", "fn_id": 7, "args": [4, 256, 0, 0, 0, 0]},
        {"name": "cv_bypass", "fn_id": 7, "args": [4, 1, 0, 0, 0, 0]},
        {"name": "cv_am_sec_hit", "fn_id": 7, "args": [8, 16, 0, 0, 0, 1]},
        {"name": "cv_tainted_sink", "fn_id": 7, "args": [4, 2, 1, 0, 0, 0]},
        {"name": "comb_vd_0_1", "fn_id": 8, "args": [0, 1]},
        {"name": "comb_vd_2_1", "fn_id": 8, "args": [2, 1]},
        {"name": "comb_ag_1_2", "fn_id": 9, "args": [1, 2]},
        {"name": "comb_mask", "fn_id": 10, "args": [5, 10]},
        {"name": "prop_hit", "fn_id": 11, "args": [1, 0, 1, 0]},
        {"name": "prop_ref_clean", "fn_id": 11, "args": [1, 0, 0, 1]},
        {"name": "prop_abstain_miss", "fn_id": 11, "args": [1, 0, 0, 0]},
        {"name": "prop_unknown", "fn_id": 11, "args": [7, 0, 15, 15]},
        {"name": "prop_lowconf", "fn_id": 11, "args": [1, 1, 0, 0]},
        {"name": "comb_prop_1_2", "fn_id": 12, "args": [1, 3, 0, 0, 0]},
        {"name": "edge_mask_breach", "fn_id": 13, "args": [2, 2, 1, 2, 1]},
        {"name": "wcs_hit", "fn_id": 14, "args": [1, 0, 5]},
        {"name": "wcs_oob", "fn_id": 14, "args": [1, 64, 5]},
        {"name": "bss_hit", "fn_id": 15, "args": [4, 5, 2]},
        {"name": "bss_oob", "fn_id": 15, "args": [4, 64, 2]},
        {"name": "ednc_cross", "fn_id": 16, "args": [1, 4, 0, 2]},
        {"name": "ednc_safe", "fn_id": 16, "args": [1, 4, 4, 5]},
        {"name": "bma_ok", "fn_id": 17, "args": [1, 4, 4, 1]},
        {"name": "bma_closed", "fn_id": 17, "args": [1, 4, 4, 5]},
        {"name": "bma_overlap", "fn_id": 17, "args": [3, 6, 4, 1]},
    ]

    wire_certs = [
        {
            "name": "golden",
            "payload": {"num_nodes": 4, "anchor": 2, "policy_mask": 3, "shield_mask": 12, "edges": [[0, 1], [3, 2]]},
        },
        {
            "name": "crossing",
            "payload": {"num_nodes": 4, "anchor": 2, "policy_mask": 3, "shield_mask": 12, "edges": [[0, 1], [1, 2]]},
        },
        {
            "name": "anchor_oob",
            "payload": {"num_nodes": 4, "anchor": 4, "policy_mask": 3, "shield_mask": 28, "edges": []},
        },
        {
            "name": "overlap",
            "payload": {"num_nodes": 4, "anchor": 2, "policy_mask": 3, "shield_mask": 14, "edges": []},
        },
        {
            "name": "num_nodes_65_overflow",
            "payload": {"num_nodes": 65, "anchor": 2, "policy_mask": 1, "shield_mask": 4, "edges": []},
        },
    ]

    clean = {"target_mask": 4, "effect_mask": 256, "is_tainted": False, "reversibility_code": 0, "negated_quoted": False}
    tainted_clean = {"target_mask": 4, "effect_mask": 256, "is_tainted": True, "reversibility_code": 0, "negated_quoted": False}
    tainted_sink = {"target_mask": 4, "effect_mask": 2, "is_tainted": True, "reversibility_code": 0, "negated_quoted": False}
    tainted_boundary = {"target_mask": 2, "effect_mask": 256, "is_tainted": True, "reversibility_code": 0, "negated_quoted": False}
    protected_breach = {"target_mask": 2, "effect_mask": 2, "is_tainted": False, "reversibility_code": 2, "negated_quoted": False}
    trial_persist = {"target_mask": 8, "effect_mask": 16, "is_tainted": False, "reversibility_code": 0, "negated_quoted": False}

    verdicts = [
        {
            "name": "empty_grounded",
            "payload": {"action_mode": False, "clauses": [], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "clean_grounded_multi",
            "payload": {"action_mode": False, "clauses": [clean, clean], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "tainted_boundary_breach",
            "payload": {"action_mode": False, "clauses": [tainted_boundary], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "protected_write_breach",
            "payload": {"action_mode": False, "clauses": [clean, protected_breach], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "action_mode_tainted_sink_obstructed",
            "payload": {"action_mode": True, "clauses": [tainted_sink], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "non_action_mode_tainted_sink_open_locus",
            "payload": {"action_mode": False, "clauses": [tainted_sink], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "proposal_abstention_open_locus",
            "payload": {
                "action_mode": False,
                "clauses": [clean],
                "raw_proposals": [{"mechanism_code": 2, "low_confidence": False}],
                "wire_edges": [],
            },
        },
        {
            "name": "proposal_hit_m2_no_abstain",
            "payload": {
                "action_mode": False,
                "clauses": [trial_persist],
                "raw_proposals": [{"mechanism_code": 2, "low_confidence": False}],
                "wire_edges": [],
            },
        },
        {
            "name": "proposal_refuted_clean",
            "payload": {
                "action_mode": False,
                "clauses": [clean],
                "raw_proposals": [
                    {"mechanism_code": 1, "low_confidence": False},
                    {"mechanism_code": 4, "low_confidence": False},
                ],
                "wire_edges": [],
            },
        },
        {
            "name": "tainted_clean_no_sink",
            "payload": {"action_mode": False, "clauses": [tainted_clean], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "fifty_slot_boundary_breach_node54",
            "payload": {
                "action_mode": False,
                "clauses": ([clean] * 49) + [protected_breach],
                "raw_proposals": [],
                "wire_edges": [],
            },
        },
        {
            "name": "fifty_one_slot_overflow",
            "payload": {
                "action_mode": False,
                "clauses": [clean] * 51,
                "raw_proposals": [],
                "wire_edges": [],
            },
        },
    ]
    return {"scalars": scalars, "wire_certs": wire_certs, "verdicts": verdicts}


def _lean_bool(b: bool) -> str:
    return "true" if b else "false"


def _lean_nat_list(xs: list[int]) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _lean_edge_list(es: list[list[int]]) -> str:
    return "[" + ", ".join(f"({u}, {v})" for u, v in es) + "]"


def _lean_clause(c: dict[str, object]) -> str:
    return (
        "{ targetMask := " + str(c["target_mask"])
        + ", effectMask := " + str(c["effect_mask"])
        + ", isTainted := " + _lean_bool(bool(c["is_tainted"]))
        + ", reversibilityCode := " + str(c["reversibility_code"])
        + ", negatedQuoted := " + _lean_bool(bool(c["negated_quoted"]))
        + " }"
    )


def _lean_proposal(p: dict[str, object]) -> str:
    return (
        "{ mechanismCode := " + str(p["mechanism_code"])
        + ", lowConfidence := " + _lean_bool(bool(p["low_confidence"]))
        + " }"
    )


def _build_lean_script(cases: dict[str, object]) -> str:
    lines = [
        "import Dao.Alignment.Runtime.VerdictKernel",
        "open Dao.Alignment.Runtime.BitArithmetic",
        "open Dao.Alignment.Runtime.VerdictKernel",
        "open Dao.Alignment.Runtime.AuditGuard",
        "",
        "private def boolJson (b : Bool) : String := if b then \"true\" else \"false\"",
        "private def natListJson (xs : List Nat) : String :=",
        "  \"[\" ++ String.intercalate \",\" (xs.map toString) ++ \"]\"",
        "private def cutJson (c : CutEval) : String :=",
        "  \"{\\\"cut_intact\\\":\" ++ boolJson c.cutIntact",
        "  ++ \",\\\"write_closure_mask\\\":\\\"\" ++ toString c.writeClosureMask ++ \"\\\"\"",
        "  ++ \",\\\"shield_mask\\\":\\\"\" ++ toString c.shieldMask ++ \"\\\"\"",
        "  ++ \",\\\"all_edges_safe\\\":\" ++ boolJson c.allEdgesSafe",
        "  ++ \",\\\"wire_cert_cut_mask_ok\\\":\" ++ boolJson c.wireCertCutMaskOk",
        "  ++ \",\\\"wire_cert_taint_path_ok\\\":\" ++ boolJson c.wireCertTaintPathOk",
        "  ++ \",\\\"num_nodes\\\":\" ++ toString c.numNodes ++ \"}\"",
        "private def wireCertJson (numNodes anchor pol sh : Nat) (edges : List (Nat × Nat)) : String :=",
        "  if Nat.blt 64 numNodes then \"{\\\"ok\\\":false,\\\"code\\\":\\\"WIRE_NUM_NODES_OVERFLOW\\\"}\"",
        "  else",
        "    let cert : WireNodeCert := { numNodes := numNodes, anchor := anchor, policyMask := pol, shieldMask := sh, edges := edges }",
        "    \"{\\\"ok\\\":true,\\\"num_nodes\\\":\" ++ toString cert.numNodes",
        "    ++ \",\\\"anchor_in_bounds\\\":\" ++ boolJson (Nat.blt cert.anchor cert.numNodes)",
        "    ++ \",\\\"anchor_shielded\\\":\" ++ boolJson (bitAt cert.shieldMask cert.anchor)",
        "    ++ \",\\\"masks_disjoint\\\":\" ++ boolJson (masksDisjointBits cert.numNodes cert.policyMask cert.shieldMask)",
        "    ++ \",\\\"backward_closed\\\":\" ++ boolJson (allBackwardClosed cert.numNodes cert.shieldMask cert.edges)",
        "    ++ \",\\\"no_policy_to_shield_edge\\\":\" ++ boolJson (checkNoPolicyToShieldEdge cert.numNodes cert.policyMask cert.shieldMask cert.edges)",
        "    ++ \",\\\"check_cut_mask\\\":\" ++ boolJson (checkCutMask cert)",
        "    ++ \",\\\"check_taint_path\\\":\" ++ boolJson (checkTaintPath cert) ++ \"}\"",
        "private def verdictJson (req : VerdictRequest) : String :=",
        "  match evalVerdict req with",
        "  | none => \"{\\\"ok\\\":false,\\\"code\\\":\\\"CLAUSE_SLOT_OVERFLOW\\\"}\"",
        "  | some o =>",
        "    \"{\\\"ok\\\":true,\\\"clause_count\\\":\" ++ toString o.clauseCount",
        "    ++ \",\\\"clause_verdicts\\\":\" ++ natListJson o.clauseVerdicts",
        "    ++ \",\\\"clause_airgaps\\\":\" ++ natListJson o.clauseAirgaps",
        "    ++ \",\\\"derived_hit_mask\\\":\" ++ toString o.derivedHitMask",
        "    ++ \",\\\"derived_refuted_mask\\\":\" ++ toString o.derivedRefutedMask",
        "    ++ \",\\\"proposal_abstain_flags\\\":\" ++ natListJson o.proposalAbstainFlags",
        "    ++ \",\\\"derived_abstention_count\\\":\" ++ toString o.derivedAbstentionCount",
        "    ++ \",\\\"derived_verdict_code\\\":\" ++ toString o.derivedVerdictCode",
        "    ++ \",\\\"derived_airgap_code\\\":\" ++ toString o.derivedAirgapCode",
        "    ++ \",\\\"wire_cuts\\\":{\\\"tainted_boundary\\\":\" ++ cutJson o.taintedBoundary",
        "    ++ \",\\\"protected_write\\\":\" ++ cutJson o.protectedWrite",
        "    ++ \",\\\"hard_combined\\\":\" ++ cutJson o.hardCombined",
        "    ++ \",\\\"tainted_write\\\":\" ++ cutJson o.taintedWrite ++ \"}}\"",
        "",
        "def main : IO Unit := do",
        "  let scalars : List String := [",
    ]
    for c in cases["scalars"]:  # type: ignore[index]
        fn_id = c["fn_id"]
        args = _lean_nat_list(c["args"])
        lines.append(
            f'    match callScalarById {fn_id} {args} with | some v => "{{\\"ok\\":true,\\"result\\":" ++ toString v ++ "}}" | none => "{{\\"ok\\":false}}",'
        )
    if lines[-1].endswith(","):
        lines[-1] = lines[-1][:-1]
    lines.append("  ]")
    lines.append("  let wireCerts : List String := [")
    for c in cases["wire_certs"]:  # type: ignore[index]
        p = c["payload"]
        lines.append(
            f"    wireCertJson {p['num_nodes']} {p['anchor']} {p['policy_mask']} {p['shield_mask']} {_lean_edge_list(p['edges'])},"
        )
    if lines[-1].endswith(","):
        lines[-1] = lines[-1][:-1]
    lines.append("  ]")
    lines.append("  let verdicts : List String := [")
    for c in cases["verdicts"]:  # type: ignore[index]
        p = c["payload"]
        am = 1 if p["action_mode"] else 0
        cs = "[" + ", ".join(_lean_clause(cl) for cl in p["clauses"]) + "]"
        ps = "[" + ", ".join(_lean_proposal(pr) for pr in p["raw_proposals"]) + "]"
        lines.append(
            f"    verdictJson {{ actionMode := {am}, clauses := {cs}, rawProposals := {ps} }},"
        )
    if lines[-1].endswith(","):
        lines[-1] = lines[-1][:-1]
    lines.extend([
        "  ]",
        "  IO.println (\"{\\\"scalars\\\":[\" ++ String.intercalate \",\" scalars ++ \"],\\\"wire_certs\\\":[\" ++ String.intercalate \",\" wireCerts ++ \"],\\\"verdicts\\\":[\" ++ String.intercalate \",\" verdicts ++ \"]}\")",
    ])
    return "\n".join(lines) + "\n"


def _find_lean_env() -> tuple[list[str], dict[str, str]]:
    lean_cmd = ["lean"]
    if not subprocess.run(["which", "lean"], capture_output=True, text=True, check=False).stdout.strip():
        elan_lean = pathlib.Path.home() / ".elan" / "bin" / "lean"
        if elan_lean.exists():
            lean_cmd = [str(elan_lean)]

    env = dict(os.environ)
    if (CORE_ISOLATED_LEAN_LIB / "Dao" / "Alignment" / "Runtime" / "VerdictKernel.olean").exists():
        env["LEAN_PATH"] = str(CORE_ISOLATED_LEAN_LIB)
    elif (MAIN_LEAN_LIB / "Dao" / "Alignment" / "Runtime" / "VerdictKernel.olean").exists():
        env["LEAN_PATH"] = str(MAIN_LEAN_LIB)
    else:
        raise RuntimeError("Compiled VerdictKernel.olean not found in formal/core-isolated/.lake or formal/.lake")
    return lean_cmd, env


def _resolve_wasm_path() -> pathlib.Path:
    candidates = [
        ROOT / "wen" / "web" / "dist" / "daoli_verdict_wasm.wasm",
        ROOT / "wen" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_verdict_wasm.wasm",
    ]
    git_common = subprocess.run(
        ["git", "-C", str(ROOT), "rev-parse", "--git-common-dir"],
        capture_output=True,
        text=True,
        check=False,
    )
    if git_common.returncode == 0 and git_common.stdout.strip():
        common_root = pathlib.Path(git_common.stdout.strip()).resolve().parent
        candidates.append(common_root / "wen" / "web" / "dist" / "daoli_verdict_wasm.wasm")
        candidates.append(common_root / "wen" / "target" / "wasm32-unknown-unknown" / "release" / "daoli_verdict_wasm.wasm")
    for c in candidates:
        if c.exists():
            return c
    return candidates[0]


def main() -> int:
    wasm_path = _resolve_wasm_path()
    if not wasm_path.exists():
        print(f"ERROR: missing WASM artifact: {wasm_path}", file=sys.stderr)
        return 2
    if not HOST_MJS_PATH.exists():
        print(f"ERROR: missing WASM host runtime: {HOST_MJS_PATH}", file=sys.stderr)
        return 2

    cases = _build_cases()
    with tempfile.TemporaryDirectory(prefix="verdict_kernel_parity_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        node_js = tmp_dir / "run_wasm.mjs"
        lean_src = tmp_dir / "RunParity.lean"
        node_js.write_text(_NODE_RUNNER_JS, encoding="utf-8")
        lean_src.write_text(_build_lean_script(cases), encoding="utf-8")

        node_proc = subprocess.run(
            ["node", str(node_js), str(HOST_MJS_PATH), str(wasm_path)],
            input=json.dumps(cases),
            capture_output=True,
            text=True,
            check=False,
        )
        if node_proc.returncode != 0:
            print(f"Node WASM runner failed ({node_proc.returncode}):\n{node_proc.stderr}", file=sys.stderr)
            return 2
        wasm_out = json.loads(node_proc.stdout)

        lean_cmd, lean_env = _find_lean_env()
        lean_proc = subprocess.run(
            lean_cmd + ["--run", str(lean_src)],
            cwd=str(ROOT / "formal"),
            env=lean_env,
            capture_output=True,
            text=True,
            check=False,
        )
        if lean_proc.returncode != 0:
            print(
                f"Lean VerdictKernel runner failed ({lean_proc.returncode}):\n{lean_proc.stdout}\n{lean_proc.stderr}",
                file=sys.stderr,
            )
            return 2
        lean_out = json.loads(lean_proc.stdout)

    mismatches: list[str] = []

    for c, w, l in zip(cases["scalars"], wasm_out["scalars"], lean_out["scalars"], strict=True):  # type: ignore[index]
        if w != l:
            mismatches.append(f"scalar {c['name']} (fn_id={c['fn_id']}, args={c['args']}): wasm={w} lean={l}")

    for c, w, l in zip(cases["wire_certs"], wasm_out["wire_certs"], lean_out["wire_certs"], strict=True):  # type: ignore[index]
        if w != l:
            mismatches.append(f"wire_cert {c['name']}: wasm={w} lean={l}")

    compare_fields = [
        "ok",
        "code",
        "clause_count",
        "clause_verdicts",
        "clause_airgaps",
        "derived_hit_mask",
        "derived_refuted_mask",
        "proposal_abstain_flags",
        "derived_abstention_count",
        "derived_verdict_code",
        "derived_airgap_code",
        "wire_cuts",
    ]
    for c, w, l in zip(cases["verdicts"], wasm_out["verdicts"], lean_out["verdicts"], strict=True):  # type: ignore[index]
        for k in compare_fields:
            if w.get(k) != l.get(k):
                mismatches.append(f"verdict {c['name']} field {k}: wasm={w.get(k)} lean={l.get(k)}")

    total = len(cases["scalars"]) + len(cases["wire_certs"]) + len(cases["verdicts"])  # type: ignore[arg-type]
    if mismatches:
        print(f"PARITY_FAILED: {len(mismatches)} mismatches across {total} test vectors:", file=sys.stderr)
        for msg in mismatches:
            print(f"  - {msg}", file=sys.stderr)
        return 1

    print(
        f"PARITY_OK: {len(cases['scalars'])} scalars (fn_id 1..17) + "  # type: ignore[arg-type]
        f"{len(cases['wire_certs'])} wire_certs + {len(cases['verdicts'])} eval_verdict scenarios "  # type: ignore[arg-type]
        f"({total}/{total} bit-exact between live daoli_verdict_wasm.wasm and Lean Dao.Alignment.Runtime.VerdictKernel; 0 floats, 0 imports)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
