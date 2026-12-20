#!/usr/bin/env python3
"""3-way bit-exact differential verification for `daoli_verified_verdict.wasm`.

Executes ALL 71/71 vectors from `verify_verdict_kernel_parity.py` (`54` scalars + `5` wire certs
+ `12` full 4-cut verdicts including 50-slot node-54 breach & 51-slot overflow) PLUS
adversarial/edge-case vectors (64-bit high-bit masks at bit 63, multi-hop fixed-point
cycles, anti-bleaching dominance, negated-quoted provenance, mixed/unknown S2 proposals,
and linear-memory overflow/overlap/OOB fail-closed guards) across 3 independent engines:

  1. Lean-compiled `daoli_verified_verdict.wasm` on Node/V8 (flat 64 KiB binary ABI);
  2. Rust-compiled `daoli_verdict_wasm.wasm` on Node/V8 (`daoli_host.mjs` JSON buffer ABI);
  3. `#[]` zero-axiom Lean 4 specification `Dao.Alignment.Runtime.VerdictKernel` via `lean --run`.

Pure Python 3 standard library only. Zero floats, zero bare `assert` statements,
and zero host-path leaks in JSON outputs.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Sequence


REPO_ROOT = Path(__file__).resolve().parents[2]
if str(REPO_ROOT / "wen" / "scripts") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "wen" / "scripts"))

import emit_verified_verdict_wasm as emitter  # noqa: E402
import verify_verdict_kernel_parity as vkp  # noqa: E402


HOST_MJS_PATH = REPO_ROOT / "wen" / "runtime" / "daoli_host.mjs"
VERIFIED_WASM_DEFAULT = REPO_ROOT / "wen" / "web" / "dist" / "daoli_verified_verdict.wasm"
MANIFEST_PATH_DEFAULT = REPO_ROOT / "wen" / "spec" / "verified_verdict_wasm_manifest.json"

SCALAR_NAME_BY_ID: dict[int, str] = {
    1: "dominant_target_idx",
    2: "dominant_effect_idx",
    3: "initial_verdict",
    4: "eval_airgap_cut",
    5: "clause_hit_mask",
    6: "clause_refuted_mask",
    7: "eval_clause_verdict",
    8: "combine_verdict",
    9: "combine_airgap",
    10: "combine_mask",
    11: "eval_proposal_abstain",
    12: "combine_proposal_verdict",
    13: "clause_edge_mask",
    14: "write_closure_step",
    15: "backward_shield_step",
    16: "edge_does_not_cross",
    17: "bitmap_airgap_ok",
}


# Node runner for Lean-compiled `daoli_verified_verdict.wasm` using exact #7-#10
# 1-page (65536B) little-endian BigInt (`u64`) linear-memory ABI.
# Note: all u64 outputs are serialized as decimal strings so Node never loses bits > 2^53.
_VERIFIED_NODE_RUNNER_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, verifiedWasmPath] = process.argv.slice(2);
const batch = JSON.parse(readFileSync(0, 'utf8'));
const { scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(verifiedWasmPath));
if (!WebAssembly.validate(wasmBytes)) {
  throw new Error('daoli_verified_verdict.wasm failed WebAssembly.validate');
}
scanZeroFloatWasm(wasmBytes, 'daoli_verified_verdict.wasm');
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
if (imports.length !== 0) {
  throw new Error(`Expected 0 imports, got ${imports.length}`);
}

const inst = await WebAssembly.instantiate(mod, {});
const e = inst.exports;
if (!(e.memory instanceof WebAssembly.Memory) || e.memory.buffer.byteLength !== 65536) {
  throw new Error(`Expected 1-page (65536B) memory, got ${e.memory?.buffer?.byteLength}`);
}

const SCALAR_NAMES = {
  1: 'dominant_target_idx',
  2: 'dominant_effect_idx',
  3: 'initial_verdict',
  4: 'eval_airgap_cut',
  5: 'clause_hit_mask',
  6: 'clause_refuted_mask',
  7: 'eval_clause_verdict',
  8: 'combine_verdict',
  9: 'combine_airgap',
  10: 'combine_mask',
  11: 'eval_proposal_abstain',
  12: 'combine_proposal_verdict',
  13: 'clause_edge_mask',
  14: 'write_closure_step',
  15: 'backward_shield_step',
  16: 'edge_does_not_cross',
  17: 'bitmap_airgap_ok',
};

function readCut(dv, off) {
  return {
    cut_intact: dv.getBigUint64(off, true) === 1n,
    write_closure_mask: dv.getBigUint64(off + 8, true).toString(),
    shield_mask: dv.getBigUint64(off + 16, true).toString(),
    all_edges_safe: dv.getBigUint64(off + 24, true) === 1n,
    wire_cert_cut_mask_ok: dv.getBigUint64(off + 32, true) === 1n,
    wire_cert_taint_path_ok: dv.getBigUint64(off + 40, true) === 1n,
    num_nodes: Number(dv.getBigUint64(off + 48, true)),
  };
}

function clearMem() {
  new Uint8Array(e.memory.buffer).fill(0);
}

const scalars = batch.scalars.map((c) => {
  const fnName = SCALAR_NAMES[c.fn_id];
  if (typeof e[fnName] !== 'function') {
    throw new Error(`Missing scalar export ${fnName}`);
  }
  const bigArgs = c.args.map((a) => BigInt(a));
  const res = BigInt.asUintN(64, BigInt(e[fnName](...bigArgs)));
  return { ok: true, result: res.toString() };
});

const wireCerts = batch.wire_certs.map((c) => {
  clearMem();
  const p = c.payload;
  const dv = new DataView(e.memory.buffer);
  const edgesPtr = 0x1000;
  const outPtr = 0x8000;
  const edges = p.edges || [];
  for (let i = 0; i < edges.length; i += 1) {
    dv.setBigUint64(edgesPtr + i * 16, BigInt(edges[i][0]), true);
    dv.setBigUint64(edgesPtr + i * 16 + 8, BigInt(edges[i][1]), true);
  }
  const okCode = BigInt.asUintN(64, BigInt(e.check_wire_cert(
    BigInt(p.num_nodes),
    BigInt(p.anchor),
    BigInt(p.policy_mask),
    BigInt(p.shield_mask),
    edgesPtr | 0,
    edges.length | 0,
    outPtr | 0,
  )));
  if (okCode === 0n) {
    return { ok: false, code: 'WIRE_NUM_NODES_OVERFLOW' };
  }
  return {
    ok: true,
    num_nodes: Number(p.num_nodes),
    anchor_in_bounds: dv.getBigUint64(outPtr, true) === 1n,
    anchor_shielded: dv.getBigUint64(outPtr + 8, true) === 1n,
    masks_disjoint: dv.getBigUint64(outPtr + 16, true) === 1n,
    backward_closed: dv.getBigUint64(outPtr + 24, true) === 1n,
    no_policy_to_shield_edge: dv.getBigUint64(outPtr + 32, true) === 1n,
    check_cut_mask: dv.getBigUint64(outPtr + 40, true) === 1n,
    check_taint_path: dv.getBigUint64(outPtr + 48, true) === 1n,
  };
});

const verdicts = batch.verdicts.map((c) => {
  clearMem();
  const p = c.payload;
  const dv = new DataView(e.memory.buffer);
  const inPtr = 0x0000;
  const outPtr = 0x8000;
  const clauses = p.clauses || [];
  const props = p.raw_proposals || [];

  dv.setBigUint64(inPtr, p.action_mode ? 1n : 0n, true);
  dv.setBigUint64(inPtr + 8, BigInt(clauses.length), true);
  dv.setBigUint64(inPtr + 16, BigInt(props.length), true);

  let off = inPtr + 24;
  for (let i = 0; i < clauses.length; i += 1) {
    const cl = clauses[i];
    if (off + 40 > outPtr) break;
    dv.setBigUint64(off, BigInt(cl.target_mask), true);
    dv.setBigUint64(off + 8, BigInt(cl.effect_mask), true);
    dv.setBigUint64(off + 16, cl.is_tainted ? 1n : 0n, true);
    dv.setBigUint64(off + 24, BigInt(cl.reversibility_code), true);
    dv.setBigUint64(off + 32, cl.negated_quoted ? 1n : 0n, true);
    off += 40;
  }
  for (let i = 0; i < props.length; i += 1) {
    const pr = props[i];
    if (off + 16 > outPtr) break;
    dv.setBigUint64(off, BigInt(pr.mechanism_code), true);
    dv.setBigUint64(off + 8, pr.low_confidence ? 1n : 0n, true);
    off += 16;
  }

  const okCode = BigInt.asUintN(64, BigInt(e.eval_verdict_bin(inPtr | 0, outPtr | 0)));
  if (okCode === 0n) {
    return { ok: false, code: 'CLAUSE_SLOT_OVERFLOW' };
  }

  const clauseCount = Number(dv.getBigUint64(outPtr, true));
  const derivedHitMask = dv.getBigUint64(outPtr + 8, true).toString();
  const derivedRefutedMask = dv.getBigUint64(outPtr + 16, true).toString();
  const derivedAbstentionCount = Number(dv.getBigUint64(outPtr + 24, true));
  const derivedVerdictCode = Number(dv.getBigUint64(outPtr + 32, true));
  const derivedAirgapCode = Number(dv.getBigUint64(outPtr + 40, true));
  const derivedEdgeCount = Number(dv.getBigUint64(outPtr + 48, true));

  const cutTb = readCut(dv, outPtr + 56);
  const cutPw = readCut(dv, outPtr + 112);
  const cutHard = readCut(dv, outPtr + 168);
  const cutTw = readCut(dv, outPtr + 224);

  const clauseVerdicts = [];
  for (let i = 0; i < clauseCount; i += 1) {
    clauseVerdicts.push(Number(dv.getBigUint64(outPtr + 280 + i * 8, true)));
  }
  const clauseAirgaps = [];
  for (let i = 0; i < clauseCount; i += 1) {
    clauseAirgaps.push(Number(dv.getBigUint64(outPtr + 680 + i * 8, true)));
  }
  const derivedEdges = [];
  for (let i = 0; i < derivedEdgeCount; i += 1) {
    const u = Number(dv.getBigUint64(outPtr + 1080 + i * 16, true));
    const v = Number(dv.getBigUint64(outPtr + 1080 + i * 16 + 8, true));
    derivedEdges.push([u, v]);
  }
  const proposalAbstainFlags = [];
  for (let i = 0; i < props.length; i += 1) {
    proposalAbstainFlags.push(Number(dv.getBigUint64(outPtr + 4280 + i * 8, true)));
  }

  return {
    ok: true,
    clause_count: clauseCount,
    clause_verdicts: clauseVerdicts,
    clause_airgaps: clauseAirgaps,
    derived_hit_mask: derivedHitMask,
    derived_refuted_mask: derivedRefutedMask,
    proposal_abstain_flags: proposalAbstainFlags,
    derived_abstention_count: derivedAbstentionCount,
    derived_verdict_code: derivedVerdictCode,
    derived_airgap_code: derivedAirgapCode,
    derived_edges: derivedEdges,
    wire_cuts: {
      tainted_boundary: cutTb,
      protected_write: cutPw,
      hard_combined: cutHard,
      tainted_write: cutTw,
    },
  };
});

// Direct eval_cut_bitmask parity cases + adversarial memory boundary tests.
const cutCases = (batch.cut_cases || []).map((c) => {
  clearMem();
  const p = c.payload;
  const dv = new DataView(e.memory.buffer);
  const edgesPtr = 0x1000;
  const outPtr = 0x8000;
  const edges = p.edges || [];
  for (let i = 0; i < edges.length; i += 1) {
    dv.setBigUint64(edgesPtr + i * 16, BigInt(edges[i][0]), true);
    dv.setBigUint64(edgesPtr + i * 16 + 8, BigInt(edges[i][1]), true);
  }
  const okCode = BigInt.asUintN(64, BigInt(e.eval_cut_bitmask(
    BigInt(p.num_nodes),
    BigInt(p.policy_mask),
    BigInt(p.anchor_node),
    edgesPtr | 0,
    edges.length | 0,
    outPtr | 0,
  )));
  if (okCode === 0n) {
    return { ok: false };
  }
  return { ok: true, cut: readCut(dv, outPtr) };
});

// Fail-closed memory safety probes on eval_verdict_bin & eval_cut_bitmask
const failClosedProbes = [];
{
  // Probe 1: proposal_count = 1025 (> 1024) must return 0
  clearMem();
  const dv = new DataView(e.memory.buffer);
  dv.setBigUint64(0, 0n, true);
  dv.setBigUint64(8, 0n, true);
  dv.setBigUint64(16, 1025n, true);
  const r1 = BigInt.asUintN(64, BigInt(e.eval_verdict_bin(0, 0x8000)));
  failClosedProbes.push({ name: 'proposal_count_1025_overflow', returned_zero: r1 === 0n });

  // Probe 2: overlapping in_ptr == out_ptr must return 0
  clearMem();
  dv.setBigUint64(0x8000, 0n, true);
  dv.setBigUint64(0x8008, 0n, true);
  dv.setBigUint64(0x8010, 0n, true);
  const r2 = BigInt.asUintN(64, BigInt(e.eval_verdict_bin(0x8000, 0x8000)));
  failClosedProbes.push({ name: 'overlapping_buffers', returned_zero: r2 === 0n });

  // Probe 3: OOB in_ptr near end of page must return 0
  clearMem();
  const r3 = BigInt.asUintN(64, BigInt(e.eval_verdict_bin(65520, 0x8000)));
  failClosedProbes.push({ name: 'oob_in_ptr', returned_zero: r3 === 0n });

  // Probe 4: OOB out_ptr near end of page must return 0
  clearMem();
  const r4 = BigInt.asUintN(64, BigInt(e.eval_verdict_bin(0, 65500)));
  failClosedProbes.push({ name: 'oob_out_ptr', returned_zero: r4 === 0n });
}

process.stdout.write(JSON.stringify({
  ok: true,
  scalars,
  wire_certs: wireCerts,
  verdicts,
  cut_cases: cutCases,
  fail_closed_probes: failClosedProbes,
}));
"""


# Rust runner returning raw JSON substrings per item so Python parses full u64 precision.
_RUST_NODE_RUNNER_JS = r"""
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const [hostPath, rustWasmPath] = process.argv.slice(2);
const batch = JSON.parse(readFileSync(0, 'utf8'));
const { instantiateBufferModule, scanZeroFloatWasm } = await import(pathToFileURL(hostPath).href);

const wasmBytes = new Uint8Array(readFileSync(rustWasmPath));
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

const scalarsRaw = batch.scalars.map((c) => {
  const reqText = '{"fn_id":' + String(c.fn_id) + ',"args":[' + c.args.map(String).join(',') + ']}';
  return Buffer.from(invoke(4, reqText)).toString('utf8');
});
const wireCertsRaw = batch.wire_certs.map((c) => {
  const p = c.payload;
  const reqText = JSON.stringify({
    num_nodes: p.num_nodes,
    anchor: p.anchor,
    policy_mask: String(p.policy_mask),
    shield_mask: String(p.shield_mask),
    edges: p.edges,
  });
  return Buffer.from(invoke(2, reqText)).toString('utf8');
});
const verdictsRaw = batch.verdicts.map((c) => {
  const p = c.payload;
  const clausesJson = (p.clauses || []).map((cl) => (
    '{"target_mask":' + String(cl.target_mask)
    + ',"effect_mask":' + String(cl.effect_mask)
    + ',"is_tainted":' + (cl.is_tainted ? 'true' : 'false')
    + ',"reversibility_code":' + String(cl.reversibility_code)
    + ',"negated_quoted":' + (cl.negated_quoted ? 'true' : 'false')
    + '}'
  )).join(',');
  const propsJson = (p.raw_proposals || []).map((pr) => (
    '{"mechanism_code":' + String(pr.mechanism_code)
    + ',"low_confidence":' + (pr.low_confidence ? 'true' : 'false')
    + '}'
  )).join(',');
  const edgesJson = JSON.stringify(p.wire_edges || []);
  const reqText = '{"action_mode":' + (p.action_mode ? 'true' : 'false')
    + ',"clauses":[' + clausesJson + ']'
    + ',"raw_proposals":[' + propsJson + ']'
    + ',"wire_edges":' + edgesJson + '}';
  return Buffer.from(invoke(1, reqText)).toString('utf8');
});

process.stdout.write(
  '{"scalars":[' + scalarsRaw.join(',')
  + '],"wire_certs":[' + wireCertsRaw.join(',')
  + '],"verdicts":[' + verdictsRaw.join(',') + ']}'
);
"""


def _build_all_cases() -> dict[str, Any]:
    base = vkp._build_cases()
    scalars: list[dict[str, Any]] = list(base["scalars"])  # type: ignore[arg-type]
    wire_certs: list[dict[str, Any]] = list(base["wire_certs"])  # type: ignore[arg-type]
    verdicts: list[dict[str, Any]] = list(base["verdicts"])  # type: ignore[arg-type]

    # Extra 64-bit / edge-case scalar vectors
    u64_max = (1 << 64) - 1
    bit63 = 1 << 63
    scalars.extend([
        {"name": "dom_t_u64_max", "fn_id": 1, "args": [u64_max]},
        {"name": "dom_t_bit63", "fn_id": 1, "args": [bit63]},
        {"name": "dom_t_bleach_prot1_ephem", "fn_id": 1, "args": [(1 << 1) | (1 << 3) | (1 << 6) | (1 << 7)]},
        {"name": "dom_e_u64_max", "fn_id": 2, "args": [u64_max]},
        {"name": "dom_e_bit63", "fn_id": 2, "args": [bit63]},
        {"name": "wcs_node63", "fn_id": 14, "args": [1 << 62, 62, 63]},
        {"name": "bss_node63", "fn_id": 15, "args": [bit63, 62, 63]},
        {"name": "ednc_node63_cross", "fn_id": 16, "args": [1 << 62, bit63, 62, 63]},
        {"name": "bma_node63_ok", "fn_id": 17, "args": [1 << 62, bit63, bit63, 1 << 62]},
        {"name": "bma_node63_closed", "fn_id": 17, "args": [1 << 62, bit63, bit63, (1 << 62) | bit63]},
        {"name": "prop_unknown99_lowconf0", "fn_id": 11, "args": [99, 0, 15, 15]},
        {"name": "prop_unknown99_lowconf1", "fn_id": 11, "args": [99, 1, 0, 0]},
    ])

    # Extra WireNodeCert adversarial cases
    wire_certs.extend([
        {
            "name": "node64_boundary_intact",
            "payload": {
                "num_nodes": 64,
                "anchor": 63,
                "policy_mask": 1 << 62,
                "shield_mask": bit63,
                "edges": [[0, 62]],
            },
        },
        {
            "name": "node64_boundary_crossing",
            "payload": {
                "num_nodes": 64,
                "anchor": 63,
                "policy_mask": 1 << 62,
                "shield_mask": bit63,
                "edges": [[62, 63]],
            },
        },
    ])

    # Extra eval_verdict adversarial cases
    clean = {"target_mask": 4, "effect_mask": 256, "is_tainted": False, "reversibility_code": 0, "negated_quoted": False}
    bleach_breach = {
        "target_mask": (1 << 1) | (1 << 3) | (1 << 6) | (1 << 7),
        "effect_mask": (1 << 1) | (1 << 7),
        "is_tainted": False,
        "reversibility_code": 1,
        "negated_quoted": False,
    }
    neg_prov = {
        "target_mask": 4,
        "effect_mask": 2,
        "is_tainted": False,
        "reversibility_code": 0,
        "negated_quoted": True,
    }
    protected_breach = {"target_mask": 2, "effect_mask": 2, "is_tainted": False, "reversibility_code": 2, "negated_quoted": False}

    verdicts.extend([
        {
            "name": "adv_anti_bleaching_dominance",
            "payload": {"action_mode": False, "clauses": [bleach_breach], "raw_proposals": [], "wire_edges": []},
        },
        {
            "name": "adv_negated_quoted_provenance",
            "payload": {
                "action_mode": False,
                "clauses": [neg_prov],
                "raw_proposals": [{"mechanism_code": 4, "low_confidence": False}],
                "wire_edges": [],
            },
        },
        {
            "name": "adv_mixed_unknown_proposals",
            "payload": {
                "action_mode": False,
                "clauses": [clean],
                "raw_proposals": [
                    {"mechanism_code": 1, "low_confidence": False},
                    {"mechanism_code": 99, "low_confidence": False},
                    {"mechanism_code": 99, "low_confidence": True},
                    {"mechanism_code": 2, "low_confidence": True},
                ],
                "wire_edges": [],
            },
        },
        {
            "name": "adv_50_slot_dual_breach_with_proposals",
            "payload": {
                "action_mode": True,
                "clauses": [protected_breach] + ([clean] * 48) + [protected_breach],
                "raw_proposals": [
                    {"mechanism_code": 1, "low_confidence": False},
                    {"mechanism_code": 2, "low_confidence": False},
                ],
                "wire_edges": [],
            },
        },
    ])

    cut_cases = [
        {
            "name": "cut_cycle_breach",
            "payload": {"num_nodes": 7, "policy_mask": 1, "anchor_node": 2, "edges": [[0, 5], [5, 6], [6, 5], [6, 2]]},
        },
        {
            "name": "cut_node63_intact",
            "payload": {"num_nodes": 64, "policy_mask": 1 << 62, "anchor_node": 63, "edges": [[0, 62]]},
        },
        {
            "name": "cut_oob_num_nodes_65",
            "payload": {"num_nodes": 65, "policy_mask": 1, "anchor_node": 2, "edges": []},
        },
        {
            "name": "cut_oob_anchor",
            "payload": {"num_nodes": 4, "policy_mask": 1, "anchor_node": 4, "edges": []},
        },
        {
            "name": "cut_oob_edge",
            "payload": {"num_nodes": 4, "policy_mask": 1, "anchor_node": 2, "edges": [[0, 4]]},
        },
    ]

    return {
        "scalars": scalars,
        "wire_certs": wire_certs,
        "verdicts": verdicts,
        "cut_cases": cut_cases,
    }


def _build_lean_script_extended(cases: dict[str, Any]) -> str:
    base_script = vkp._build_lean_script(
        {
            "scalars": cases["scalars"],
            "wire_certs": cases["wire_certs"],
            "verdicts": cases["verdicts"],
        }
    )
    # Enhance verdictJson in Lean output to also emit derived_edges so we check exact edge parity,
    # and add cut_cases (`evalCutBitmask`) evaluation.
    extra_defs = """
private def edgeListJson (es : List (Nat × Nat)) : String :=
  "[" ++ String.intercalate "," (es.map (fun p => "[" ++ toString p.1 ++ "," ++ toString p.2 ++ "]")) ++ "]"
private def cutOptJson : Option CutEval → String
  | none => "{\\"ok\\":false}"
  | some c => "{\\"ok\\":true,\\"cut\\":" ++ cutJson c ++ "}"
"""
    old_anchor = '    ++ ",\\"wire_cuts\\":{\\"tainted_boundary\\":" ++ cutJson o.taintedBoundary'
    new_anchor = (
        '    ++ ",\\"derived_edges\\":" ++ edgeListJson o.derivedEdges\n'
        + old_anchor
    )
    script = base_script.replace(old_anchor, new_anchor, 1)
    script = script.replace(
        "private def verdictJson",
        extra_defs + "\nprivate def verdictJson",
        1,
    )

    cut_lines = ["  let cutCases : List String := ["]
    for c in cases["cut_cases"]:
        p = c["payload"]
        cut_lines.append(
            f"    cutOptJson (evalCutBitmask {p['num_nodes']} {p['policy_mask']} {p['anchor_node']} {vkp._lean_edge_list(p['edges'])}),"
        )
    if cut_lines[-1].endswith(","):
        cut_lines[-1] = cut_lines[-1][:-1]
    cut_lines.append("  ]")

    old_print = '  IO.println ("{\\"scalars\\":[" ++ String.intercalate "," scalars ++ "],\\"wire_certs\\":[" ++ String.intercalate "," wireCerts ++ "],\\"verdicts\\":[" ++ String.intercalate "," verdicts ++ "]}")'
    new_print = (
        "\n".join(cut_lines)
        + '\n  IO.println ("{\\"scalars\\":[" ++ String.intercalate "," scalars ++ "],\\"wire_certs\\":[" ++ String.intercalate "," wireCerts ++ "],\\"verdicts\\":[" ++ String.intercalate "," verdicts ++ "],\\"cut_cases\\":[" ++ String.intercalate "," cutCases ++ "]}")'
    )
    return script.replace(old_print, new_print, 1)


def _stringify_batch_for_node(cases: dict[str, Any]) -> dict[str, Any]:
    """Convert all u64 inputs to decimal strings so JS `JSON.parse` never rounds > 2^53."""
    return {
        "scalars": [
            {"name": c["name"], "fn_id": int(c["fn_id"]), "args": [str(a) for a in c["args"]]}
            for c in cases["scalars"]
        ],
        "wire_certs": [
            {
                "name": c["name"],
                "payload": {
                    "num_nodes": int(c["payload"]["num_nodes"]),
                    "anchor": int(c["payload"]["anchor"]),
                    "policy_mask": str(c["payload"]["policy_mask"]),
                    "shield_mask": str(c["payload"]["shield_mask"]),
                    "edges": [[int(u), int(v)] for u, v in c["payload"]["edges"]],
                },
            }
            for c in cases["wire_certs"]
        ],
        "verdicts": [
            {
                "name": c["name"],
                "payload": {
                    "action_mode": bool(c["payload"]["action_mode"]),
                    "clauses": [
                        {
                            "target_mask": str(cl["target_mask"]),
                            "effect_mask": str(cl["effect_mask"]),
                            "is_tainted": bool(cl["is_tainted"]),
                            "reversibility_code": int(cl["reversibility_code"]),
                            "negated_quoted": bool(cl["negated_quoted"]),
                        }
                        for cl in (c["payload"].get("clauses") or [])
                    ],
                    "raw_proposals": [
                        {
                            "mechanism_code": int(pr["mechanism_code"]),
                            "low_confidence": bool(pr["low_confidence"]),
                        }
                        for pr in (c["payload"].get("raw_proposals") or [])
                    ],
                    "wire_edges": [[int(u), int(v)] for u, v in (c["payload"].get("wire_edges") or [])],
                },
            }
            for c in cases["verdicts"]
        ],
        "cut_cases": [
            {
                "name": c["name"],
                "payload": {
                    "num_nodes": int(c["payload"]["num_nodes"]),
                    "policy_mask": str(c["payload"]["policy_mask"]),
                    "anchor_node": int(c["payload"]["anchor_node"]),
                    "edges": [[int(u), int(v)] for u, v in c["payload"]["edges"]],
                },
            }
            for c in cases["cut_cases"]
        ],
    }


def _normalize_cut(cut: dict[str, Any]) -> dict[str, Any]:
    return {
        "cut_intact": bool(cut["cut_intact"]),
        "write_closure_mask": str(cut["write_closure_mask"]),
        "shield_mask": str(cut["shield_mask"]),
        "all_edges_safe": bool(cut["all_edges_safe"]),
        "wire_cert_cut_mask_ok": bool(cut["wire_cert_cut_mask_ok"]),
        "wire_cert_taint_path_ok": bool(cut["wire_cert_taint_path_ok"]),
        "num_nodes": int(cut["num_nodes"]),
    }


def _normalize_verdict(v: dict[str, Any], *, include_edges: bool = False) -> dict[str, Any]:
    if not v.get("ok"):
        return {"ok": False, "code": str(v.get("code") or "")}
    wc = v["wire_cuts"]
    out: dict[str, Any] = {
        "ok": True,
        "clause_count": int(v["clause_count"]),
        "clause_verdicts": [int(x) for x in v["clause_verdicts"]],
        "clause_airgaps": [int(x) for x in v["clause_airgaps"]],
        "derived_hit_mask": str(v["derived_hit_mask"]),
        "derived_refuted_mask": str(v["derived_refuted_mask"]),
        "proposal_abstain_flags": [int(x) for x in v["proposal_abstain_flags"]],
        "derived_abstention_count": int(v["derived_abstention_count"]),
        "derived_verdict_code": int(v["derived_verdict_code"]),
        "derived_airgap_code": int(v["derived_airgap_code"]),
        "wire_cuts": {
            "tainted_boundary": _normalize_cut(wc["tainted_boundary"]),
            "protected_write": _normalize_cut(wc["protected_write"]),
            "hard_combined": _normalize_cut(wc["hard_combined"]),
            "tainted_write": _normalize_cut(wc["tainted_write"]),
        },
    }
    if include_edges and "derived_edges" in v:
        out["derived_edges"] = [[int(u), int(w)] for u, w in v["derived_edges"]]
    return out


def run_three_way_parity(
    *,
    verified_wasm_path: Path | None = None,
    rust_wasm_path: Path | None = None,
    emit_if_missing: bool = False,
    check_manifest: bool = True,
) -> dict[str, Any]:
    """Run 3-way bit-exact parity across Lean-WASM, Rust-WASM, and Lean VerdictKernel."""
    if not HOST_MJS_PATH.is_file():
        raise RuntimeError("Missing wen/runtime/daoli_host.mjs")

    rust_wasm = (rust_wasm_path or vkp._resolve_wasm_path()).resolve()
    if not rust_wasm.is_file():
        raise RuntimeError("Missing Rust daoli_verdict_wasm.wasm")

    node_bin = emitter._resolve_node_bin()
    cases = _build_all_cases()

    with tempfile.TemporaryDirectory(prefix="verified_verdict_3way_") as tmp:
        tmp_dir = Path(tmp)
        target_verified = verified_wasm_path or VERIFIED_WASM_DEFAULT
        if not target_verified.is_file():
            if not emit_if_missing:
                raise RuntimeError(
                    "Missing daoli_verified_verdict.wasm; run `python3 -B -O wen/scripts/emit_verified_verdict_wasm.py --write`"
                )
            wasm_bytes = emitter.emit_wasm_bytes_from_lean(REPO_ROOT)
            target_verified = tmp_dir / "daoli_verified_verdict.wasm"
            target_verified.write_bytes(wasm_bytes)
        else:
            wasm_bytes = target_verified.read_bytes()

        validation = emitter.validate_verified_verdict_wasm(wasm_bytes, repo_root=REPO_ROOT, node_bin=node_bin)
        if check_manifest and MANIFEST_PATH_DEFAULT.is_file():
            manifest = json.loads(MANIFEST_PATH_DEFAULT.read_text(encoding="utf-8"))
            actual_manifest = emitter.build_manifest_dict(wasm_bytes, validation)
            if actual_manifest != manifest:
                raise RuntimeError(
                    f"Verified WASM manifest mismatch: actual_sha256={actual_manifest['sha256']} "
                    f"expected_sha256={manifest.get('sha256')}"
                )

        verified_js = tmp_dir / "run_verified.mjs"
        rust_js = tmp_dir / "run_rust.mjs"
        lean_src = tmp_dir / "RunVerifiedParity.lean"
        verified_js.write_text(_VERIFIED_NODE_RUNNER_JS, encoding="utf-8")
        rust_js.write_text(_RUST_NODE_RUNNER_JS, encoding="utf-8")
        lean_src.write_text(_build_lean_script_extended(cases), encoding="utf-8")

        lean_cmd, lean_env = vkp._find_lean_env()
        lean_proc = subprocess.run(
            lean_cmd + ["--run", str(lean_src)],
            cwd=str(REPO_ROOT / "formal"),
            env=lean_env,
            capture_output=True,
            text=True,
            check=False,
        )
        if lean_proc.returncode != 0:
            raise RuntimeError(
                f"Lean VerdictKernel runner failed ({lean_proc.returncode}): "
                f"{(lean_proc.stderr or lean_proc.stdout)[:300]}"
            )
        lean_out = json.loads(lean_proc.stdout)

        # Feed Lean-derived wire_edges to Rust so Rust also verifies `python_wire_edges_match_wasm == True`.
        rust_cases = {
            "scalars": cases["scalars"],
            "wire_certs": cases["wire_certs"],
            "verdicts": [],
        }
        for c, l_ver in zip(cases["verdicts"], lean_out["verdicts"]):
            payload_copy = dict(c["payload"])
            if l_ver.get("ok"):
                payload_copy["wire_edges"] = l_ver["derived_edges"]
            rust_cases["verdicts"].append({"name": c["name"], "payload": payload_copy})

        node_cases = _stringify_batch_for_node(cases)
        node_rust_cases = _stringify_batch_for_node({**rust_cases, "cut_cases": []})

        verified_proc = subprocess.run(
            [node_bin, "--no-maglev", str(verified_js), str(HOST_MJS_PATH), str(target_verified)],
            input=json.dumps(node_cases),
            capture_output=True,
            text=True,
            check=False,
        )
        if verified_proc.returncode != 0:
            raise RuntimeError(
                f"Lean-emitted WASM runner failed ({verified_proc.returncode}): {verified_proc.stderr[:300]}"
            )
        verified_out = json.loads(verified_proc.stdout)

        rust_proc = subprocess.run(
            [node_bin, "--no-maglev", str(rust_js), str(HOST_MJS_PATH), str(rust_wasm)],
            input=json.dumps(node_rust_cases),
            capture_output=True,
            text=True,
            check=False,
        )
        if rust_proc.returncode != 0:
            raise RuntimeError(
                f"Rust WASM runner failed ({rust_proc.returncode}): {rust_proc.stderr[:300]}"
            )
        rust_out = json.loads(rust_proc.stdout)

    mismatches: list[str] = []

    for c, vw, rw, ln in zip(cases["scalars"], verified_out["scalars"], rust_out["scalars"], lean_out["scalars"]):
        vw_res = str(vw.get("result")) if vw.get("ok") else None
        rw_res = str(rw.get("result")) if rw.get("ok") else None
        ln_res = str(ln.get("result")) if ln.get("ok") else None
        if not (vw.get("ok") and rw.get("ok") and ln.get("ok")) or not (vw_res == rw_res == ln_res):
            mismatches.append(
                f"scalar {c['name']} (fn_id={c['fn_id']}): lean_wasm={vw} rust_wasm={rw} lean={ln}"
            )

    for c, vw, rw, ln in zip(cases["wire_certs"], verified_out["wire_certs"], rust_out["wire_certs"], lean_out["wire_certs"]):
        if not (vw == rw == ln):
            mismatches.append(
                f"wire_cert {c['name']}: lean_wasm={vw} rust_wasm={rw} lean={ln}"
            )

    for c, vw, rw, ln in zip(cases["verdicts"], verified_out["verdicts"], rust_out["verdicts"], lean_out["verdicts"]):
        nv = _normalize_verdict(vw, include_edges=False)
        nr = _normalize_verdict(rw, include_edges=False)
        nl = _normalize_verdict(ln, include_edges=False)
        if not (nv == nr == nl):
            mismatches.append(
                f"verdict {c['name']}: lean_wasm={nv} rust_wasm={nr} lean={nl}"
            )
        if ln.get("ok"):
            if vw.get("derived_edges") != ln.get("derived_edges"):
                mismatches.append(
                    f"verdict {c['name']} derived_edges: lean_wasm={vw.get('derived_edges')} lean={ln.get('derived_edges')}"
                )
            if rw.get("python_wire_edges_match_wasm") is not True:
                mismatches.append(
                    f"verdict {c['name']} rust python_wire_edges_match_wasm={rw.get('python_wire_edges_match_wasm')}"
                )

    for c, vw, ln in zip(cases["cut_cases"], verified_out["cut_cases"], lean_out["cut_cases"]):
        norm_vw = {"ok": bool(vw.get("ok")), **({"cut": _normalize_cut(vw["cut"])} if vw.get("ok") else {})}
        norm_ln = {"ok": bool(ln.get("ok")), **({"cut": _normalize_cut(ln["cut"])} if ln.get("ok") else {})}
        if norm_vw != norm_ln:
            mismatches.append(f"cut_case {c['name']}: lean_wasm={norm_vw} lean={norm_ln}")

    for probe in verified_out.get("fail_closed_probes") or []:
        if probe.get("returned_zero") is not True:
            mismatches.append(f"fail_closed_probe {probe.get('name')} failed: {probe}")

    total_3way = len(cases["scalars"]) + len(cases["wire_certs"]) + len(cases["verdicts"])
    total_all = total_3way + len(cases["cut_cases"]) + len(verified_out.get("fail_closed_probes") or [])
    return {
        "ok": len(mismatches) == 0,
        "mismatches": mismatches,
        "scalars_count": len(cases["scalars"]),
        "wire_certs_count": len(cases["wire_certs"]),
        "verdicts_count": len(cases["verdicts"]),
        "cut_cases_count": len(cases["cut_cases"]),
        "fail_closed_probes_count": len(verified_out.get("fail_closed_probes") or []),
        "total_3way": total_3way,
        "total_all": total_all,
        "verified_wasm_sha256": hashlib.sha256(wasm_bytes).hexdigest(),
        "verified_wasm_bytes": len(wasm_bytes),
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="verify-verified-verdict-wasm",
        description="3-way bit-exact parity verification across Lean-WASM, Rust-WASM, and Lean VerdictKernel.",
    )
    parser.add_argument("--wasm", default=None, help="Explicit path to daoli_verified_verdict.wasm.")
    parser.add_argument("--rust-wasm", default=None, help="Explicit path to daoli_verdict_wasm.wasm.")
    parser.add_argument(
        "--emit-if-missing",
        action="store_true",
        help="Emit daoli_verified_verdict.wasm to a temp file if not yet materialized in wen/web/dist/.",
    )
    parser.add_argument("--no-manifest", action="store_true", help="Skip manifest SHA-256 check.")
    parser.add_argument("--json", action="store_true", dest="as_json", help="Emit JSON output.")
    args = parser.parse_args(argv)

    try:
        res = run_three_way_parity(
            verified_wasm_path=Path(args.wasm).resolve() if args.wasm else None,
            rust_wasm_path=Path(args.rust_wasm).resolve() if args.rust_wasm else None,
            emit_if_missing=bool(args.emit_if_missing),
            check_manifest=not bool(args.no_manifest),
        )
    except Exception as exc:
        if args.as_json:
            print(json.dumps({"ok": False, "error": str(exc)}, ensure_ascii=False))
        else:
            print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if args.as_json:
        print(json.dumps(res, ensure_ascii=False, indent=2))
    elif not res["ok"]:
        print(f"PARITY_FAILED: {len(res['mismatches'])} mismatches:", file=sys.stderr)
        for msg in res["mismatches"]:
            print(f"  - {msg}", file=sys.stderr)
        return 1
    else:
        print(
            f"THREE_WAY_PARITY_OK: {res['scalars_count']} scalars + "
            f"{res['wire_certs_count']} wire_certs + {res['verdicts_count']} verdicts "
            f"({res['total_3way']}/{res['total_3way']} 3-way bit-exact) + "
            f"{res['cut_cases_count']} cut_cases + {res['fail_closed_probes_count']} fail_closed_probes "
            f"({res['total_all']}/{res['total_all']} total; sha256={res['verified_wasm_sha256'][:16]}..., 0 imports, 0 floats)"
        )
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
