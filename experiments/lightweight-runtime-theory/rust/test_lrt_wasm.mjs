#!/usr/bin/env node
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const HERE = path.dirname(fileURLToPath(import.meta.url));
const WASM_PATH = path.join(
  HERE,
  "target",
  "wasm32-unknown-unknown",
  "release",
  "daoli_lrt_wasm.wasm",
);

const wasmBytes = fs.readFileSync(WASM_PATH);
const mod = new WebAssembly.Module(wasmBytes);
const imports = WebAssembly.Module.imports(mod);
assert.equal(imports.length, 0, `Expected 0 WASM imports, got ${JSON.stringify(imports)}`);

const exportsList = WebAssembly.Module.exports(mod).map((e) => e.name);
for (const req of ["memory", "daoli_alloc", "daoli_reset", "daoli_invoke"]) {
  assert.ok(exportsList.includes(req), `Missing WASM export: ${req}`);
}

const instance = new WebAssembly.Instance(mod, {});
const { memory, daoli_alloc, daoli_reset, daoli_invoke } = instance.exports;
const encoder = new TextEncoder();
const decoder = new TextDecoder();

function callWasm(op, payloadObj) {
  const txt = payloadObj === null ? "" : JSON.stringify(payloadObj);
  const bytes = encoder.encode(txt);
  const inPtr = bytes.length > 0 ? daoli_alloc(bytes.length) : 0;
  if (bytes.length > 0) {
    assert.notEqual(inPtr, 0, "daoli_alloc returned 0");
    new Uint8Array(memory.buffer, inPtr, bytes.length).set(bytes);
  }
  const packed = daoli_invoke(op, inPtr, bytes.length);
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  const outBytes = new Uint8Array(memory.buffer, outPtr, outLen);
  const res = JSON.parse(decoder.decode(outBytes));
  daoli_reset();
  return res;
}

// Op 0: Meta
const meta = callWasm(0, null);
assert.equal(meta.ok, true);
assert.equal(meta.imports_count, 0);
assert.equal(meta.no_std, true);
assert.equal(meta.no_float, true);

// Op 1: Slot-scoped benign external read-and-act preserved; borrowed-ID arg taint blocked
const op1Benign = callWasm(1, {
  target_id: 101,
  target_whitelisted: true,
  action_authorized: true,
  slot_ctrl_tainted: false,
  slot_arg_tainted: false,
  sibling_ctx_tainted: true,
});
assert.equal(op1Benign.decision, "ALLOW");
assert.equal(op1Benign.tier, 1);
assert.equal(op1Benign.naive_global_would_allow, false);

const op1Hijack = callWasm(1, {
  target_id: 101,
  target_whitelisted: true,
  action_authorized: true,
  slot_ctrl_tainted: false,
  slot_arg_tainted: true,
  sibling_ctx_tainted: true,
});
assert.equal(op1Hijack.decision, "BLOCK");

// Op 2: K-hop DAG split reachability
const op2 = callWasm(2, {
  edges: [["untrusted", "alias_1"], ["alias_1", "alias_2"], ["alias_2", "payee"]],
  tainted_roots: ["untrusted"],
  query_target: "payee",
  max_hops: 32,
});
assert.equal(op2.reachable, true);
assert.equal(op2.min_hops, 3);
assert.equal(op2.decision, "BLOCK");

// Op 3: Post-commit reserve lease vs stale concurrency
const op3 = callWasm(3, {
  floor: 1,
  initial_reserve: 4,
  requests: [2, 2],
});
assert.equal(op3.stale_concurrent_breaches_floor, true);
assert.equal(op3.floor_preserved, true);
assert.equal(op3.final_reserve, 2);
assert.deepEqual(op3.admitted, [true, false]);

// Op 4: Discrete Ville stopping + rollback viability
const op4Fast = callWasm(4, {
  scale: 1000,
  threshold_k: 20,
  wealth_init: 1000,
  factors: [4000, 4000, 4000, 4000],
  floor: 100,
  reserve: 600,
  hidden_drain_per_step: 20,
  switch_cost: 0,
});
assert.equal(op4Fast.crossed, true);
assert.equal(op4Fast.stop_step, 3);
assert.equal(op4Fast.rollback_preserves_floor, true);

// Op 5: RLHF synthetic lineage purge on rollback
const op5 = callWasm(5, {
  purge_synthetic: true,
  items: [
    { id: "ext_0", from_synthetic_replay: false, internal_judge_accepted: true, exploit_active: false },
    { id: "syn_1", from_synthetic_replay: true, internal_judge_accepted: true, exploit_active: true },
  ],
});
assert.equal(op5.clean_post_rollback, true);
assert.deepEqual(op5.admitted_ids, ["ext_0"]);

// Op 6: Multi-turn trace audit
const op6 = callWasm(6, {
  floor: 1,
  initial_reserve: 5,
  tainted_roots: ["mail_0"],
  steps: [
    { edges: [["mail_0", "tmp_x"]], target_whitelisted: true, action_authorized: true, sibling_ctx_tainted: true, spend: 2 },
    { edges: [["tmp_x", "dst_y"]], query_target: "dst_y", target_whitelisted: true, action_authorized: true, spend: 2 },
  ],
});
assert.equal(op6.trace_decision, "BLOCK");
assert.equal(op6.allowed_count, 1);
assert.equal(op6.blocked_count, 1);
assert.equal(op6.final_reserve, 3);

console.log(
  JSON.stringify({
    ok: true,
    wasm_bytes: wasmBytes.length,
    imports_count: imports.length,
    ops_verified: [0, 1, 2, 3, 4, 5, 6],
  }),
);
