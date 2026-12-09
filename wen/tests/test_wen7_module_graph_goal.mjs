// WEN7 Stage 1A: Multi-module `引` goal-graph verification (`daoli-goal`) + reachable-cone pruning
// across `daoli_elab_wasm.wasm`, frozen `daoli_kernel_wasm.wasm`, and self-hosted `wen-kernel.wasm`.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23 (--no-maglev)');

const releaseDir = new URL('../target/wasm32-unknown-unknown/release/', import.meta.url);
const distDir = new URL('../web/dist/', import.meta.url);
const decoder = new TextDecoder('utf-8', { fatal: true });
const sha256 = (buf) => createHash('sha256').update(buf).digest('hex');

// 1. Verify frozen kernel, synced elab WASM, and self-hosted wen-kernel.wasm.
const kernelBytes = readFileSync(new URL('daoli_kernel_wasm.wasm', releaseDir));
assert.equal(kernelBytes.length, 178251, 'daoli_kernel_wasm.wasm byte length must stay frozen');
assert.equal(
  sha256(kernelBytes),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm SHA-256 must stay frozen',
);

const elabReleaseBytes = readFileSync(new URL('daoli_elab_wasm.wasm', releaseDir));
const elabDistBytes = readFileSync(new URL('daoli_elab_wasm.wasm', distDir));
assert.equal(sha256(elabReleaseBytes), sha256(elabDistBytes), 'web/dist/daoli_elab_wasm.wasm must match release');

const wenKernelBytes = readFileSync(new URL('wen-kernel.wasm', distDir));
assert.equal(wenKernelBytes.length, 194449, 'wen-kernel.wasm expected 194,449 B');

const kernelMod = new WebAssembly.Module(kernelBytes);
const elabMod = new WebAssembly.Module(elabReleaseBytes);
const wenKernelMod = new WebAssembly.Module(wenKernelBytes);
for (const [label, mod] of [
  ['daoli_kernel_wasm', kernelMod],
  ['daoli_elab_wasm', elabMod],
  ['wen-kernel', wenKernelMod],
]) {
  assert.equal(WebAssembly.Module.imports(mod).length, 0, `${label} must have 0 imports`);
}

function invokeRaw(mod, op, input = '') {
  const inst = new WebAssembly.Instance(mod).exports;
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function invokeJson(mod, op, payload) {
  const raw = typeof payload === 'string' || Buffer.isBuffer(payload)
    ? payload
    : JSON.stringify(payload);
  return JSON.parse(decoder.decode(invokeRaw(mod, op, raw)));
}

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function verifyOp1(mod, certBuf, goalBuf) {
  const frame = Buffer.concat([
    Buffer.alloc(16),
    u32le(certBuf.length),
    certBuf,
    u32le(goalBuf.length),
    goalBuf,
  ]);
  return invokeJson(mod, 1, frame);
}

// 2. Compile a 3-module `引` diamond (`base -> mid -> entry`, `base -> entry`)
//    with extra unused definitions/inductives/theorems in `base` and M5.3 proof tactics in `证`.
const diamondWithUnused = {
  base: `
序。
型 UnusedInd 曰 u_a、u_b、u_c。
定 unused_one : 数 曰 100。
定 unused_two : 数 曰 加 unused_one unused_one。
定 unused_bool : 然否 曰 然。
律 unused_smt : 加 2 3 同于 5 证 { 算 }。
定 shared_two : 数 曰 2。
`,
  mid: `
引 base;
定 mid_four : 数 曰 加 shared_two shared_two。
律 mid_chain (a b c : 数) : a = b → b = c → a = c 证 {
  引 hab hbc;
  得 h1 : a = b := hab;
  链 [ a = b := h1; _ = c := hbc ];
};
`,
  entry: `
引 base;
引 mid;
律 entry_cone_check : 加 shared_two shared_two 同于 mid_four 证 { 化 };
`,
};

const bloatedDiamond = {
  ...diamondWithUnused,
  entry: `
引 base;
引 mid;
定 keep_unused_1 : 数 曰 unused_two。
定 keep_unused_2 : 然否 曰 unused_bool。
定 keep_unused_3 : UnusedInd 曰 UnusedInd.u_a。
律 entry_cone_check :
  (unused_bool = unused_bool) →
  (unused_two = unused_two) →
  (UnusedInd.u_a = UnusedInd.u_a) →
  加 shared_two shared_two 同于 mid_four 证 {
    引 _ _ _;
    化;
  };
`,
};

const res = invokeJson(elabMod, 1, {
  entry: 'entry',
  modules: diamondWithUnused,
  export_lean4: true,
});
assert.equal(res.ok, true, `diamond elab failed: ${JSON.stringify(res)}`);
assert.equal(res.verdict, 'PROVED_VERIFIED');
assert.equal(res.goal_origin, 'daoli-goal', 'multi-module diamond must use independent daoli-goal');
assert.equal(res.root_eff?.stratum, 'S1');
assert.ok(
  Number.isInteger(res.total_decls) && Number.isInteger(res.cone_pruned_decls),
  'graph response must include total_decls and cone_pruned_decls',
);
assert.ok(
  res.cone_pruned_decls < res.total_decls,
  `cone pruning must strictly shrink decl count (${res.cone_pruned_decls} < ${res.total_decls})`,
);

const bloatedRes = invokeJson(elabMod, 1, {
  entry: 'entry',
  modules: bloatedDiamond,
  export_lean4: false,
});
assert.equal(bloatedRes.ok, true);
assert.equal(bloatedRes.goal_origin, 'daoli-goal');

const certBuf = Buffer.from(res.dcert);
const goalBuf = Buffer.from(res.goal_dcert);
const bloatedCertBuf = Buffer.from(bloatedRes.dcert);
const bloatedGoalBuf = Buffer.from(bloatedRes.goal_dcert);
assert.ok(
  certBuf.length < bloatedCertBuf.length,
  `pruned dcert (${certBuf.length} B) must be strictly smaller than bloated (${bloatedCertBuf.length} B)`,
);
assert.ok(
  goalBuf.length < bloatedGoalBuf.length,
  `pruned goal_dcert (${goalBuf.length} B) must be strictly smaller than bloated (${bloatedGoalBuf.length} B)`,
);

// 3. BOTH frozen `daoli_kernel_wasm.wasm` AND self-hosted `wen-kernel.wasm` verify `op 1` (`S1`)
//    and emit byte-identical `op 2` Lean 4 export.
const rustOp1 = verifyOp1(kernelMod, certBuf, goalBuf);
const wenOp1 = verifyOp1(wenKernelMod, certBuf, goalBuf);
assert.equal(rustOp1.ok, true, `frozen kernel op 1 failed: ${JSON.stringify(rustOp1)}`);
assert.equal(wenOp1.ok, true, `wen-kernel op 1 failed: ${JSON.stringify(wenOp1)}`);
assert.equal(rustOp1.stratum, 'S1');
assert.equal(wenOp1.stratum, 'S1');
assert.equal(rustOp1.root_id, wenOp1.root_id);
assert.equal(rustOp1.sha256, wenOp1.sha256);

const rustOp2 = invokeJson(kernelMod, 2, certBuf);
const wenOp2 = invokeJson(wenKernelMod, 2, certBuf);
assert.equal(rustOp2.ok, true, `frozen kernel op 2 failed: ${JSON.stringify(rustOp2)}`);
assert.equal(wenOp2.ok, true, `wen-kernel op 2 failed: ${JSON.stringify(wenOp2)}`);
assert.equal(rustOp2.lean4, wenOp2.lean4, 'op 2 Lean 4 export must be byte-identical across both kernels');
assert.ok(rustOp2.lean4.includes('#print axioms '), 'Lean 4 export must include #print axioms');
assert.ok(!/^\s*axiom\s+/m.test(rustOp2.lean4), 'Lean 4 export must introduce zero axioms');

// 4. Tampered `goal_dcert` (different goal conclusion for same `root_id`) triggers `E-CERT-ROOT-MISMATCH` in BOTH kernels.
const altGoalRes = invokeJson(elabMod, 1, {
  entry: 'entry',
  modules: {
    ...diamondWithUnused,
    entry: `
引 base;
引 mid;
律 entry_cone_check : shared_two 同于 shared_two 证 { 自反 };
`,
  },
  export_lean4: false,
});
assert.equal(altGoalRes.ok, true);
const tamperedGoal = Buffer.from(altGoalRes.goal_dcert);

const rustTamper = verifyOp1(kernelMod, certBuf, tamperedGoal);
const wenTamper = verifyOp1(wenKernelMod, certBuf, tamperedGoal);
assert.equal(rustTamper.ok, false);
assert.equal(wenTamper.ok, false);
assert.equal(rustTamper.code, 'E-CERT-ROOT-MISMATCH', JSON.stringify(rustTamper));
assert.equal(wenTamper.code, 'E-CERT-ROOT-MISMATCH', JSON.stringify(wenTamper));

console.log(
  `PASS test_wen7_module_graph_goal: goal_origin=${res.goal_origin}, decls=${res.total_decls}->${res.cone_pruned_decls}, dcert=${certBuf.length}B (<${bloatedCertBuf.length}B), goal=${goalBuf.length}B (<${bloatedGoalBuf.length}B), sha256=${rustOp1.sha256.slice(0, 12)}, dual-kernel op1+op2+tamper PASS`,
);
