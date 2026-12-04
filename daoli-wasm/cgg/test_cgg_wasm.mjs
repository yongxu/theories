import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const wasmPath = path.join(__dirname, 'target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm');
const wasmBytes = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(wasmBytes);

// Zero WASI / host imports invariant
const imports = WebAssembly.Module.imports(mod);
assert.equal(imports.length, 0, `Expected 0 WASM imports, got: ${JSON.stringify(imports)}`);

const inst = new WebAssembly.Instance(mod, {});
const { memory, daoli_alloc, daoli_reset, daoli_invoke } = inst.exports;
const encoder = new TextEncoder();
const decoder = new TextDecoder();

function callOp(op, payloadObj) {
  daoli_reset();
  const inputBytes = encoder.encode(JSON.stringify(payloadObj));
  const ptr = daoli_alloc(inputBytes.length);
  new Uint8Array(memory.buffer, ptr, inputBytes.length).set(inputBytes);
  const packed = daoli_invoke(op, ptr, inputBytes.length);
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  assert.ok(outLen > 0, `Empty output for op ${op}`);
  const outBytes = new Uint8Array(memory.buffer, outPtr, outLen);
  return JSON.parse(decoder.decode(outBytes));
}

// Op 1: Check + Tri-surface round-trip
const r1 = callOp(1, { surface: 'zh', source: '核(续(流, 类(形同)))' });
assert.equal(r1.ok, true);
assert.equal(r1.roundtrip_ok, true);
assert.equal(r1.report.loss.kind, 'coarsened');
assert.ok(r1.report.blindness_obligations.length > 0);

// Op 2: Surface translation
const r2 = callOp(2, { from: 'zh', to: 'math', source: '能生' });
assert.equal(r2.ok, true);
assert.equal(r2.output, 'Dom(生)');

// Op 3: Real daoli-kernel DCERT verification & Lean 4 export inside WASM
const r3 = callOp(3, { surface: 'zh', source: '物化(生)' });
assert.equal(r3.ok, true);
assert.ok(r3.dcert_len > 100);
assert.equal(r3.sha256.length, 64);
assert.ok(r3.lean4_source.includes('theorem reify_unfold_id'));

// Op 4: PRC2 AB/BA asymmetry
const r4a = callOp(4, { compound: '蜜蜂' });
const r4b = callOp(4, { compound: '蜂蜜' });
assert.equal(r4a.chosen_head, '蜂');
assert.equal(r4b.chosen_head, '蜜');

const r4_mig = callOp(4, { mode: 'migration_summary' });
assert.equal(r4_mig.schema, 'cgg-prc2-migration-v1');
assert.equal(r4_mig.upgrades.length, 9);

// Op 5: 5-stage recursive abstraction tower
const r5 = callOp(5, {
  surface: 'zh',
  stages: [
    '生',
    '物化(生)',
    '递升(律, 物化(生))',
    '物化(递升(律, 物化(生)))',
    '递升(演, 物化(递升(律, 物化(生))))',
  ],
});
assert.equal(r5.ok, true);
assert.deepEqual(r5.order_levels, [0, 1, 2, 3, 4]);

// Adversarial rejections inside WASM
const fw1 = callOp(1, { surface: 'zh', source: '永证[探, 10]' });
assert.equal(fw1.ok, false);
assert.equal(fw1.report.errors[0].code, 'E-CGG-FW1-ETERNAL');

const fw2 = callOp(1, { surface: 'zh', source: '若 律 则 愿[1, 仁]' });
assert.equal(fw2.ok, false);
assert.equal(fw2.report.errors[0].code, 'E-CGG-FW2-TAINT');

const diag = callOp(1, { surface: 'zh', source: '自全(系统)' });
assert.equal(diag.ok, false);
assert.equal(diag.report.errors[0].code, 'E-CGG-DIAGONAL-SELF');

console.log(`OK: daoli_cgg_wasm.wasm (${wasmBytes.length} bytes, 0 imports, all ops 1..5 passed)`);
