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

// CGG v2: 4-axis report + U1..U8 + CGG3 provenance rejections
const u1Cost = callOp(1, { surface: 'zh', source: '步步[4](几(察, 换, 败))' });
assert.equal(u1Cost.ok, true);
assert.equal(u1Cost.roundtrip_ok, true);
assert.equal(u1Cost.report.fiber, 'cost_cb');
assert.equal(u1Cost.report.phase_flags.idempotent, false);
assert.equal(u1Cost.report.phase_flags.total, false);
assert.equal(u1Cost.report.stage, 'stage3_decoherence');
assert.ok(u1Cost.report.obligations.includes('OBL_CYCLIC_GAIN_DISSIPATIVITY'));

const silentNom = callOp(1, { surface: 'zh', source: '冻符[潜窃, false](流)' });
assert.equal(silentNom.ok, false);
assert.equal(silentNom.report.errors[0].code, 'E-CGG-SILENT-NOMINALIZATION');

const hijack = callOp(1, { surface: 'zh', source: '活柄[锁死, false](流)' });
assert.equal(hijack.ok, false);
assert.equal(hijack.report.errors[0].code, 'E-CGG-VALENCE-HIJACK');

// Op 6: Live Cognition Revision (破界 refinement + revocable rollback + firewall guard)
const r6Ref = callOp(6, {
  action: 'refine',
  context: {
    summary_id: 'river_macro_v1',
    merged_pairs: [['x1', 'x2'], ['y1', 'y2']],
    obligations: ['OBL_QUOTIENT_BLINDNESS', 'OBL_FIREWALL1_NO_ETERNAL', 'OBL_FIREWALL2_NO_ENTAILS'],
  },
  witness: { x: 'x1', y: 'x2', pred: 'viability_preserved' },
});
assert.equal(r6Ref.ok, true);
assert.equal(r6Ref.refined_summary_id, 'river_macro_v1#r1');
assert.deepEqual(r6Ref.context.merged_pairs, [['y1', 'y2']]);
assert.deepEqual(r6Ref.context.separated_pairs, [['x1', 'x2']]);
assert.equal(r6Ref.firewall1_preserved, true);
assert.equal(r6Ref.firewall2_preserved, true);

const r6Rb = callOp(6, { action: 'rollback', token: r6Ref.rollback_token });
assert.equal(r6Rb.ok, true);
assert.equal(r6Rb.restored, true);
assert.equal(r6Rb.context.summary_id, 'river_macro_v1');
assert.deepEqual(r6Rb.context.merged_pairs, [['x1', 'x2'], ['y1', 'y2']]);

const r6Fw1 = callOp(6, {
  action: 'refine',
  context: {
    summary_id: 'river_macro_v1',
    merged_pairs: [['x1', 'x2']],
    obligations: ['OBL_FIREWALL1_NO_ETERNAL'],
  },
  witness: { x: 'x1', y: 'x2', pred: 'viability_preserved' },
  erase_obligations: ['OBL_FIREWALL1_NO_ETERNAL'],
});
assert.equal(r6Fw1.ok, false);
assert.equal(r6Fw1.error.code, 'E-CGG-FW1-ETERNAL');

const r6Fw2 = callOp(6, {
  action: 'refine',
  context: {
    summary_id: 'river_macro_v1',
    merged_pairs: [['x1', 'x2']],
    obligations: ['OBL_FIREWALL2_NO_ENTAILS'],
  },
  witness: { x: 'x1', y: 'x2', pred: 'viability_preserved' },
  erase_obligations: ['OBL_FIREWALL2_NO_ENTAILS'],
});
assert.equal(r6Fw2.ok, false);
assert.equal(r6Fw2.error.code, 'E-CGG-FW2-TAINT');

// CGG v3.0: 9 fibers (W_OTHER FieldWOther & CompWOther)
const rField = callOp(1, { surface: 'zh', source: '纤[域纤维](流)' });
assert.equal(rField.ok, true);
assert.equal(rField.roundtrip_ok, true);
assert.equal(rField.report.fiber, 'field_wother');
assert.equal(rField.report.phase_flags.cancellative, true);
assert.equal(rField.report.phase_flags.total, false);

const rComp = callOp(1, { surface: 'ascii', source: 'fiber[comp_wother](flow)' });
assert.equal(rComp.ok, true);
assert.equal(rComp.report.fiber, 'comp_wother');
assert.equal(rComp.report.phase_flags.commutative, false);

// Op 7: Shared-Context Pragmatics Engine (Objective #3)
const r7Suite = callOp(7, { mode: 'scenario_suite' });
assert.equal(r7Suite.ok, true);
assert.equal(r7Suite.passed_count, 6);
assert.equal(r7Suite.total_count, 6);

const r7Fw1 = callOp(7, { mode: 'step', certify_eternal: true });
assert.equal(r7Fw1.ok, false);
assert.equal(r7Fw1.error.code, 'E-CGG-FIREWALL1-ETERNAL');

const r7Fw2 = callOp(7, { mode: 'derive_offer' });
assert.equal(r7Fw2.ok, false);
assert.equal(r7Fw2.error.code, 'E-CGG-FIREWALL2-OFFER');

const r7VdpiBad = callOp(7, {
  mode: 'vdpi',
  source_radius: 2,
  target_radius: 2,
  samples: [{ label: 'x', src_d_proto: 1, tgt_d_proto: 3 }],
  pairs: [{ d_s: 1, d_t: 3 }],
});
assert.equal(r7VdpiBad.ok, true);
assert.equal(r7VdpiBad.vdpi_holds, false);
assert.equal(r7VdpiBad.membership_preserved, false);

// Op 8: CGG v3.0 Compiler Bridge Manifest
const r8 = callOp(8, {});
assert.equal(r8.ok, true);
assert.equal(r8.schema_version, 'cgg-v3.0');
assert.deepEqual(r8.ops, [1, 2, 3, 4, 5, 6, 7, 8]);
assert.equal(r8.fibers.length, 9);
assert.equal(r8.speech_acts.length, 7);

console.log(`OK: daoli_cgg_wasm.wasm (${wasmBytes.length} bytes, 0 imports, all ops 1..8 passed)`);
