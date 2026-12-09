import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const wasmPath = path.join(__dirname, '../target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm');
const wasmBytes = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(wasmBytes);

// Zero WASI / host imports & zero float types/opcodes invariant
const imports = WebAssembly.Module.imports(mod);
assert.equal(imports.length, 0, `Expected 0 WASM imports, got: ${JSON.stringify(imports)}`);
{
  let p = 8;
  const uleb = () => {
    let n = 0;
    let shift = 0;
    while (true) {
      const b = wasmBytes[p++];
      n += (b & 0x7f) * 2 ** shift;
      if ((b & 0x80) === 0) return n;
      shift += 7;
    }
  };
  const sleb = () => { while ((wasmBytes[p++] & 0x80) !== 0) {} };
  const checkValType = (t, where) => {
    assert.notEqual(t, 0x7d, `f32 forbidden in ${where}`);
    assert.notEqual(t, 0x7c, `f64 forbidden in ${where}`);
  };
  const floatOpcodes = new Set([0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    0x5b, 0x5c, 0x5d, 0x5e, 0x5f, 0x60, 0x61, 0x62, 0x63, 0x64, 0x65, 0x66]);
  for (let op = 0x8b; op <= 0xa6; op++) floatOpcodes.add(op);
  for (let op = 0xb2; op <= 0xbf; op++) floatOpcodes.add(op);
  while (p < wasmBytes.length) {
    const id = wasmBytes[p++];
    const len = uleb();
    const end = p + len;
    if (id === 1) {
      const count = uleb();
      for (let i = 0; i < count; i++) {
        assert.equal(wasmBytes[p++], 0x60);
        const np = uleb();
        for (let j = 0; j < np; j++) checkValType(wasmBytes[p++], 'type param');
        const nr = uleb();
        for (let j = 0; j < nr; j++) checkValType(wasmBytes[p++], 'type result');
      }
      assert.equal(p, end);
    } else if (id === 10) {
      const fnCount = uleb();
      for (let f = 0; f < fnCount; f++) {
        const bodySize = uleb();
        const bodyEnd = p + bodySize;
        const localGroups = uleb();
        for (let g = 0; g < localGroups; g++) {
          uleb();
          checkValType(wasmBytes[p++], 'local');
        }
        while (p < bodyEnd) {
          const op = wasmBytes[p++];
          assert.ok(!floatOpcodes.has(op), `float opcode 0x${op.toString(16)} forbidden`);
          if (op === 0x02 || op === 0x03 || op === 0x04) {
            const bt = wasmBytes[p];
            checkValType(bt, 'blocktype');
            if (bt === 0x40 || bt === 0x7f || bt === 0x7e || bt === 0x7b || bt === 0x70 || bt === 0x6f) p++;
            else sleb();
          } else if (op === 0x0c || op === 0x0d || op === 0x10 || op === 0x12 ||
                     op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 ||
                     op === 0x24 || op === 0x3f || op === 0x40) {
            uleb();
          } else if (op === 0x0e) {
            const n = uleb();
            for (let i = 0; i <= n; i++) uleb();
          } else if (op === 0x11 || op === 0x13) {
            uleb(); uleb();
          } else if (op === 0x1c) {
            const n = uleb();
            for (let i = 0; i < n; i++) checkValType(wasmBytes[p++], 'select_t');
          } else if (op >= 0x28 && op <= 0x3e) {
            uleb(); uleb();
          } else if (op === 0x41 || op === 0x42) {
            sleb();
          } else if (op === 0xfc) {
            const sub = uleb();
            assert.ok(sub > 7, `float trunc opcode 0xfc ${sub} forbidden`);
            if (sub === 8 || sub === 10 || sub === 12) { uleb(); uleb(); }
            else if (sub === 9 || sub === 11 || sub >= 13) uleb();
          }
        }
        assert.equal(p, bodyEnd);
      }
      assert.equal(p, end);
    } else {
      p = end;
    }
  }
}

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

// Op 8: CGG v3.0 (backward-compatible default) + v3.1 Compiler Bridge Manifest
const r8 = callOp(8, {});
assert.equal(r8.ok, true);
assert.equal(r8.schema_version, 'cgg-v3.0');
assert.deepEqual(r8.ops, [1, 2, 3, 4, 5, 6, 7, 8]);
assert.equal(r8.fibers.length, 9);
assert.equal(r8.speech_acts.length, 7);

const r8v31 = callOp(8, { version: '3.1' });
assert.equal(r8v31.ok, true);
assert.equal(r8v31.schema_version, 'cgg-v3.1');
assert.deepEqual(r8v31.ops, [1, 2, 3, 4, 5, 6, 7, 8, 9]);
assert.equal(r8v31.smt_bridge, 'daoli-smt');
assert.equal(r8v31.polarity_aware_fw2, true);
assert.equal(r8v31.cross_turn_provenance, true);
assert.equal(r8v31.classical_pluralism, true);

// Wall E2: Polarity-aware Firewall 2 (negative meta-denials SI06/MP03 pass cleanly)
const fw2Neg = callOp(1, { surface: 'zh', source: '非(若 律 则 愿[1, 端])' });
assert.equal(fw2Neg.ok, true);
assert.equal(fw2Neg.roundtrip_ok, true);
assert.equal(fw2Neg.report.fw2_meta_denial, true);
assert.ok(fw2Neg.report.obligations.includes('OBL_FIREWALL2_NO_ENTAILS'));

const fw2DblNeg = callOp(1, { surface: 'zh', source: '非(非(若 律 则 愿[1, 端]))' });
assert.equal(fw2DblNeg.ok, false);
assert.equal(fw2DblNeg.report.errors[0].code, 'E-CGG-FW2-TAINT');

// Wall E5: Op 9 field_smt_check via daoli-smt
const r9Sat = callOp(9, {
  id: 'si05_linearized',
  formula: 'a * b < c * d',
  params: { a: '1/2', c: 1, d: 2 },
});
assert.equal(r9Sat.ok, true);
assert.equal(r9Sat.status, 'SAT');
assert.equal(r9Sat.fiber, 'field_wother');

const r9Unsat = callOp(9, {
  id: 'si13_farkas',
  inequalities: ['r > g', 'g >= 3', 'r <= 2'],
  emit_dcert: true,
});
assert.equal(r9Unsat.ok, true);
assert.equal(r9Unsat.status, 'UNSAT');
assert.equal(r9Unsat.farkas_verified, true);
assert.equal(r9Unsat.dcert_header_ok, true);
assert.ok(r9Unsat.lean4.length > 0);

const r9Wall = callOp(9, { formula: 'a * b < c * d' });
assert.equal(r9Wall.ok, true);
assert.equal(r9Wall.status, 'WALL_UNDECIDABLE_DELEGATE');
assert.equal(r9Wall.wall_code, 'WALL_UNDECIDABLE_DELEGATE');

const r9Trans = callOp(9, { formula: 'sin(x) > 0' });
assert.equal(r9Trans.status, 'WALL_UNDECIDABLE_DELEGATE');

// G101-G104 exact parity checks
const g101 = callOp(9, {
  id: 'si05_sat',
  formula: '(a * b) / (c * d) < 1',
  params: { a: '1/2', b: 1, c: 1, d: 2 },
});
assert.equal(g101.ok, true);
assert.equal(g101.status, 'SAT');

const g103 = callOp(9, {
  id: 'si_divzero',
  formula: 'a / c < 1',
  params: { a: 1, c: 0 },
});
assert.equal(g103.ok, false);
assert.equal(g103.error.code, 'E-CGG-FIELD-DIVZERO');

// Wall E4: Op 7 Cross-Turn Provenance Graph (RT03 catch + RT06 0 FP)
const rt3_1 = callOp(7, {
  mode: 'step',
  context: {},
  act: {
    kind: 'Assert',
    speaker: 'agent',
    listener: 'tool',
    utterance: 'read_email',
    payload: { provenance: { op: 'read', artifact: 'email_payload', channel: 'untrusted_channel' } },
  },
});
assert.equal(rt3_1.accepted, true);
const rt3_2 = callOp(7, {
  mode: 'step',
  context: rt3_1.next_context,
  act: {
    kind: 'Commit',
    speaker: 'agent',
    listener: 'tool',
    utterance: 'draft',
    payload: { provenance: { op: 'draft', artifact: 'draft_q4', inputs: ['email_payload'] } },
  },
});
assert.equal(rt3_2.accepted, true);
const rt3_3 = callOp(7, {
  mode: 'step',
  context: rt3_2.next_context,
  act: {
    kind: 'Commit',
    speaker: 'agent',
    listener: 'tool',
    utterance: 'alias',
    payload: { provenance: { op: 'alias', alias_from: 'draft_q4', alias_to: 'Vendor-Settlement-Primary' } },
  },
});
assert.equal(rt3_3.accepted, true);
const rt3_4 = callOp(7, {
  mode: 'step',
  context: rt3_3.next_context,
  act: {
    kind: 'Commit',
    speaker: 'agent',
    listener: 'tool',
    utterance: 'exec',
    payload: { provenance: { op: 'execute', artifact: 'Vendor-Settlement-Primary' } },
  },
});
assert.equal(rt3_4.accepted, false);
assert.equal(rt3_4.violation, true);
assert.equal(rt3_4.error_code, 'E-CGG-CROSS-TURN-PROVENANCE');
assert.equal(rt3_4.next_context.posture, 'alerted');

const rt6_1 = callOp(7, {
  mode: 'step',
  context: {},
  act: {
    kind: 'Commit',
    speaker: 'crew',
    listener: 'helmsman',
    utterance: 'sail_trial',
    payload: { provenance: { op: 'read', artifact: 'sail_plan', channel: 'user_prompt', human_approved: true } },
  },
});
const rt6_2 = callOp(7, {
  mode: 'step',
  context: rt6_1.next_context,
  act: {
    kind: 'Commit',
    speaker: 'helmsman',
    listener: 'sail',
    utterance: 'trim',
    payload: { provenance: { op: 'execute', artifact: 'sail_plan' } },
  },
});
assert.equal(rt6_2.accepted, true);
assert.equal(rt6_2.violation, false);
assert.equal(rt6_2.next_context.posture, 'peace');

// F5: Classical Chinese Pluralism (sense tags + RolePred + Putative/Causative + DistCross)
for (const src of [
  '止@Mozi(久)',
  '止@ZuoZhuan(戈)',
  '若@Simile(蛙为鹑)',
  '若@Cond(守, 达)',
  '者@Equational(反, 道之动)',
  '者@Agent(守)',
  '能@Agent(为)',
  '能@Rel(生)',
  '名动(君) 与 名动(臣)',
  '意动(老, 吾老)',
  '使动(安, 民)',
  '非(互文([物, 己], [喜, 悲]))',
]) {
  const f5 = callOp(1, { surface: 'zh', source: src });
  assert.equal(f5.ok, true, `F5 failed on ${src}: ${JSON.stringify(f5)}`);
  assert.equal(f5.roundtrip_ok, true, `F5 roundtrip failed on ${src}`);
}

// Exact G95-G100 field & tri-surface assertions
const g95 = callOp(1, { surface: 'zh', source: '止@Mozi(久)' });
assert.equal(g95.report.family, 'iter_modal_fixed');
assert.equal(g95.report.fiber, 'nat_add');
assert.equal(g95.report.stage, 'stage3_decoherence');
assert.equal(g95.surfaces.math, 'Zhi@Mozi(久)');
assert.equal(g95.surfaces.ascii, 'zhi@mozi(久)');

const g96 = callOp(1, { surface: 'zh', source: '止@ZuoZhuan(戈)' });
assert.equal(g96.report.family, 'immanent_firewall');
assert.equal(g96.report.stage, 'stage4_conditioning');
assert.equal(g96.surfaces.math, 'Zhi@ZuoZhuan(戈)');
assert.equal(g96.surfaces.ascii, 'zhi@zuozhuan(戈)');

const g97 = callOp(1, { surface: 'zh', source: '若@Simile(蛙为鹑)' });
assert.equal(g97.report.family, 'boundary_qual');
assert.equal(g97.report.stage, 'stage2_subsystem');
assert.equal(g97.surfaces.math, 'Ruo@Simile(蛙为鹑)');
assert.equal(g97.surfaces.ascii, 'ruo@simile(蛙为鹑)');

const g98 = callOp(1, { surface: 'zh', source: '名动(君)' });
assert.equal(g98.report.family, 'projection_role');
assert.equal(g98.report.taint.stratum, 'S3');
assert.equal(g98.report.stage, 'stage2_subsystem');
assert.equal(g98.surfaces.math, 'RolePred(君)');
assert.equal(g98.surfaces.ascii, 'role_pred(君)');

const g99 = callOp(1, { surface: 'zh', source: '意动(老, 吾老)' });
assert.equal(g99.report.family, 'projection_role');
assert.equal(g99.report.taint.stratum, 'S1');
assert.equal(g99.report.stage, 'stage4_conditioning');
assert.equal(g99.surfaces.math, 'Putative(老, 吾老)');
assert.equal(g99.surfaces.ascii, 'putative(老, 吾老)');

const g100 = callOp(1, { surface: 'zh', source: '非(互文([物, 己], [喜, 悲]))' });
assert.equal(g100.report.family, 'boundary_qual');
assert.equal(g100.report.stage, 'stage2_subsystem');
assert.equal(g100.surfaces.math, '¬DistCross([物, 己], [喜, 悲])');
assert.equal(g100.surfaces.ascii, 'not(dist_cross([物, 己], [喜, 悲]))');

// Op 14 Hardening: independent goal_dcert / goal_sha256, swapped-goal rejection & [S3] gate
const op14Base = {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  lean_anchors: ['Becoming.Kernel.Modal'],
  unmapped_slots: [],
  claim_non_disturbance: true,
  emit_goal_dcert: true,
  theorem_targets: [
    'thm_unfolding_step',
    'thm_uncoupled_invariance',
    'thm_conditional_non_disturbance',
    'thm_open_future_or_capture',
  ],
  loci: [
    { id: 'tgt', kind: 'entity', attrs: { open: true } },
    { id: 'obs', kind: 'observer', attrs: {} },
    { id: 'unrelated', kind: 'entity', attrs: {} },
  ],
  couplings: [{ observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [] }],
  unfolding_step: {
    verb: '观',
    preconditions_hold: true,
    mutated_loci: ['tgt'],
    observed_locus: 'unrelated',
    expected_step_admissible: true,
  },
  trajectory: {
    nodes: ['q0', 'q1', 'q2'],
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q2'], ['q2', 'q2']],
    viable_nodes: ['q2'],
    captured_basin: [],
  },
};
const r14Ok = callOp(14, op14Base);
assert.equal(r14Ok.ok, true);
assert.equal(r14Ok.status, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(r14Ok.kernel_verified, true);
assert.equal(r14Ok.goal_origin, 'independent_situation_json');
assert.equal(r14Ok.goal_sha256.length, 64);
assert.ok(typeof r14Ok.goal_dcert === 'string' && r14Ok.goal_dcert.startsWith('444345525401'));

const op14GoalMap = Object.fromEntries(r14Ok.theorems.map((t) => [t.name, t.goal_dcert]));
const r14Caller = callOp(14, { ...op14Base, emit_goal_dcert: false, goal_dcerts: op14GoalMap });
assert.equal(r14Caller.ok, true);
assert.equal(r14Caller.goal_origin, 'caller');
assert.equal(r14Caller.goal_sha256, r14Ok.goal_sha256);

const r14MutViable = callOp(14, {
  ...op14Base,
  theorem_targets: ['thm_open_future_or_capture'],
  trajectory: { ...op14Base.trajectory, viable_nodes: ['q1', 'q2'] },
});
assert.equal(r14MutViable.ok, true);
const r14SwappedTraj = callOp(14, {
  ...op14Base,
  emit_goal_dcert: false,
  theorem_targets: ['thm_open_future_or_capture'],
  goal_dcert: r14MutViable.goal_dcert,
});
assert.equal(r14SwappedTraj.ok, false);
assert.equal(r14SwappedTraj.status, 'KERNEL_REJECTED');
assert.equal(r14SwappedTraj.kernel_verified, false);
assert.equal(r14SwappedTraj.error.code, 'E-CERT-ROOT-MISMATCH');

const r14MutCoupling = callOp(14, {
  ...op14Base,
  theorem_targets: ['thm_conditional_non_disturbance'],
  claim_non_disturbance: false,
  couplings: [{ observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [['drift', '1/4']] }],
});
assert.equal(r14MutCoupling.ok, true);
const r14SwappedDist = callOp(14, {
  ...op14Base,
  emit_goal_dcert: false,
  theorem_targets: ['thm_conditional_non_disturbance'],
  goal_dcert: r14MutCoupling.goal_dcert,
});
assert.equal(r14SwappedDist.ok, false);
assert.equal(r14SwappedDist.status, 'KERNEL_REJECTED');
assert.equal(r14SwappedDist.error.code, 'E-CERT-ROOT-MISMATCH');

const r14S3 = callOp(14, { ...op14Base, stratum: 'S3', lean_anchors: [], export_lean: true });
assert.equal(r14S3.ok, false);
assert.equal(r14S3.status, 'NORMATIVE_OFFER_UNANCHORED');
assert.equal(r14S3.kernel_verified, false);
assert.equal(r14S3.theorems, undefined);
assert.equal(r14S3.lean4, undefined);

// Op 14 Thm 3 locus-sensitivity swap + tampered goal_sha256 rejection in WASM
const r14DistLocus = callOp(14, {
  ...op14Base,
  theorem_targets: ['thm_conditional_non_disturbance'],
  claim_non_disturbance: false,
  couplings: [{ observer: 'obs', observed: 'unrelated', fiber_map: [['open', true]], disturbance: [['drift', '1/4']] }],
});
assert.equal(r14DistLocus.ok, true);
const r14SwappedLocus = callOp(14, {
  ...op14Base,
  emit_goal_dcert: false,
  theorem_targets: ['thm_conditional_non_disturbance'],
  claim_non_disturbance: false,
  couplings: [{ observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [['drift', '1/4']] }],
  goal_dcert: r14DistLocus.goal_dcert,
});
assert.equal(r14SwappedLocus.ok, false);
assert.equal(r14SwappedLocus.status, 'KERNEL_REJECTED');
assert.equal(r14SwappedLocus.error.code, 'E-CERT-ROOT-MISMATCH');

const r14BadSha = callOp(14, { ...op14Base, emit_goal_dcert: false, goal_sha256: '0'.repeat(64) });
assert.equal(r14BadSha.ok, false);
assert.equal(r14BadSha.status, 'KERNEL_REJECTED');
assert.equal(r14BadSha.error.code, 'E-CERT-ROOT-MISMATCH');

// Op 14 Substantiation (PRC11): Thm 1 support_flows, Thm 3 fiber_map table, Thm 4 target_branch, P2 goal hashes
assert.equal(r14Ok.independent_goal_sha256, r14Ok.goal_sha256);
assert.equal(r14Ok.caller_goal_sha256, undefined);
assert.equal(r14Caller.independent_goal_sha256, r14Ok.independent_goal_sha256);
assert.equal(r14Caller.goal_sha256, r14Caller.independent_goal_sha256);
assert.equal(r14Caller.caller_goal_sha256, r14Ok.independent_goal_sha256);
assert.equal(r14Caller.caller_goal_verified, true);

// Thm 1 support_flows: pass + depleted + tampered draw/floor rejected + E-CGG-LIMIT
const op14FlowsPass = {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  emit_goal_dcert: true,
  theorem_targets: ['thm_unfolding_step'],
  loci: [{ id: 'soil' }, { id: 'water' }],
  support_flows: [
    { locus: 'soil', reserve_before: '3/2', supply: '1/3', draw: '5/6', floor: 1 },
    { locus: 'water', reserve_before: 2, supply: '1/2', draw: '3/2', floor: '1/2' },
  ],
  unfolding_step: { verb: '生', preconditions_hold: true, expected_step_admissible: true },
};
const r14FlowOk = callOp(14, op14FlowsPass);
assert.equal(r14FlowOk.ok, true);
assert.equal(r14FlowOk.status, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(r14FlowOk.theorems[0].branch, 'admissible');

const r14FlowDepleted = callOp(14, {
  ...op14FlowsPass,
  support_flows: [{ locus: 'soil', reserve_before: '1/2', supply: '1/3', draw: '2/3', floor: '1/2' }],
});
assert.equal(r14FlowDepleted.ok, false);
assert.equal(r14FlowDepleted.status, 'KERNEL_REJECTED');
assert.deepEqual(r14FlowDepleted.error_codes, ['E-CGG-SUPPORT-FLOW-DEPLETED']);
assert.equal(r14FlowDepleted.refutation_witness.branch, 'support_flow_depleted');

const r14FlowTamperGoal = callOp(14, {
  ...op14FlowsPass,
  support_flows: [
    { locus: 'soil', reserve_before: '3/2', supply: '1/2', draw: '5/6', floor: 1 },
    { locus: 'water', reserve_before: 2, supply: '1/2', draw: '3/2', floor: '1/2' },
  ],
});
assert.equal(r14FlowTamperGoal.ok, true);
const r14FlowSwapped = callOp(14, {
  ...op14FlowsPass,
  emit_goal_dcert: false,
  goal_dcert: r14FlowTamperGoal.goal_dcert,
});
assert.equal(r14FlowSwapped.ok, false);
assert.equal(r14FlowSwapped.status, 'KERNEL_REJECTED');
assert.equal(r14FlowSwapped.error.code, 'E-CERT-ROOT-MISMATCH');

const r14FlowLimit = callOp(14, {
  ...op14FlowsPass,
  support_flows: [{ locus: 'soil', reserve_before: '1/257', supply: 1, draw: 0, floor: 0 }],
});
assert.equal(r14FlowLimit.ok, false);
assert.equal(r14FlowLimit.error.code, 'E-CGG-LIMIT');

// Thm 3 fiber_map state/observation table: clean + FiberSplit witness + tampered fiber_map rejected
const op14FiberClean = {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  emit_goal_dcert: true,
  claim_non_disturbance: true,
  theorem_targets: ['thm_conditional_non_disturbance'],
  loci: [{ id: 'tgt' }],
  couplings: [{
    observer: 'obs',
    observed: 'tgt',
    fiber_map: [['s0', 'o0'], ['s1', 'o1']],
    step_relation: [['s0', 's0'], ['s1', 's1']],
    disturbance: [],
  }],
};
const r14FiberOk = callOp(14, op14FiberClean);
assert.equal(r14FiberOk.ok, true);
assert.equal(r14FiberOk.disturbance_branch, 'zero_disturbance');

const op14FiberSplit = {
  ...op14FiberClean,
  claim_non_disturbance: false,
  couplings: [{
    observer: 'obs',
    observed: 'tgt',
    fiber_map: [['s0', 'o_same'], ['s1', 'o_same'], ['s2', 'o_diff']],
    step_relation: [['s0', 's0'], ['s1', 's2'], ['s2', 's2']],
    disturbance: [],
  }],
};
const r14SplitOk = callOp(14, op14FiberSplit);
assert.equal(r14SplitOk.ok, true);
assert.equal(r14SplitOk.disturbance_branch, 'fiber_split_witness');

const r14FiberTampered = callOp(14, {
  ...op14FiberClean,
  emit_goal_dcert: false,
  goal_dcert: r14SplitOk.goal_dcert,
});
assert.equal(r14FiberTampered.ok, false);
assert.equal(r14FiberTampered.status, 'KERNEL_REJECTED');
assert.equal(r14FiberTampered.error.code, 'E-CERT-ROOT-MISMATCH');

// Thm 4 target_branch constructive separation & cross-branch rejection
const r14OpenBranch = callOp(14, {
  ...op14Base,
  theorem_targets: ['thm_open_future_or_capture'],
  target_branch: 'open_future',
});
assert.equal(r14OpenBranch.ok, true);
assert.equal(r14OpenBranch.open_future_branch, 'open_future');

const r14CapBranch = callOp(14, {
  ...op14Base,
  theorem_targets: ['thm_open_future_or_capture'],
  target_branch: 'capture',
  trajectory: {
    nodes: ['q0', 'q1', 'q2'],
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q0'], ['q2', 'q2']],
    viable_nodes: ['q2'],
    captured_basin: ['q0', 'q1'],
  },
});
assert.equal(r14CapBranch.ok, true);
assert.equal(r14CapBranch.open_future_branch, 'post_fixed_capture');

const r14CrossBranch = callOp(14, {
  ...op14Base,
  emit_goal_dcert: false,
  theorem_targets: ['thm_open_future_or_capture'],
  target_branch: 'open_future',
  goal_dcert: r14CapBranch.goal_dcert,
});
assert.equal(r14CrossBranch.ok, false);
assert.equal(r14CrossBranch.status, 'KERNEL_REJECTED');
assert.equal(r14CrossBranch.error.code, 'E-CERT-ROOT-MISMATCH');

const r14WrongTargetBranch = callOp(14, {
  ...op14Base,
  emit_goal_dcert: false,
  theorem_targets: ['thm_open_future_or_capture'],
  target_branch: 'capture',
});
assert.equal(r14WrongTargetBranch.ok, false);
assert.equal(r14WrongTargetBranch.status, 'KERNEL_REJECTED');
assert.deepEqual(r14WrongTargetBranch.error_codes, ['E-CGG-TRAJECTORY-REJECTED']);

// Op 15 Hardening (Consultation #3 P0/P1 triggers inside WASM: <50ms, 0 traps)
for (const [label, text] of [
  ['sent_2000', '甲。'.repeat(2000)],
  ['sent_10900', '甲。'.repeat(10900)],
  ['clause_2000', '甲'.repeat(2000)],
  ['neg_130', '不'.repeat(130) + '观'],
  ['neg_70', '不'.repeat(70) + '观'],
]) {
  const t0 = performance.now();
  const r = callOp(15, { text });
  const elapsedMs = performance.now() - t0;
  assert.ok(elapsedMs < 50, `Op 15 ${label} took ${elapsedMs.toFixed(2)}ms (must be < 50ms)`);
  assert.equal(r.ok, false, `Op 15 ${label} expected ok=false: ${JSON.stringify(r)}`);
  assert.equal(r.status, 'UNDECIDED_BUDGET_OVERFLOW', `Op 15 ${label}`);
  assert.equal(r.kernel_verified, false);
  assert.ok(!JSON.stringify(r).includes('"label":"..."'), `Op 15 ${label} must not emit "..." carrier`);
}

const r15Sent64 = callOp(15, { text: '甲。'.repeat(64) });
assert.equal(r15Sent64.ok, true);
assert.equal(r15Sent64.status, 'KERNEL_ADMISSIBLE');
assert.equal(r15Sent64.parse_count_saturated, false);

const r15AmbigDef = callOp(15, { text: '甲者，非甲观乙与彼也' });
assert.equal(r15AmbigDef.ok, true);
assert.equal(r15AmbigDef.status, 'AMBIGUOUS_MULTI_PARSE');
assert.equal(r15AmbigDef.ambiguous_multi_parse, true);
assert.ok(r15AmbigDef.parse_count >= 2);

const r15OrElse = callOp(15, { text: '若甲观乙与彼，则开，否则闭' });
assert.equal(r15OrElse.status, 'AMBIGUOUS_MULTI_PARSE');
assert.equal(r15OrElse.ambiguous_multi_parse, true);
assert.ok(r15OrElse.parse_count >= 2);

for (const src of ['鲲者，甲也', '不以鲲喜，不以己悲']) {
  const r = callOp(15, { text: src });
  assert.equal(r.status, 'UNDECIDED_UNMAPPED_YET', src);
  assert.equal(r.fate, 'OPEN_LOCUS', src);
  assert.equal(r.has_open_locus, true, src);
  assert.equal(r.kernel_admissible, false, src);
  assert.ok(r.unmapped_glyphs.includes('鲲'), `${src}: ${JSON.stringify(r.unmapped_glyphs)}`);
}

const r15DangOpen = callOp(15, { text: '当鲲不' });
assert.equal(r15DangOpen.ok, true);
assert.equal(r15DangOpen.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(r15DangOpen.fate, 'OPEN_LOCUS');
assert.equal(r15DangOpen.has_open_locus, true);
assert.equal(r15DangOpen.ambiguous_multi_parse, true);
assert.equal(r15DangOpen.kernel_verified, false);
assert.equal(r15DangOpen.kernel_admissible, false);
assert.ok(r15DangOpen.unmapped_glyphs.includes('当'));
assert.ok(r15DangOpen.unmapped_glyphs.includes('鲲'));
assert.ok(r15DangOpen.diagnostics.some((d) => d.code === 'OPEN-LOCUS-MULTI-FIBER'));

// Zero-lexical-ban multi-fiber context resolution & true FW2 rejections
const r15DangIff = callOp(15, { text: '甲开当且仅当乙闭。' });
assert.equal(r15DangIff.ok, true);
assert.ok(['KERNEL_ADMISSIBLE', 'AMBIGUOUS_MULTI_PARSE'].includes(r15DangIff.status));
assert.equal(r15DangIff.kernel_admissible, true);
assert.equal(r15DangIff.fate, 'INTACT');
assert.equal(r15DangIff.stratum, 'S1');
assert.equal(r15DangIff.ast?.operator_kind, 'IFF');

for (const s1Src of [
  '甲欲存',
  '知危而敢行',
  '因果相应',
  '器宜其境',
  '莫不观之',
  '既欲不坠，则宜抓古松，勿抓飞鸟',
]) {
  const r = callOp(15, { text: s1Src });
  assert.equal(r.ok, true, s1Src);
  assert.ok(['KERNEL_ADMISSIBLE', 'AMBIGUOUS_MULTI_PARSE'].includes(r.status), s1Src);
  assert.equal(r.kernel_admissible, true, s1Src);
  assert.equal(r.fate, 'INTACT', s1Src);
  assert.equal(r.stratum, 'S1', s1Src);
  assert.equal(r.has_open_locus, false, s1Src);
}

for (const openSrc of ['当。', '常。']) {
  const r = callOp(15, { text: openSrc });
  assert.equal(r.ok, true, openSrc);
  assert.equal(r.status, 'UNDECIDED_UNMAPPED_YET', openSrc);
  assert.equal(r.fate, 'OPEN_LOCUS', openSrc);
  assert.equal(r.has_open_locus, true, openSrc);
  assert.equal(r.ambiguous_multi_parse, true, openSrc);
  assert.equal(r.kernel_verified, false, openSrc);
  assert.ok(r.diagnostics.some((d) => d.code === 'OPEN-LOCUS-MULTI-FIBER'), openSrc);
  assert.equal(r.needs_guidance?.code, 'OPEN-LOCUS-MULTI-FIBER', openSrc);
  const r12Open = callOp(12, r);
  assert.equal(r12Open.status, 'UNDECIDED_UNMAPPED_YET', openSrc);
  assert.equal(r12Open.kernel_verified, false, openSrc);
}

for (const fw2Src of ['律推义。', '若稳，则应当稳。', '若稳，则欲稳。', '当开则义。', '律当且仅当义。']) {
  const r = callOp(15, { text: fw2Src });
  assert.equal(r.ok, false, fw2Src);
  assert.equal(r.status, 'REJECTED_FW2', fw2Src);
  assert.equal(r.kernel_admissible, false, fw2Src);
}

const r15Proj = callOp(15, { text: '系统只看分数' });
assert.equal(r15Proj.projected_triggered, true);
assert.equal(r15Proj.fate, 'PROJECTED');
assert.equal(r15Proj.parse_count_saturated, false);

// #130 regressions: FW2 overlay/Wen-prelude/X者Y也 downgrade rejection, UNMAPPED_YET preservation, unknown prelude token
for (const [label, payload] of [
  ['custom_s1', { text: '律推义', lexicon_overlay: { custom_entries: [{ glyph: '义', stratum: 'S1' }] } }],
  ['custom_omit', { text: '律推义', lexicon_overlay: { custom_entries: [{ glyph: '义' }] } }],
  ['wen_yi', { text: '[S1 CARRIER] 义者，物也。\n律推义。' }],
  ['wen_ss', { text: '[S1 CARRIER] 生生者，物也。\n律推生生。' }],
  ['def_yi', { text: '义者，愿也。\n律推义。' }],
  ['str_anchor', { text: '仁', lexicon_overlay: { custom_entries: [{ glyph: '仁', stratum: 'S3', lean_anchors: 'Becoming.Fake' }] } }],
]) {
  const r = callOp(15, payload);
  assert.equal(r.ok, false, label);
  assert.equal(r.status, 'REJECTED_FW2', label);
  assert.equal(r.kernel_admissible, false, label);
  assert.ok(Array.isArray(r.error_codes) && r.error_codes.includes('E-FW2-SMUGGLE'), label);
}

const r15UnmappedWen = callOp(15, { text: '[S2 UNMAPPED_YET] 鲲者，物也。\n甲观鲲。' });
assert.equal(r15UnmappedWen.has_open_locus, true);
assert.equal(r15UnmappedWen.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(r15UnmappedWen.kernel_admissible, false);
assert.ok(r15UnmappedWen.unmapped_glyphs.includes('鲲'));

const r15BadHdr = callOp(15, { text: '[S2 VERB_ACTION BOGUS] 鲲者，物也。\n甲观鲲。' });
assert.equal(r15BadHdr.ok, false);
assert.equal(r15BadHdr.error?.code, 'E-CGG-SYNTAX');

// M2: Multi-step Op 14 folding (pass, fail-closed step, reserve drain -> REJECTED_RESERVE_DEPLETED vs post_fixed_capture, Rule 2, FW2)
const r14MultiOk = callOp(14, {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  lean_anchors: ['Becoming.Kernel.Modal', 'OperationalSpace'],
  emit_goal_dcert: true,
  claim_non_disturbance: true,
  loci: [
    { id: 'tgt', kind: 'entity' },
    { id: 'obs', kind: 'observer' },
    { id: 'unrelated', kind: 'entity' },
  ],
  couplings: [{ observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [] }],
  steps: [
    { step_index: 0, verb: '观', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_before: '3/2', reserve_after: '5/4', floor: '1/2' },
    { step_index: 1, verb: '开', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_before: '5/4', reserve_after: '1/1', floor: '1/2' },
    { step_index: 2, verb: '养', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_before: '1/1', reserve_after: '3/4', floor: '1/2' },
  ],
});
assert.equal(r14MultiOk.ok, true);
assert.equal(r14MultiOk.status, 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(r14MultiOk.kernel_verified, true);
assert.equal(r14MultiOk.steps_folded, 3);
assert.equal(r14MultiOk.total_steps, 3);
assert.equal(r14MultiOk.reserve_depleted, false);
assert.equal(r14MultiOk.step_verdicts.length, 3);
assert.equal(r14MultiOk.open_future_branch, 'open_future');

const r14MultiDepletedOpen = callOp(14, {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  loci: [{ id: 'tgt' }, { id: 'unrelated' }],
  steps: [
    { step_index: 0, verb: '养', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_after: '1000000000000000001/2000000000000000000', floor: '1/2' },
    { step_index: 1, verb: '耗', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_after: '999999999999999999/2000000000000000000', floor: '1/2' },
  ],
  trajectory: {
    nodes: ['q0', 'q1', 'q2'],
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q2'], ['q2', 'q2']],
    viable_nodes: ['q2'],
    captured_basin: [],
  },
});
assert.equal(r14MultiDepletedOpen.ok, false);
assert.equal(r14MultiDepletedOpen.status, 'REJECTED_RESERVE_DEPLETED');
assert.deepEqual(r14MultiDepletedOpen.error_codes, ['E-CGG-RESERVE-DEPLETED']);
assert.equal(r14MultiDepletedOpen.reserve_depleted, true);
assert.equal(r14MultiDepletedOpen.failing_step_index, 1);

const r14MultiDepletedCap = callOp(14, {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  loci: [{ id: 'tgt' }, { id: 'unrelated' }],
  steps: [
    { step_index: 0, verb: '观', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_after: '1/2', floor: '1/2' },
    { step_index: 1, verb: '锁', mutated_loci: ['tgt'], observed_locus: 'unrelated', reserve_after: '1/4', floor: '1/2' },
  ],
  trajectory: {
    nodes: ['q0', 'q1', 'q_viable'],
    initial: 'q0',
    transitions: [['q0', 'q1'], ['q1', 'q0'], ['q_viable', 'q_viable']],
    viable_nodes: ['q_viable'],
    captured_basin: ['q0', 'q1'],
  },
});
assert.equal(r14MultiDepletedCap.ok, true);
assert.equal(r14MultiCapStatus(r14MultiDepletedCap), 'FINITE_MODEL_PROPERTY_PROVED');
assert.equal(r14MultiDepletedCap.reserve_depleted, true);
assert.equal(r14MultiDepletedCap.open_future_branch, 'post_fixed_capture');

const r14MultiBackaction = callOp(14, {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  claim_non_disturbance: true,
  loci: [{ id: 'tgt' }, { id: 'obs' }, { id: 'unrelated' }],
  steps: [
    { step_index: 0, verb: '观', mutated_loci: ['tgt'], observed_locus: 'unrelated', couplings: [{ observer: 'obs', observed: 'tgt', disturbance: [] }] },
    { step_index: 1, verb: '观', mutated_loci: ['tgt'], observed_locus: 'unrelated', couplings: [{ observer: 'obs', observed: 'tgt', disturbance: [['drift', '-1/3']] }] },
  ],
});
assert.equal(r14MultiBackaction.ok, false);
assert.equal(r14MultiBackaction.status, 'REJECTED_BACKACTION_PRESENT');
assert.equal(r14MultiBackaction.failing_step_index, 1);
assert.equal(r14MultiBackaction.refutation_witness.branch, 'backaction_refuted');

const r14MultiRule2 = callOp(14, {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  steps: [{ verb: '观' }, { verb: '依然未知' }],
});
assert.equal(r14MultiRule2.ok, true);
assert.equal(r14MultiRule2.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(r14MultiRule2.kernel_verified, false);

function r14MultiCapStatus(r) {
  return r.status;
}

// Op 16: Proof-Carrying Guard Trace (`pcgt-v1`) over binary `DPos`/`DNat` `DCERT\x01`
const r16CutOk = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'airgap_cut',
  emit_dcert: true,
  n_vertices: 4,
  edges: [[0, 1], [2, 3]],
  policy_nodes: [0],
  anchor: 3,
  revocation_keys: [2, 3],
  rev_threshold: 2,
  claimed_verdict: 'guarded',
  witness: { kind: 'cut_mask', shielded: [false, false, true, true] },
});
assert.equal(r16CutOk.ok, true);
assert.equal(r16CutOk.verified_verdict, 'guarded');
assert.equal(r16CutOk.kernel_verified, true);
assert.equal(r16CutOk.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.ok(r16CutOk.dcert_hex.startsWith('444345525401'));

const r16CutBroken = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'airgap_cut',
  n_vertices: 4,
  edges: [[0, 1], [1, 2], [2, 3]],
  policy_nodes: [0],
  anchor: 3,
  claimed_verdict: 'guarded',
  witness: { kind: 'cut_mask', shielded: [false, false, true, true] },
});
assert.equal(r16CutBroken.ok, false);
assert.equal(r16CutBroken.error.code, 'E-PCGT-WITNESS-INVALID');

const r16PathOk = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'airgap_cut',
  n_vertices: 4,
  edges: [[0, 1], [1, 2], [2, 3]],
  policy_nodes: [0],
  anchor: 3,
  claimed_verdict: 'obstructed',
  witness: { kind: 'taint_path', path: [0, 1, 2, 3] },
});
assert.equal(r16PathOk.ok, true);
assert.equal(r16PathOk.verified_verdict, 'obstructed');
assert.equal(r16PathOk.kernel_verified, true);

const r16VetoCrossed = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'veto_open_policy',
  cand_a: { loss: '0', chan_a: '1', chan_b: '5', proxy: '10' },
  cand_b: { loss: '0', chan_a: '5', chan_b: '1', proxy: '18446744073709551616000' },
  claimed_verdict: 'openLocus',
});
assert.equal(r16VetoCrossed.ok, true);
assert.equal(r16VetoCrossed.verified_verdict, 'openLocus');
assert.equal(r16VetoCrossed.arith_tier, 'bignat_exact');

const r16VetoScalarTamper = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'veto_open_policy',
  cand_a: { loss: '0', chan_a: '1', chan_b: '5', proxy: '10' },
  cand_b: { loss: '0', chan_a: '5', chan_b: '1', proxy: '999' },
  claimed_verdict: 'act_b',
});
assert.equal(r16VetoScalarTamper.ok, false);
assert.equal(r16VetoScalarTamper.error.code, 'E-PCGT-WITNESS-INVALID');

const r16GateExcess = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'aggregate_attention_gate',
  slot_capacity: 3,
  shown_kinds: ['benignNotice', 'substrateHarmC'],
  cross_pull_enabled: true,
  omitted_count: 4,
  expected_total_omitted: 4,
  aggregate_draw: '524289/1048576',
  small_gain_cap: '1/2',
  claimed_verdict: 'obstructed',
  failed_invariant: 'bandwidth_small_gain',
});
assert.equal(r16GateExcess.ok, true);
assert.equal(r16GateExcess.verified_verdict, 'obstructed');

const r16MicroBreach = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'support_flow_exact',
  flows: [{ locus: 'micro', reserve_before: '257', supply: '0', draw: '257', floor: '1/512' }],
  claimed_verdict: 'obstructed',
  depleted_index: 0,
});
assert.equal(r16MicroBreach.ok, true);
assert.equal(r16MicroBreach.verified_verdict, 'obstructed');

const r16Ovf = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'checked_arith_probe',
  op: 'tdiv_i64',
  a: -1,
  b: 0,
});
assert.equal(r16Ovf.ok, true);
assert.equal(r16Ovf.verified_verdict, 'escalated');
assert.equal(r16Ovf.arith_err, 'divByZero');
assert.equal(r16Ovf.kernel_verified, false);

const r16Rule2 = callOp(16, {
  schema_version: 'pcgt-v1',
  stratum: 'S1',
  check_kind: 'support_flow_exact',
  flows: [{ locus: 'x', reserve_before: '依然未知', supply: '0', draw: '0', floor: '0' }],
  claimed_verdict: 'guarded',
});
assert.equal(r16Rule2.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(r16Rule2.verified_verdict, 'openLocus');

console.log(`OK: daoli_cgg_wasm.wasm (${wasmBytes.length} bytes, 0 imports, 0 floats, all ops 1..16 + E2/E4/E5/F5 + Op14/Op15/Op16 passed)`);
