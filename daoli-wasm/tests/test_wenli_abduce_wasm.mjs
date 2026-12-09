import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { execFileSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { scanZeroFloatWasm, validateContractModule } from '../runtime/daoli_host.mjs';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(__dirname, '../..');
const wasmRoot = path.resolve(__dirname, '..');
const leanDir = path.join(
  repoRoot,
  'experiments/integrated-correction/general-framework/generative-basis/lean/wen-li-abduce',
);

const FROZEN_KERNEL_BYTES = 178251;
const FROZEN_KERNEL_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

// 1. Validate frozen daoli_kernel_wasm.wasm unchanged
const kernelPath = path.join(wasmRoot, 'target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm');
const kernelBytes = new Uint8Array(readFileSync(kernelPath));
const kernelSha = createHash('sha256').update(kernelBytes).digest('hex');
assert.equal(kernelBytes.length, FROZEN_KERNEL_BYTES, 'frozen daoli_kernel_wasm.wasm size must remain 178,251 B');
assert.equal(kernelSha, FROZEN_KERNEL_SHA256, 'frozen daoli_kernel_wasm.wasm SHA-256 must remain unchanged');
await validateContractModule(kernelBytes, { label: 'daoli_kernel_wasm', strictExports: true });
console.log(`PASS frozen kernel intact: ${kernelBytes.length} B, sha256=${kernelSha}`);

// 2. Validate daoli_cgg_wasm.wasm: WebAssembly.validate, imports === [], zero floats, 4-export ABI
const cggPath = path.join(wasmRoot, 'target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm');
const cggBytes = new Uint8Array(readFileSync(cggPath));
assert.equal(WebAssembly.validate(cggBytes), true, 'daoli_cgg_wasm.wasm must pass WebAssembly.validate');
const cggMod = new WebAssembly.Module(cggBytes);
assert.deepEqual(WebAssembly.Module.imports(cggMod), [], 'daoli_cgg_wasm.wasm must have zero imports');
scanZeroFloatWasm(cggBytes, 'daoli_cgg_wasm.wasm');
await validateContractModule(cggBytes, { label: 'daoli_cgg_wasm', strictExports: true });

const { memory, daoli_alloc, daoli_reset, daoli_invoke } = new WebAssembly.Instance(cggMod).exports;
const encoder = new TextEncoder();
const decoder = new TextDecoder('utf-8', { fatal: true });

function callOp(op, payloadObj) {
  daoli_reset();
  const inputBytes = encoder.encode(JSON.stringify(payloadObj));
  const ptr = daoli_alloc(inputBytes.length) >>> 0;
  new Uint8Array(memory.buffer, ptr, inputBytes.length).set(inputBytes);
  const packed = BigInt.asUintN(64, daoli_invoke(op, ptr, inputBytes.length));
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  assert.ok(outLen > 0, `Empty output for op ${op}`);
  return JSON.parse(decoder.decode(new Uint8Array(memory.buffer, outPtr, outLen)));
}

console.log(`PASS daoli_cgg_wasm.wasm valid: ${cggBytes.length} B, imports=[], zero floats`);

// 3. Existing Op 8, 12, 13, 14, 15, 16 parity smoke checks
const r8 = callOp(8, {});
assert.equal(r8.ok, true);
assert.equal(r8.active_ops.length, 15);

const r12 = callOp(12, {
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  ast: {
    operator_kind: 'CARRIER',
    label: '律',
    const_id: 1,
    stratum: 'S1',
    taint: { stratum: 'S1', offers: [], eff_vars: [] },
    lean_anchors: [],
    unmapped_yet: false,
    epistemic_status: 'mapped',
    meta: {},
    args: [],
    roles: {},
  },
});
assert.equal(r12.ok, true);
assert.equal(r12.kernel_verified, true);

const r13 = callOp(13, {
  schema_version: 'cgg-wall3-v1',
  name: '止',
  source: 'builtin',
  stratum: 'S1',
  operator_kind: 'VERB_ACTION',
  roles: ['agent'],
  preconditions: [],
  effects: [],
  summary_zh: '',
  lean_anchors: [],
  kernel_admissible: true,
});
assert.equal(r13.ok, true);

const r14 = callOp(14, {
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
});
assert.equal(r14.ok, true);
assert.equal(r14.kernel_verified, true);

const r15 = callOp(15, { text: '甲观乙' });
assert.equal(r15.ok, true);

const r16 = callOp(16, {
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
assert.equal(r16.ok, true);
assert.equal(r16.verified_verdict, 'guarded');
console.log('PASS existing Op 8/12/13/14/15/16 parity intact');

// 4. Op 17 (`wenli-abduce-v1`) syntax error checks & core invariants
const badMissing = callOp(17, {});
assert.equal(badMissing.ok, false);
assert.equal(badMissing.error.code, 'E-CGG-SYNTAX');

const badSchema = callOp(17, { schema_version: 'wrong-v0', text: '抓则稳' });
assert.equal(badSchema.ok, false);
assert.equal(badSchema.error.code, 'E-CGG-SYNTAX');

const badType = callOp(17, { text: 123 });
assert.equal(badType.ok, false);
assert.equal(badType.error.code, 'E-CGG-SYNTAX');

const builtinChecks = [
  ['抓则稳', '', 'QueV', 'li', false],
  ['登危崖，见铁索，抓则稳', '', 'DingV', 'li', true],
  ['抓则稳', '登危崖，见铁索', 'DingV', 'li', true],
  ['见飞鸟，抓则稳', '', 'FalseV', 'li', false],
  ['见铁索，抓之，索断，乃坠', '', 'StepRetired', 'li', false],
  ['水能载舟，亦能覆舟', '', 'QueV', 'li', false],
  ['水能载舟，亦不能覆舟', '', 'QueV', 'li', false],
  ['竭泽而渔，岂不获得，而明年无鱼', '', 'QueV', 'li', false],
  ['知止而后有定', '', 'QueV', 'li', false],
  ['天行健，君子以自强不息', '', 'QueV', 'yuan', false],
  ['假如抓则稳', '', 'QueV', 'yan', false],
  ['水能载舟，亦能覆舟，故君当慎之', '', 'QueV', 'yuan', false],
  ['昨验皆稳，故永恒稳', '', 'QueV', 'yan', false],
  ['俗解云：抓则稳', '', 'QueV', 'du', false],
  ['木朽则折', '', 'QueV', 'li', false],
  ['见飞鸟，折翼，乃坠', '', 'StepRetired', 'li', false],
  ['毋自欺也', '', 'QueV', 'yuan', false],
  ['探索未知之理', '', 'QueV', 'li', false],
  ['铁索', '', 'QueV', 'li', false],
  ['此二我執麁故易斷', '', 'QueV', 'li', false],
  ['石桥可渡', '', 'QueV', 'li', false],
  ['hello world 123', '', 'EmptyV', 'li', false],
  [' ，。 ', '', 'EmptyV', 'li', false],
];

for (const [text, context, expKind, expMode, expSealable] of builtinChecks) {
  const res = callOp(17, { text, context });
  assert.equal(res.schema_version, 'wenli-abduce-v1');
  assert.equal(res.ok, true);
  assert.equal(res.certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
  assert.equal(res.verdict.kind, expKind, `verdict.kind for "${text}" (ctx="${context}")`);
  assert.equal(res.mode.base, expMode, `mode.base for "${text}"`);
  assert.equal(res.mode.sealable, expSealable, `mode.sealable for "${text}"`);
  assert.equal(res.information_preserved, true, `information_preserved for "${text}"`);
}
console.log(`PASS Op 17 core invariants across ${builtinChecks.length} probes`);

// 5. Differential parity against Lean `Main.lean` (`golden_20_cases.json` / cached outputs or `--with-lean`)
const goldenPath = path.join(leanDir, 'golden_20_cases.json');
const cachedJsonlPath = path.join(leanDir, 'golden_lean_outputs.jsonl');
const withLean = process.argv.includes('--with-lean') || process.env.WENLI_RUN_LEAN === '1';

function stripMeta(obj) {
  return obj;
}

if (existsSync(goldenPath)) {
  const goldenRaw = JSON.parse(readFileSync(goldenPath, 'utf8'));
  const cases = Array.isArray(goldenRaw) ? goldenRaw : (goldenRaw.cases ?? []);
  assert.ok(cases.length >= 20, `Expected >= 20 golden cases, got ${cases.length}`);

  let leanOutputs = null;
  if (cases.every((c) => c && typeof c.lean_output === 'object' && c.lean_output !== null)) {
    leanOutputs = cases.map((c) => c.lean_output);
  } else if (existsSync(cachedJsonlPath)) {
    const lines = readFileSync(cachedJsonlPath, 'utf8')
      .split(/\r?\n/)
      .map((l) => l.trim())
      .filter(Boolean);
    assert.equal(lines.length, cases.length, 'golden_lean_outputs.jsonl line count must match golden_20_cases.json');
    leanOutputs = lines.map((l) => {
      const parsed = JSON.parse(l);
      return parsed && typeof parsed.output === 'object' && parsed.output !== null ? parsed.output : parsed;
    });
  } else if (withLean) {
    const tmpDir = mkdtempSync(path.join(os.tmpdir(), 'wenli-abduce-diff-'));
    try {
      const batchIn = path.join(tmpDir, 'cases.jsonl');
      const lines = cases.map((c) =>
        JSON.stringify({ text: c.text ?? '', context: c.context ?? '' }),
      );
      writeFileSync(batchIn, `${lines.join('\n')}\n`, 'utf8');
      const stdout = execFileSync(
        'lean',
        ['--run', 'WenLiAbduce/Main.lean', '--batch', batchIn],
        { cwd: leanDir, encoding: 'utf8' },
      );
      const outLines = stdout
        .split(/\r?\n/)
        .map((l) => l.trim())
        .filter(Boolean);
      assert.equal(outLines.length, cases.length, 'Lean --batch output count must match golden cases');
      leanOutputs = outLines.map((l) => JSON.parse(l));
    } finally {
      rmSync(tmpDir, { recursive: true, force: true });
    }
  }

  if (leanOutputs) {
    for (let i = 0; i < cases.length; i++) {
      const c = cases[i];
      const text = c.text ?? '';
      const context = c.context ?? '';
      const wasmOut = callOp(17, { text, context });
      const leanOut = leanOutputs[i];
      assert.deepEqual(
        stripMeta(wasmOut),
        stripMeta(leanOut),
        `Lean <-> WASM differential mismatch on golden case #${i} (${c.id ?? text})`,
      );
    }
    console.log(`PASS 100% Lean <-> WASM differential parity across ${cases.length} golden cases`);
  } else {
    console.log(
      `INFO golden_20_cases.json (${cases.length} cases) found without cached Lean outputs; pass --with-lean or generate golden_lean_outputs.jsonl for differential check`,
    );
  }
} else {
  console.log('INFO golden_20_cases.json not yet present; skipping golden differential check until @lean-abducer lands it');
}
