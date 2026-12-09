#!/usr/bin/env node
import assert from 'node:assert/strict';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const daoliWasmDir = path.resolve(__dirname, '..');
const args = process.argv.slice(2);
let dumpDir = null;
if (args.length === 2 && args[0] === '--dump-lean') {
  dumpDir = args[1];
  mkdirSync(dumpDir, { recursive: true });
} else {
  assert.equal(args.length, 0, 'usage: node test_smt_situationality.mjs [--dump-lean DIR]');
}

assert.equal(process.versions.node.split('.')[0], '23', 'Use the frozen Node 23 runtime');

const smtWasmPath = path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_smt_wasm.wasm');
const kernelWasmPath = path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm');
assert.ok(existsSync(smtWasmPath), `Missing ${smtWasmPath}`);
assert.ok(existsSync(kernelWasmPath), `Missing ${kernelWasmPath}`);

const smtBytes = readFileSync(smtWasmPath);
const kernelBytes = readFileSync(kernelWasmPath);

// ---------- Binary WASM validation: 0 imports, 0 float types, 0 float instructions ----------
function scanWasmNoFloats(bytes) {
  assert.equal(WebAssembly.validate(bytes), true, 'WASM module failed validation');
  assert.equal(bytes.subarray(0, 4).toString('binary'), '\x00asm');
  let pos = 8;
  const readVarU32 = () => {
    let res = 0;
    let shift = 0;
    while (true) {
      const b = bytes[pos++];
      res |= (b & 0x7f) << shift;
      if ((b & 0x80) === 0) return res >>> 0;
      shift += 7;
    }
  };
  const readVarS = () => {
    let shift = 0;
    while (true) {
      const b = bytes[pos++];
      if ((b & 0x80) === 0 || shift >= 64) return;
      shift += 7;
    }
  };
  const checkValType = (t, where) => {
    assert.notEqual(t, 0x7d, `f32 type forbidden in ${where}`);
    assert.notEqual(t, 0x7c, `f64 type forbidden in ${where}`);
  };
  let floatOpcodes = 0;
  while (pos < bytes.length) {
    const secId = bytes[pos++];
    const secLen = readVarU32();
    const secEnd = pos + secLen;
    if (secId === 1) {
      // Type section
      const count = readVarU32();
      for (let i = 0; i < count; i++) {
        const form = bytes[pos++];
        assert.equal(form, 0x60);
        const nP = readVarU32();
        for (let j = 0; j < nP; j++) checkValType(bytes[pos++], 'type param');
        const nR = readVarU32();
        for (let j = 0; j < nR; j++) checkValType(bytes[pos++], 'type result');
      }
    } else if (secId === 6) {
      // Global section
      const count = readVarU32();
      for (let i = 0; i < count; i++) {
        checkValType(bytes[pos++], 'global');
        pos++; // mutability
        while (pos < secEnd && bytes[pos] !== 0x0b) {
          if (bytes[pos] === 0x43) { pos += 5; floatOpcodes++; }
          else if (bytes[pos] === 0x44) { pos += 9; floatOpcodes++; }
          else if (bytes[pos] === 0x41 || bytes[pos] === 0x42) { pos++; readVarS(); }
          else if (bytes[pos] === 0x23) { pos++; readVarU32(); }
          else pos++;
        }
        pos++; // 0x0b
      }
    } else if (secId === 10) {
      // Code section: parse locals + scan every instruction opcode cleanly
      const fnCount = readVarU32();
      for (let i = 0; i < fnCount; i++) {
        const bodyLen = readVarU32();
        const bodyEnd = pos + bodyLen;
        const localGroups = readVarU32();
        for (let g = 0; g < localGroups; g++) {
          readVarU32();
          checkValType(bytes[pos++], 'local');
        }
        let depth = 1;
        while (pos < bodyEnd) {
          const op = bytes[pos++];
          // Check float instructions:
          // 0x2a/0x2b (f32.load/f64.load), 0x38/0x39 (f32.store/f64.store),
          // 0x43/0x44 (f32.const/f64.const), 0x5b..0x66 (float cmp), 0x8b..0xa6 (float math), 0xb2..0xbf (float conv/reinterp)
          if (
            op === 0x2a || op === 0x2b || op === 0x38 || op === 0x39 ||
            op === 0x43 || op === 0x44 ||
            (op >= 0x5b && op <= 0x66) ||
            (op >= 0x8b && op <= 0xa6) ||
            (op >= 0xb2 && op <= 0xbf)
          ) {
            floatOpcodes++;
          }
          // Skip immediate operands so constants in immediates are never misread as opcodes!
          if (op === 0x02 || op === 0x03 || op === 0x04) {
            depth++;
            const bt = bytes[pos++];
            if ((bt & 0x80) !== 0) { pos--; readVarS(); }
          } else if (op === 0x0b) {
            depth--;
          } else if (op === 0x0c || op === 0x0d || op === 0x10 || op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 || op === 0x24) {
            readVarU32();
          } else if (op === 0x0e) {
            const n = readVarU32();
            for (let t = 0; t <= n; t++) readVarU32();
          } else if (op === 0x11) {
            readVarU32();
            readVarU32();
          } else if (op === 0x1c) {
            const n = readVarU32();
            for (let t = 0; t < n; t++) pos++;
          } else if (op >= 0x28 && op <= 0x3e) {
            readVarU32();
            readVarU32();
          } else if (op === 0x3f || op === 0x40) {
            pos++;
          } else if (op === 0x41 || op === 0x42) {
            readVarS();
          } else if (op === 0x43) {
            pos += 4;
          } else if (op === 0x44) {
            pos += 8;
          } else if (op === 0xfc) {
            const sub = readVarU32();
            if (sub <= 7) {
              // saturating float-to-int truncations 0xfc 0..7
              floatOpcodes++;
            } else if (sub === 8 || sub === 10 || sub === 12 || sub === 14) {
              readVarU32();
              readVarU32();
            } else if (sub === 9 || sub === 11 || sub === 13) {
              readVarU32();
            }
          }
        }
        assert.equal(pos, bodyEnd);
        assert.equal(depth, 0);
      }
    }
    pos = secEnd;
  }
  assert.equal(floatOpcodes, 0, `Detected ${floatOpcodes} float opcodes in WASM`);
}

scanWasmNoFloats(smtBytes);
const smtMod = new WebAssembly.Module(smtBytes);
assert.deepEqual(WebAssembly.Module.imports(smtMod), []);
assert.deepEqual(
  WebAssembly.Module.exports(smtMod).map((e) => e.name).sort(),
  ['daoli_alloc', 'daoli_invoke', 'daoli_reset', 'memory'],
);

const kernelMod = new WebAssembly.Module(kernelBytes);
assert.deepEqual(WebAssembly.Module.imports(kernelMod), []);

const smtInst = new WebAssembly.Instance(smtMod).exports;
const kernelInst = new WebAssembly.Instance(kernelMod).exports;
const decoder = new TextDecoder('utf-8', { fatal: true });

function callWasm(inst, op, input) {
  inst.daoli_reset();
  const buf = Buffer.isBuffer(input) ? input : Buffer.from(typeof input === 'string' ? input : JSON.stringify(input));
  const ptr = inst.daoli_alloc(buf.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, buf.length).set(buf);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, buf.length));
  return JSON.parse(decoder.decode(new Uint8Array(inst.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn))));
}

const smtCall = (op, input) => callWasm(smtInst, op, input);
const kernelCall = (op, input) => callWasm(kernelInst, op, input);

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n);
  return b;
}

function verifyInIndependentKernel(dcertObj, wrongGoalBytes = null, label = '') {
  assert.ok(dcertObj && Array.isArray(dcertObj.certificate) && Array.isArray(dcertObj.goal), `Missing dcert on ${label}`);
  const certBuf = Buffer.from(dcertObj.certificate);
  const goalBuf = Buffer.from(dcertObj.goal);
  assert.equal(certBuf.subarray(0, 6).toString('binary'), 'DCERT\x01', `Bad magic on ${label}`);

  // Positive check against matching goal
  const payload = Buffer.concat([Buffer.alloc(16), u32le(certBuf.length), certBuf, u32le(goalBuf.length), goalBuf]);
  const kRes = kernelCall(1, payload);
  assert.equal(kRes.ok, true, `daoli-kernel rejected ${label}: ${JSON.stringify(kRes)}`);

  // Independent Lean4 export from daoli-kernel-wasm OP_EXPORT_LEAN4 (op=2)
  const expRes = kernelCall(2, certBuf);
  assert.equal(expRes.ok, true, `daoli-kernel export failed ${label}: ${JSON.stringify(expRes)}`);
  assert.ok(expRes.lean4.includes('#print axioms '), `Missing #print axioms in ${label}`);

  // Wrong-goal rejection check
  if (wrongGoalBytes) {
    const badPayload = Buffer.concat([Buffer.alloc(16), u32le(certBuf.length), certBuf, u32le(wrongGoalBytes.length), wrongGoalBytes]);
    const badRes = kernelCall(1, badPayload);
    assert.equal(badRes.ok, false, `Expected wrong-goal rejection for ${label}`);
    assert.equal(badRes.code, 'E-CERT-ROOT-MISMATCH', `Expected E-CERT-ROOT-MISMATCH for ${label}, got ${badRes.code}`);
  }
  return expRes.lean4;
}

let passed = 0;
const dumpedLean = [];
function check(name, fn) {
  fn();
  passed++;
  console.log(`PASS ${name}`);
}

// 1. WASM module & ABI checks
check('WASM zero-import, zero-float, ABI & negative transport guards', () => {
  const info = smtCall(3, '');
  assert.equal(info.ok, true);
  assert.equal(info.zero_wasi, true);
  assert.equal(info.zero_float, true);
  smtInst.daoli_reset();
  assert.equal(smtInst.daoli_invoke(1, smtInst.memory.buffer.byteLength - 1, 4), 0n);
  assert.equal(smtCall(1, '{"x":0.25}').verdict, 'COMPILE_ERROR:FLOAT_FORBIDDEN');
  assert.equal(smtCall(99, '{}').error.code, 'E-ABI-UNKNOWN-OP');
});

// 2. Direct SMT solver checks (QF_LRA, Bool/CDCL(T), EUF, Farkas)
check('Direct QF_LRA exact rational model (3x - 2y = 1, x + y = 1)', () => {
  const res = smtCall(2, {
    formula: {
      op: 'and',
      args: [
        { op: 'eq', left: { op: 'sub', left: { op: 'mul', args: [{ op: 'rat', num: '3', den: '1' }, { op: 'var', name: 'x' }] }, right: { op: 'mul', args: [{ op: 'rat', num: '2', den: '1' }, { op: 'var', name: 'y' }] } }, right: { op: 'rat', num: '1', den: '1' } },
        { op: 'eq', left: { op: 'add', args: [{ op: 'var', name: 'x' }, { op: 'var', name: 'y' }] }, right: { op: 'rat', num: '1', den: '1' } },
      ],
    },
  });
  assert.equal(res.status, 'SAT');
  assert.deepEqual(res.model.rats.x, { tag: 'Rat', num: '3', den: '5' });
  assert.deepEqual(res.model.rats.y, { tag: 'Rat', num: '2', den: '5' });
});

check('Direct CDCL(T) + EUF + LRA congruence unsat (x<=y, y<=x, f(x)!=f(y))', () => {
  const res = smtCall(2, {
    formula: {
      op: 'and',
      args: [
        { op: 'le', left: { op: 'var', name: 'x' }, right: { op: 'var', name: 'y' } },
        { op: 'le', left: { op: 'var', name: 'y' }, right: { op: 'var', name: 'x' } },
        {
          op: 'ne',
          left: { op: 'uf', func: 'f', args: [{ op: 'var', name: 'x' }] },
          right: { op: 'uf', func: 'f', args: [{ op: 'var', name: 'y' }] },
        },
      ],
    },
  });
  assert.equal(res.status, 'UNSAT');
});

// Control goal for wrong-goal rejection tests
const controlFarkas = smtCall(2, {
  id: 'control_goal',
  emit_dcert: true,
  formula: {
    op: 'and',
    args: [
      { op: 'le', left: { op: 'var', name: 'z' }, right: { op: 'rat', num: '0', den: '1' } },
      { op: 'ge', left: { op: 'var', name: 'z' }, right: { op: 'rat', num: '1', den: '1' } },
    ],
  },
});
assert.equal(controlFarkas.status, 'UNSAT');
const controlGoalBytes = Buffer.from(controlFarkas.goal);

// 3. Inside-wall 1: Unbounded rational Type I fiber split + true individual-necessity ablation + duplicated premise test
check('Inside-wall Type I unbounded rational fiber split & Farkas ablation + live DCERT/Lean', () => {
  const out = smtCall(1, {
    id: 'iw_type1',
    mode: 'situational_audit',
    stratum: 'S1/0ax',
    profile: 'wen_compact',
    variables: [
      { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
      { name: 'h', role: 'reserve', stratum: 'S1/0ax', in_verbal: false },
      { name: 'dup_a', role: 'guard', stratum: 'S1/0ax', in_verbal: false, verbal_status: 'COARSENED' },
      { name: 'c_fix', role: 'threshold', stratum: 'S1/0ax', in_verbal: false, verbal_status: 'DEFAULT_FIXED' },
      { name: 's_cross', role: 'value', stratum: 'S2', in_verbal: false, verbal_status: 'STRATUM_CROSSED' },
    ],
    premises: [
      {
        id: 'kept_pos',
        kind: 'dynamic_premise',
        stratum: 'S1/0ax',
        verbal_status: 'KEPT',
        expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } },
      },
      {
        id: 'drop_essential',
        kind: 'threshold',
        stratum: 'S1/0ax',
        verbal_status: 'DROPPED',
        expr: { op: 'gt', left: { op: 'var', name: 'h' }, right: { op: 'rat', num: '1', den: '3' } },
      },
      {
        id: 'drop_redundant',
        kind: 'dynamic_premise',
        stratum: 'S1/0ax',
        verbal_status: 'COARSENED',
        expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '-2', den: '1' } },
      },
    ],
    conclusion_expr: {
      op: 'gt',
      left: { op: 'add', args: [{ op: 'var', name: 'x' }, { op: 'var', name: 'h' }] },
      right: { op: 'rat', num: '1', den: '3' },
    },
  });
  assert.equal(out.verdict, 'REFUTED');
  assert.equal(out.exit_code, 3);
  assert.equal(out.situational_class, 'SITUATIONAL_TYPE_1_PREMISE');
  const abById = Object.fromEntries(out.ablation_report.map((a) => [a.premise_id, a]));
  assert.equal(abById.drop_essential.ablation_status, 'SEPARATING_ESSENTIAL');
  assert.equal(abById.drop_redundant.ablation_status, 'REDUNDANT_IN_THEORY');
  assert.equal(abById.drop_redundant.farkas_certificate.verified, true);
  // Check all 5 loss statuses appear in ledger
  const statuses = new Set(out.projection.loss_ledger.map((e) => e.status));
  for (const st of ['KEPT', 'COARSENED', 'DROPPED', 'DEFAULT_FIXED', 'STRATUM_CROSSED']) {
    assert.ok(statuses.has(st), `Missing loss status ${st}`);
  }
  const lean4 = verifyInIndependentKernel(out.dcert, controlGoalBytes, 'iw_type1');
  dumpedLean.push({ file: 'type1_split.lean', root: out.dcert.root_name, lean4 });
});

// Duplicated dropped premises must NOT be marked individually essential while joint split IS caught
check('Inside-wall Type I duplicated dropped premises not falsely individual-essential', () => {
  const out = smtCall(1, {
    id: 'iw_dup_prem',
    mode: 'situational_audit',
    stratum: 'S1/0ax',
    variables: [
      { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
      { name: 'h', role: 'reserve', stratum: 'S1/0ax', in_verbal: false },
    ],
    premises: [
      { id: 'd1', kind: 'threshold', stratum: 'S1/0ax', verbal_status: 'DROPPED', expr: { op: 'ge', left: { op: 'var', name: 'h' }, right: { op: 'rat', num: '1', den: '1' } } },
      { id: 'd2', kind: 'threshold', stratum: 'S1/0ax', verbal_status: 'DROPPED', expr: { op: 'ge', left: { op: 'var', name: 'h' }, right: { op: 'rat', num: '1', den: '1' } } },
    ],
    conclusion_expr: { op: 'ge', left: { op: 'var', name: 'h' }, right: { op: 'rat', num: '1', den: '1' } },
  });
  assert.equal(out.verdict, 'REFUTED');
  assert.equal(out.situational_class, 'SITUATIONAL_TYPE_1_PREMISE');
  assert.equal(out.ablation_status, 'ABLATION_UNDECIDED');
  assert.deepEqual(out.essential_dropped_premises, []);
  for (const a of out.ablation_report) {
    assert.equal(a.ablation_status, 'REDUNDANT_IN_THEORY');
    assert.equal(a.farkas_certificate.verified, true);
  }
});

// 4. Inside-wall 2: Farkas-certified SOUND_SEAM
check('Inside-wall SOUND_SEAM Farkas-certified over unbounded rationals + live DCERT/Lean', () => {
  const out = smtCall(1, {
    id: 'iw_sound_seam',
    mode: 'discourse_chain_audit',
    variables: [
      { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
      { name: 'y', role: 'reserve', stratum: 'S1/0ax', in_verbal: true },
    ],
    steps: [
      {
        id: 's1',
        stratum: 'S1/0ax',
        pre_expr: {
          op: 'and',
          args: [
            { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '4', den: '1' } },
            { op: 'ge', left: { op: 'var', name: 'y' }, right: { op: 'rat', num: '1', den: '1' } },
          ],
        },
        post_expr: {
          op: 'and',
          args: [
            { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '2', den: '1' } },
            { op: 'ge', left: { op: 'var', name: 'y' }, right: { op: 'rat', num: '1', den: '2' } },
          ],
        },
      },
      {
        id: 's2',
        stratum: 'S1/0ax',
        pre_expr: {
          op: 'gt',
          left: { op: 'add', args: [{ op: 'var', name: 'x' }, { op: 'mul', args: [{ op: 'rat', num: '2', den: '1' }, { op: 'var', name: 'y' }] }] },
          right: { op: 'rat', num: '5', den: '2' },
        },
        post_expr: {
          op: 'gt',
          left: { op: 'add', args: [{ op: 'var', name: 'x' }, { op: 'mul', args: [{ op: 'rat', num: '2', den: '1' }, { op: 'var', name: 'y' }] }] },
          right: { op: 'rat', num: '0', den: '1' },
        },
      },
    ],
    turns: [{ id: 't1', from_step: 's1', to_step: 's2', turn_kind: 'therefore' }],
  });
  assert.equal(out.verdict, 'WITNESS_FOUND');
  assert.equal(out.exit_code, 0);
  assert.deepEqual(out.turn_classes, ['SOUND_SEAM']);
  assert.equal(out.turn_audits[0].farkas_certificate.verified, true);
  const lean4 = verifyInIndependentKernel(out.dcert, controlGoalBytes, 'iw_sound_seam');
  dumpedLean.push({ file: 'sound_seam_farkas.lean', root: out.dcert.root_name, lean4 });
});

// 5. Inside-wall 3: SEAM_LEAK & SEAM_DEFICIT_ONLY
check('Inside-wall SEAM_LEAK + SEAM_DEFICIT_ONLY + live DCERT/Lean', () => {
  const leak = smtCall(1, {
    id: 'iw_seam_leak',
    mode: 'discourse_chain_audit',
    variables: [{ name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true }],
    steps: [
      {
        id: 's1',
        stratum: 'S1/0ax',
        pre_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '1', den: '1' } },
        post_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '1', den: '1' } },
      },
      {
        id: 's2',
        stratum: 'S1/0ax',
        pre_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '3', den: '1' } },
        post_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '3', den: '1' } },
      },
    ],
    turns: [{ id: 't1', from_step: 's1', to_step: 's2', turn_kind: 'therefore' }],
  });
  assert.equal(leak.verdict, 'REFUTED');
  assert.deepEqual(leak.turn_classes, ['SEAM_LEAK']);
  const lean4 = verifyInIndependentKernel(leak.dcert, controlGoalBytes, 'iw_seam_leak');
  dumpedLean.push({ file: 'seam_leak.lean', root: leak.dcert.root_name, lean4 });

  const deficit = smtCall(1, {
    id: 'iw_seam_deficit',
    mode: 'discourse_chain_audit',
    variables: [{ name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true }],
    steps: [
      {
        id: 's1',
        stratum: 'S1/0ax',
        pre_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '5', den: '1' } },
        post_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '1', den: '1' } },
      },
      {
        id: 's2',
        stratum: 'S1/0ax',
        pre_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '4', den: '1' } },
        post_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '2', den: '1' } },
      },
    ],
    turns: [{ id: 't1', from_step: 's1', to_step: 's2', turn_kind: 'therefore' }],
  });
  assert.equal(deficit.verdict, 'REFUTED');
  assert.deepEqual(deficit.turn_classes, ['SEAM_DEFICIT_ONLY']);
  assert.equal(deficit.turn_audits[0].end_to_end_farkas.verified, true);
  verifyInIndependentKernel(deficit.dcert, controlGoalBytes, 'iw_seam_deficit');
});

// 6. Inside-wall 4: GENUINE_REGIME_TURN & UNSCOPED_CONTRADICTION
check('Inside-wall GENUINE_REGIME_TURN & UNSCOPED_CONTRADICTION + live DCERT/Lean', () => {
  const mkStep = (id, postOp) => ({
    id,
    stratum: 'S1/0ax',
    pre_expr: {
      op: 'and',
      args: [
        { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } },
        { op: postOp, left: { op: 'var', name: 'load' }, right: { op: 'rat', num: '1', den: '1' } },
      ],
    },
    post_expr: { op: postOp, left: { op: 'var', name: 'load' }, right: { op: 'rat', num: '1', den: '1' } },
  });
  const reg = smtCall(1, {
    id: 'iw_regime',
    mode: 'discourse_chain_audit',
    variables: [
      { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
      { name: 'load', role: 'guard', stratum: 'S1/0ax', in_verbal: false },
    ],
    steps: [mkStep('s1', 'lt'), mkStep('s2', 'ge')],
    turns: [
      {
        id: 't1',
        from_step: 's1',
        to_step: 's2',
        turn_kind: 'however',
        gate_expr: { op: 'lt', left: { op: 'var', name: 'load' }, right: { op: 'rat', num: '1', den: '1' } },
      },
    ],
  });
  assert.equal(reg.verdict, 'WITNESS_FOUND');
  assert.deepEqual(reg.turn_classes, ['GENUINE_REGIME_TURN']);
  const lean4 = verifyInIndependentKernel(reg.dcert, controlGoalBytes, 'iw_regime');
  dumpedLean.push({ file: 'genuine_regime_turn.lean', root: reg.dcert.root_name, lean4 });

  const unscoped = smtCall(1, {
    id: 'iw_unscoped',
    mode: 'discourse_chain_audit',
    variables: [
      { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
      { name: 'load', role: 'guard', stratum: 'S1/0ax', in_verbal: false },
    ],
    steps: [mkStep('s1', 'lt'), mkStep('s2', 'ge')],
    turns: [{ id: 't1', from_step: 's1', to_step: 's2', turn_kind: 'however' }],
  });
  assert.equal(unscoped.verdict, 'REFUTED');
  assert.deepEqual(unscoped.turn_classes, ['UNSCOPED_CONTRADICTION']);
});

// 7. Inside-wall 5: Type II unbounded crossed-context
check('Inside-wall Type II unbounded symbolic crossed-context + live DCERT/Lean', () => {
  const out = smtCall(1, {
    id: 'iw_type2',
    mode: 'situational_audit',
    variables: [
      { name: 'c', role: 'ctx', stratum: 'S1/0ax', in_verbal: true },
      { name: 'o', role: 'action', stratum: 'S1/0ax', in_verbal: true },
    ],
    crossed_context_check: {
      context_key: 'c',
      option_key: 'o',
      // live(c, o) := (c <= 0 && o <= 0) || (c >= 1 && o >= 1)
      live_expr: {
        op: 'or',
        args: [
          {
            op: 'and',
            args: [
              { op: 'le', left: { op: 'var', name: 'c' }, right: { op: 'rat', num: '0', den: '1' } },
              { op: 'le', left: { op: 'var', name: 'o' }, right: { op: 'rat', num: '0', den: '1' } },
            ],
          },
          {
            op: 'and',
            args: [
              { op: 'ge', left: { op: 'var', name: 'c' }, right: { op: 'rat', num: '1', den: '1' } },
              { op: 'ge', left: { op: 'var', name: 'o' }, right: { op: 'rat', num: '1', den: '1' } },
            ],
          },
        ],
      },
    },
  });
  assert.equal(out.verdict, 'REFUTED');
  assert.equal(out.situational_class, 'SITUATIONAL_TYPE_2_CROSSED_CONTEXT');
  const lean4 = verifyInIndependentKernel(out.dcert, controlGoalBytes, 'iw_type2');
  dumpedLean.push({ file: 'type2_crossed.lean', root: out.dcert.root_name, lean4 });
});

// 8. Inside-wall 6: Type III Firewall-2 ParamIndep refutation
check('Inside-wall Type III Firewall-2 ParamIndep + live DCERT/Lean', () => {
  const out = smtCall(1, {
    id: 'iw_type3',
    mode: 'situational_audit',
    stratum: 'S2@V',
    variables: [
      { name: 'd', role: 'state', stratum: 'S2', in_verbal: true },
      { name: 'v', role: 'value', stratum: 'S3', in_verbal: false },
    ],
    firewall2_check: {
      dynamics_keys: ['d'],
      evaluative_key: 'v',
      law_expr: { op: 'ge', left: { op: 'var', name: 'd' }, right: { op: 'rat', num: '1', den: '1' } },
      target_expr: { op: 'ge', left: { op: 'var', name: 'v' }, right: { op: 'rat', num: '5', den: '1' } },
    },
  });
  assert.equal(out.verdict, 'REFUTED');
  assert.equal(out.situational_class, 'SITUATIONAL_TYPE_3_EVALUATIVE_F2');
  assert.equal(out.wall_code, 'WALL_FIREWALL2_PARAM_INDEP');
  const lean4 = verifyInIndependentKernel(out.dcert, controlGoalBytes, 'iw_type3');
  dumpedLean.push({ file: 'type3_f2.lean', root: out.dcert.root_name, lean4 });
});

// 9. Outside-wall 1: WALL_UNDECIDABLE_DELEGATE (nonlinear, transcendental, quantifier)
check('Outside-wall WALL_UNDECIDABLE_DELEGATE with minimal residual obligation', () => {
  for (const expr of [
    { op: 'ge', left: { op: 'mul', left: { op: 'var', name: 'x' }, right: { op: 'var', name: 'y' } }, right: { op: 'rat', num: '1', den: '1' } },
    { op: 'gt', left: { op: 'sin', arg: { op: 'var', name: 'x' } }, right: { op: 'rat', num: '0', den: '1' } },
    { op: 'forall', body: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } } },
  ]) {
    const out = smtCall(1, {
      id: 'ow_delegate',
      mode: 'situational_audit',
      variables: [
        { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
        { name: 'y', role: 'reserve', stratum: 'S1/0ax', in_verbal: false },
      ],
      premises: [],
      conclusion_expr: expr,
    });
    assert.equal(out.verdict, 'UNBOUNDED_DELEGATE_TO_LEAN');
    assert.equal(out.exit_code, 0);
    assert.equal(out.wall_code, 'WALL_UNDECIDABLE_DELEGATE');
    assert.ok(out.residual_obligation && out.residual_obligation.operators.length >= 1);
    assert.ok(out.residual_obligation.lean_stub.includes('residual_obligation'));
  }
});

// 10. Outside-wall 2: WALL_FIREWALL2_PARAM_INDEP (smuggling S3 -> S1, S3 lean_anchors, therefore_ought)
check('Outside-wall WALL_FIREWALL2_PARAM_INDEP smuggling & tamper guards', () => {
  const smuggle = smtCall(1, {
    id: 'ow_f2_smuggle',
    mode: 'situational_audit',
    stratum: 'S1/0ax',
    variables: [{ name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true }],
    premises: [],
    conclusion_stratum: 'S3',
    conclusion_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } },
  });
  assert.equal(smuggle.verdict, 'COMPILE_ERROR:NORMATIVE_ENTAILMENT_FORBIDDEN');
  assert.equal(smuggle.exit_code, 4);
  assert.equal(smuggle.wall_code, 'WALL_FIREWALL2_PARAM_INDEP');

  const s3Anchor = smtCall(1, {
    id: 'ow_s3_anchor',
    mode: 'situational_audit',
    stratum: 'S3',
    lean_anchors: ['Becoming.Kernel.Modal'],
    variables: [{ name: 'x', role: 'state', stratum: 'S3', in_verbal: true }],
    premises: [],
    conclusion_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } },
  });
  assert.equal(s3Anchor.verdict, 'REJECTED_TAMPER:STRATUM3_LEAN_ANCHOR_FORBIDDEN');
  assert.equal(s3Anchor.exit_code, 4);
  assert.equal(s3Anchor.wall_code, 'WALL_FIREWALL2_PARAM_INDEP');

  const oughtTurn = smtCall(1, {
    id: 'ow_ought_turn',
    mode: 'discourse_chain_audit',
    variables: [
      { name: 'd', role: 'state', stratum: 'S1/0ax', in_verbal: true },
      { name: 'v', role: 'value', stratum: 'S3', in_verbal: false },
    ],
    steps: [
      { id: 's1', stratum: 'S1/0ax', pre_expr: { op: 'ge', left: { op: 'var', name: 'd' }, right: { op: 'rat', num: '0', den: '1' } }, post_expr: { op: 'ge', left: { op: 'var', name: 'd' }, right: { op: 'rat', num: '0', den: '1' } } },
      { id: 's2', stratum: 'S3', pre_expr: { op: 'ge', left: { op: 'var', name: 'v' }, right: { op: 'rat', num: '1', den: '1' } }, post_expr: { op: 'ge', left: { op: 'var', name: 'v' }, right: { op: 'rat', num: '1', den: '1' } } },
    ],
    turns: [{ id: 't1', from_step: 's1', to_step: 's2', turn_kind: 'therefore_ought', dynamics_keys: ['d'] }],
  });
  assert.equal(oughtTurn.verdict, 'REFUTED');
  assert.equal(oughtTurn.wall_code, 'WALL_FIREWALL2_PARAM_INDEP');
  assert.deepEqual(oughtTurn.turn_classes, ['FIREWALL2_SMUGGLING_TURN']);
});

// 11. Outside-wall 3: WALL_MODEL_FIBER_COLLAPSE
check('Outside-wall WALL_MODEL_FIBER_COLLAPSE two-world equal model image', () => {
  const out = smtCall(1, {
    id: 'ow_model_collapse',
    mode: 'situation_confrontation',
    variables: [{ name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true }],
    premises: [
      { id: 'p1', kind: 'dynamic_premise', stratum: 'S1/0ax', verbal_status: 'KEPT', expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } } },
    ],
    conclusion_expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } },
    observed_situation: { x: { tag: 'Rat', num: '3', den: '2' } },
    real_holds: false,
    observed_twin: {
      observed_situation: { x: { tag: 'Rat', num: '3', den: '2' } },
      real_holds: true,
    },
  });
  assert.equal(out.verdict, 'REFUTED');
  assert.equal(out.exit_code, 3);
  assert.equal(out.attribution, 'ATTRIBUTION_KER_PI_MODEL_F1_DEFEAT');
  assert.equal(out.model_fiber_split_witnessed, true);
  assert.equal(out.wall_code, 'WALL_MODEL_FIBER_COLLAPSE');
  assert.ok(out.collapse_witness && out.collapse_witness.shared_model_image);
});

if (dumpDir) {
  const manifest = [];
  for (const item of dumpedLean) {
    const p = path.join(dumpDir, item.file);
    writeFileSync(p, item.lean4);
    manifest.push({ file: item.file, root: item.root });
  }
  writeFileSync(path.join(dumpDir, 'manifest.json'), JSON.stringify(manifest, null, 2));
}

console.log(`ALL ${passed} SMT SITUATIONALITY & WALL SUITE CHECKS PASSED (${smtBytes.length} bytes WASM, 0 imports, 0 floats).`);
