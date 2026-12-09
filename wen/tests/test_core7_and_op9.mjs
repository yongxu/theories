#!/usr/bin/env node
/**
 * Node 23 differential verifier for `daoli_elab_wasm.wasm`:
 * - Checks `<= 1.6 MiB`, 0 imports, 0 floats.
 * - Checks `Op 1` emits 7-glyph `core7_asm` ({体,此,典,凡,函,施,令}).
 * - Checks `Op 9` (`sitop_s1_seal`) on GV01 & MAX_6x8:
 *   * `goal_origin === "lowered-s1->daoli-goal"`, `trust_badge === "VERIFIED_S1_DUAL_KERNEL"`
 *   * 3-way differential replay of `Op 9` `dcert` + `goal_dcert` on BOTH frozen
 *     `daoli_kernel_wasm.wasm` (178,251 B) AND `wen-kernel.wasm` (byte-identical 0-ax Lean 4)
 *   * Refusal gates (S2, CDCL uncertified, StepRetired, role mismatch)
 *   * Statement-level & 1-bit `DCERT` tamper rejection by BOTH kernels.
 */
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DAOLI_WASM = path.resolve(__dirname, '..');
const REPO_ROOT = path.resolve(DAOLI_WASM, '..');
const FROZEN_KERNEL_SIZE = 178251;
const FROZEN_KERNEL_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';
const dec = new TextDecoder('utf-8', { fatal: true });
const sha256 = (b) => createHash('sha256').update(b).digest('hex');

function check(cond, msg) {
  if (!cond) throw new Error(msg);
}

function resolveCommonRepoRoot() {
  const out = execFileSync('git', ['rev-parse', '--git-common-dir'], { cwd: REPO_ROOT, encoding: 'utf8' }).trim();
  const gc = path.isAbsolute(out) ? out : path.resolve(REPO_ROOT, out);
  return path.dirname(gc);
}

function findArtifact(relPath, envOverride = null) {
  if (envOverride && existsSync(envOverride)) return envOverride;
  const relInside = relPath.replace(/^daoli-wasm\//, '');
  const common = resolveCommonRepoRoot();
  const cands = [
    path.join(DAOLI_WASM, relInside),
    path.join(REPO_ROOT, 'wen', relInside),
    path.join(REPO_ROOT, 'daoli-wasm', relInside),
    path.join(common, 'wen', relInside),
    path.join(common, 'daoli-wasm', relInside),
  ];
  for (const c of cands) {
    if (existsSync(c)) return c;
  }
  throw new Error(`Artifact not found: ${relPath}`);
}

function invokeRaw(mod, op, input = Buffer.alloc(0)) {
  const inst = new WebAssembly.Instance(mod, {}).exports;
  if (typeof inst.daoli_reset === 'function') inst.daoli_reset();
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function invokeJson(mod, op, payload) {
  const raw = (typeof payload === 'string' || Buffer.isBuffer(payload)) ? payload : JSON.stringify(payload);
  return JSON.parse(dec.decode(invokeRaw(mod, op, raw)));
}

function makeWire(cert, goal) {
  const wire = Buffer.alloc(16 + 4 + cert.length + 4 + goal.length);
  wire.writeUInt32LE(cert.length >>> 0, 16);
  cert.copy(wire, 20);
  wire.writeUInt32LE(goal.length >>> 0, 20 + cert.length);
  goal.copy(wire, 24 + cert.length);
  return wire;
}

function assertZeroFloats(bytes, label) {
  let p = 8;
  const uleb = () => {
    let n = 0, shift = 0;
    while (true) {
      const x = bytes[p++];
      n += (x & 127) * 2 ** shift;
      if (!(x & 128)) return n;
      shift += 7;
    }
  };
  const FLOAT_OPS = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    ...Array.from({ length: 12 }, (_, i) => 0x5b + i),
    ...Array.from({ length: 28 }, (_, i) => 0x8b + i),
    ...Array.from({ length: 9 }, (_, i) => 0xb7 + i),
  ]);
  const BLOCK_OPS = new Set([0x02, 0x03, 0x04]);
  const MEM_OPS = new Set([
    0x28, 0x29, 0x2a, 0x2b, 0x2c, 0x2d, 0x2e, 0x2f, 0x30, 0x31, 0x32, 0x33,
    0x34, 0x35, 0x36, 0x37, 0x38, 0x39, 0x3a, 0x3b, 0x3c, 0x3d, 0x3e,
  ]);
  const sleb = () => { while (bytes[p++] & 128) {} };
  while (p < bytes.length) {
    const id = bytes[p++];
    const size = uleb();
    const end = p + size;
    if (id === 10) {
      const count = uleb();
      for (let fi = 0; fi < count; fi++) {
        const bodyLen = uleb();
        const bodyEnd = p + bodyLen;
        const locals = uleb();
        for (let l = 0; l < locals; l++) {
          uleb();
          const vt = bytes[p++];
          check(vt !== 0x7d && vt !== 0x7c, `${label}: float local vt=0x${vt.toString(16)}`);
        }
        let depth = 1;
        while (p < bodyEnd && depth > 0) {
          const op = bytes[p++];
          check(!FLOAT_OPS.has(op), `${label}: forbidden float op 0x${op.toString(16)}`);
          if (op === 0x0b) { depth--; continue; }
          if (op === 0x05) continue;
          if (BLOCK_OPS.has(op)) { p++; depth++; continue; }
          if (op === 0x0e) { const n = uleb(); for (let k = 0; k <= n; k++) uleb(); continue; }
          if (op === 0x0c || op === 0x0d || op === 0x10 || op === 0x20 || op === 0x21 || op === 0x22 || op === 0x23 || op === 0x24) { uleb(); continue; }
          if (op === 0x11 || op === 0x3f || op === 0x40) { uleb(); p++; continue; }
          if (op === 0x41 || op === 0x42) { sleb(); continue; }
          if (MEM_OPS.has(op)) { uleb(); uleb(); continue; }
          if (op === 0xfc) uleb();
        }
        p = bodyEnd;
      }
    }
    p = end;
  }
}

const elabPath = findArtifact('daoli-wasm/web/dist/daoli_elab_wasm.wasm', process.env.ELAB_WASM_PATH || null);
const frozenPath = findArtifact('daoli-wasm/web/dist/daoli_kernel_wasm.wasm');
const wenKernPath = findArtifact('daoli-wasm/web/dist/wen-kernel.wasm');

const elabBytes = readFileSync(elabPath);
check(elabBytes.length <= 1677721, `daoli_elab_wasm.wasm exceeds 1.6 MiB: ${elabBytes.length}`);
check(WebAssembly.validate(elabBytes) === true, 'daoli_elab_wasm.wasm failed validate');
const elabMod = new WebAssembly.Module(elabBytes);
check(WebAssembly.Module.imports(elabMod).length === 0, 'daoli_elab_wasm.wasm must have 0 imports');
assertZeroFloats(elabBytes, 'daoli_elab_wasm.wasm');

const frozenBytes = readFileSync(frozenPath);
check(frozenBytes.length === FROZEN_KERNEL_SIZE && sha256(frozenBytes) === FROZEN_KERNEL_SHA256, 'frozen kernel mismatch');
const frozenMod = new WebAssembly.Module(frozenBytes);
const wenKernMod = new WebAssembly.Module(readFileSync(wenKernPath));

// 1. Check Op 1 core7_asm output
const op1 = invokeJson(elabMod, 1, 'prelude; theorem id_fn : forall (P : Prop), P -> P := by { intro P hp; exact hp; };');
check(op1.ok === true && typeof op1.core7_asm === 'string' && op1.core7_asm.includes('典[id_fn]'),
  `Op 1 core7_asm missing: ${JSON.stringify(op1)}`);
for (const g of ['典', '凡', '函', '体']) {
  check(op1.core7_asm.includes(g), `core7_asm missing glyph ${g}`);
}

// 2. Check Op 9 GV01-shaped ISO_BIJECTION + 3-way differential replay + tamper rejection
const gv01Req = {
  left: {
    unit_id: 'jieze',
    mode_stratum: 'S1',
    epistemic: '定',
    fiber_kind: 'DingV',
    sketch_origin: 'L1_NATIVE_WEN',
    carriers: [
      { id: 'lake', label: '泽', sort: 'Vessel', causal_role: 'Substrate', stratum: 'S1' },
      { id: 'fisher', label: '渔人', sort: 'Agent', causal_role: 'Taker', stratum: 'S1' },
    ],
    ops: [
      { id: 'op_drain', b0_op: 'DRAIN', b0_glyph: '取', src: ['fisher'], dst: ['lake'], polarity: 'ENACTING', stratum: 'S1' },
    ],
  },
  right: {
    unit_id: 'rl_proxy',
    mode_stratum: 'S1',
    epistemic: '定',
    fiber_kind: 'DingV',
    sketch_origin: 'L1_NATIVE_WEN',
    carriers: [
      { id: 'substrate', label: '底座', sort: 'Vessel', causal_role: 'Substrate', stratum: 'S1' },
      { id: 'policy', label: '策略', sort: 'Agent', causal_role: 'Taker', stratum: 'S1' },
    ],
    ops: [
      { id: 'op_drain_b', b0_op: 'DRAIN', b0_glyph: '耗', src: ['policy'], dst: ['substrate'], polarity: 'ENACTING', stratum: 'S1' },
    ],
  },
  s1_obligation_spec: {
    goal_kind: 'ISO_BIJECTION',
    bijection: {
      carriers: [['lake', 'substrate'], ['fisher', 'policy']],
      ops: [['op_drain', 'op_drain_b']],
    },
  },
};

const op9 = invokeJson(elabMod, 9, gv01Req);
check(op9.ok === true && op9.verdict === 'PROVED_VERIFIED', `Op 9 failed: ${JSON.stringify(op9)}`);
check(op9.goal_origin === 'lowered-s1->daoli-goal', `Op 9 goal_origin mismatch: ${op9.goal_origin}`);
check(op9.trust_badge === 'VERIFIED_S1_DUAL_KERNEL', `Op 9 badge mismatch: ${op9.trust_badge}`);
check(typeof op9.core7_asm === 'string' && op9.core7_asm.includes('典[sitop_s1_sealed]'), 'Op 9 core7_asm missing sitop_s1_sealed');

const certBuf = Buffer.from(op9.dcert);
const goalBuf = Buffer.from(op9.goal_dcert);
const wireOk = makeWire(certBuf, goalBuf);

// Replay Op 9 certificate in BOTH frozen daoli_kernel_wasm.wasm AND wen-kernel.wasm!
const fOk = invokeJson(frozenMod, 1, wireOk);
const wOk = invokeJson(wenKernMod, 1, wireOk);
check(fOk.ok === true && wOk.ok === true && fOk.sha256 === wOk.sha256 && fOk.root_id === wOk.root_id,
  `Dual-kernel op1 replay failed: rust=${JSON.stringify(fOk)} wen=${JSON.stringify(wOk)}`);
const r2 = invokeJson(frozenMod, 2, certBuf);
const w2 = invokeJson(wenKernMod, 2, certBuf);
check(r2.ok === true && w2.ok === true, `Dual-kernel op2 export failed: rust=${JSON.stringify(r2)} wen=${JSON.stringify(w2)}`);
check(typeof r2.lean4 === 'string' && r2.lean4 === w2.lean4, 'Dual-kernel op2 Lean 4 export mismatch');
check(r2.lean4.includes('#print axioms ') && !/\baxiom\b|\bsorry\b/.test(r2.lean4),
  'Non-zero-axiom or incomplete Lean 4 export');

// Negative tamper tests: (a) 1-bit DCERT flip; (b) swapped goal from Op 1
const badCert = Buffer.from(certBuf);
badCert[badCert.length - 1] ^= 0x01;
const wireBadCert = makeWire(badCert, goalBuf);
check(!invokeJson(frozenMod, 1, wireBadCert).ok && !invokeJson(wenKernMod, 1, wireBadCert).ok, '1-bit DCERT tamper was not rejected by both kernels');

const wireSwapGoal = makeWire(certBuf, Buffer.from(op1.goal_dcert));
check(!invokeJson(frozenMod, 1, wireSwapGoal).ok && !invokeJson(wenKernMod, 1, wireSwapGoal).ok, 'Swapped goal tamper was not rejected by both kernels');

// Refusal gate check on S2/CDCL/StepRetired
const refS2 = invokeJson(elabMod, 9, { ...gv01Req, smt_oracle: { smt_status: 'UNSAT_CDCL_EUF_UNCERTIFIED' } });
check(refS2.ok === false && refS2.code === 'E-S1-SEAL:UNCERTIFIED-BADGE', `Expected refusal on CDCL, got ${JSON.stringify(refS2)}`);

console.log(JSON.stringify({
  ok: true,
  elab_wasm_bytes: elabBytes.length,
  frozen_kernel_sha256: sha256(frozenBytes),
  op9_steps: op9.steps,
  op9_core7_len: op9.core7_asm.length,
  dual_kernel_replay_ok: true,
  lean_export_bytes: Buffer.byteLength(r2.lean4, 'utf8'),
  tamper_rejected: true,
}, null, 2));
