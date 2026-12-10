#!/usr/bin/env node
// Reusable L3 triangle verification CLI:
//   node --no-maglev daoli-wasm/wen-kernel/triangle_verify.mjs <file.wen> [--out-lean <dir>]
//
// Runs `daoli-elab` + `daoli-goal` on <file.wen>, verifies `op 1` on BOTH
// pure-Wen `wen-kernel.wasm` (compiled via `wen-stage2.wasm`, 0 imports, 0 floats)
// AND frozen Rust `daoli_kernel_wasm.wasm` v1.1, cross-checks `op 2` Lean 4 export
// determinism + static 0-axiom/0-sorry/0-propext/0-Mathlib gates, and prints a
// structured JSON receipt.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { bundle } from './bundle.mjs';

const FROZEN_KERNEL_BYTES = 178251;
const FROZEN_KERNEL_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

const utf8 = new TextDecoder('utf-8', { fatal: true });
const sha256Hex = (buf) => createHash('sha256').update(buf).digest('hex');

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

export function invokeWasm(mod, op, input = Buffer.alloc(0)) {
  const inst = new WebAssembly.Instance(mod).exports;
  inst.daoli_reset();
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

export function assertZeroFloats(bytes, label) {
  let p = 8;
  const uleb = () => {
    let n = 0;
    let shift = 0;
    while (true) {
      const x = bytes[p++];
      n += (x & 127) * 2 ** shift;
      if (!(x & 128)) return n;
      shift += 7;
    }
  };
  const sleb = () => {
    while (bytes[p++] & 128) {}
  };
  const FLOAT_OPS = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    ...Array.from({ length: 12 }, (_, i) => 0x5b + i),
    ...Array.from({ length: 28 }, (_, i) => 0x8b + i),
    ...Array.from({ length: 9 }, (_, i) => 0xb7 + i),
  ]);
  const secs = [];
  while (p < bytes.length) {
    const id = bytes[p++];
    const len = uleb();
    secs.push({ id, start: p, end: p + len });
    p += len;
  }
  assert.equal(p, bytes.length, `${label}: WASM section framing`);
  const typeSec = secs.find((s) => s.id === 1);
  assert.ok(typeSec, `${label}: missing type section`);
  p = typeSec.start;
  const tc = uleb();
  for (let i = 0; i < tc; i++) {
    assert.equal(bytes[p++], 0x60, `${label}: expected functype`);
    const np = uleb();
    for (let j = 0; j < np; j++) {
      const vt = bytes[p++];
      assert.ok(vt !== 0x7d && vt !== 0x7c, `${label}: float param type`);
    }
    const nr = uleb();
    for (let j = 0; j < nr; j++) {
      const vt = bytes[p++];
      assert.ok(vt !== 0x7d && vt !== 0x7c, `${label}: float result type`);
    }
  }
  const codeSec = secs.find((s) => s.id === 10);
  assert.ok(codeSec, `${label}: missing code section`);
  p = codeSec.start;
  const fc = uleb();
  for (let f = 0; f < fc; f++) {
    const sz = uleb();
    const end = p + sz;
    const lc = uleb();
    for (let i = 0; i < lc; i++) {
      uleb();
      const lt = bytes[p++];
      assert.ok(lt !== 0x7d && lt !== 0x7c, `${label}: float local type`);
    }
    while (p < end) {
      const op = bytes[p++];
      assert.ok(!FLOAT_OPS.has(op), `${label}: float opcode 0x${op.toString(16)}`);
      if ([2, 3, 4].includes(op)) p++;
      else if ([0x0c, 0x0d, 0x10, 0x12, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3f, 0x40].includes(op)) uleb();
      else if (op === 0x0e) { const n = uleb(); for (let i = 0; i <= n; i++) uleb(); }
      else if ([0x11, 0x13, 0x28, 0x29, 0x2d, 0x36, 0x37, 0x3a].includes(op)) { uleb(); uleb(); }
      else if (op === 0x41 || op === 0x42) sleb();
    }
    assert.equal(p, end, `${label}: function body framing`);
  }
}

export function loadTriangleModules() {
  const here = path.dirname(fileURLToPath(import.meta.url));
  const daoliWasmDir = path.resolve(here, '..');
  const frozenPath = path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm');
  const elabPath = path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm');
  const stage2Path = path.join(daoliWasmDir, 'target/phase4b/wen-stage2.wasm');

  for (const [label, p] of [['daoli_kernel_wasm.wasm', frozenPath], ['daoli_elab_wasm.wasm', elabPath], ['wen-stage2.wasm', stage2Path]]) {
    assert.ok(existsSync(p), `Missing ${label} at ${p}`);
  }

  const frozenBytes = readFileSync(frozenPath);
  assert.equal(frozenBytes.length, FROZEN_KERNEL_BYTES, 'Frozen daoli_kernel_wasm.wasm byte length drift');
  assert.equal(sha256Hex(frozenBytes), FROZEN_KERNEL_SHA256, 'Frozen daoli_kernel_wasm.wasm SHA-256 drift');
  const frozenMod = new WebAssembly.Module(frozenBytes);
  const elabMod = new WebAssembly.Module(readFileSync(elabPath));
  const stage2Mod = new WebAssembly.Module(readFileSync(stage2Path));

  const wenKernelBytes = invokeWasm(stage2Mod, 1, Buffer.from(bundle(), 'utf8'));
  assert.equal(wenKernelBytes[0], 0, `wen-stage2 compile failed: ${wenKernelBytes.toString('utf8', 0, 512)}`);
  assert.equal(WebAssembly.validate(wenKernelBytes), true, 'wen-kernel.wasm failed WebAssembly.validate');
  const wenMod = new WebAssembly.Module(wenKernelBytes);
  assert.deepEqual(WebAssembly.Module.imports(wenMod), [], 'wen-kernel.wasm must have 0 imports');
  assertZeroFloats(wenKernelBytes, 'wen-kernel.wasm');
  for (const exp of ['memory', 'daoli_alloc', 'daoli_reset', 'daoli_invoke']) {
    assert.ok(
      WebAssembly.Module.exports(wenMod).some((e) => e.name === exp),
      `wen-kernel.wasm missing ABI export ${exp}`,
    );
  }

  return {
    frozenMod,
    frozenBytes,
    elabMod,
    stage2Mod,
    wenMod,
    wenKernelBytes,
    wenKernelSha256: sha256Hex(wenKernelBytes),
  };
}

export function assertLean4Clean(lean4, label) {
  assert.equal(typeof lean4, 'string', `${label}: lean4 must be string`);
  assert.ok(lean4.includes('#print axioms '), `${label}: missing #print axioms`);
  assert.ok(!/\bsorry\b/.test(lean4), `${label}: contains sorry`);
  assert.ok(!/^\s*axiom\b/m.test(lean4), `${label}: contains axiom declaration`);
  assert.ok(!/\bpropext\b/.test(lean4), `${label}: contains propext`);
  assert.ok(!/\bClassical\.choice\b/.test(lean4), `${label}: contains Classical.choice`);
  assert.ok(!/\bMathlib\b/.test(lean4), `${label}: references Mathlib`);
}

export function triangleVerifyFile(wenFilePath, { outLeanDir = null, mods = null } = {}) {
  const m = mods || loadTriangleModules();
  const absWen = path.resolve(wenFilePath);
  const source = readFileSync(absWen, 'utf8');

  const elabRes = JSON.parse(
    utf8.decode(invokeWasm(m.elabMod, 1, JSON.stringify({ source, verify_dcert: true, export_lean4: false }))),
  );
  if (!elabRes.ok) {
    return {
      ok: false,
      stage: 'elab',
      file: wenFilePath,
      error: elabRes,
    };
  }
  assert.equal(elabRes.goal_origin, 'daoli-goal', `${wenFilePath}: expected goal_origin === "daoli-goal", got ${elabRes.goal_origin}`);

  const cert = Buffer.from(elabRes.dcert);
  const goal = Buffer.from(elabRes.goal_dcert);
  const frame = Buffer.concat([Buffer.alloc(16), u32le(cert.length), cert, u32le(goal.length), goal]);

  const frozenOp1 = JSON.parse(utf8.decode(invokeWasm(m.frozenMod, 1, frame)));
  const wenOp1 = JSON.parse(utf8.decode(invokeWasm(m.wenMod, 1, frame)));

  assert.equal(frozenOp1.ok, true, `${wenFilePath}: frozen op 1 failed: ${JSON.stringify(frozenOp1)}`);
  assert.equal(wenOp1.ok, true, `${wenFilePath}: wen-kernel op 1 failed: ${JSON.stringify(wenOp1)}`);
  assert.equal(wenOp1.root_id, frozenOp1.root_id, `${wenFilePath}: root_id mismatch`);
  assert.equal(wenOp1.sha256, frozenOp1.sha256, `${wenFilePath}: sha256 mismatch`);
  assert.equal(wenOp1.stratum, frozenOp1.stratum, `${wenFilePath}: stratum mismatch`);
  assert.equal(wenOp1.steps, frozenOp1.steps, `${wenFilePath}: steps mismatch`);

  const frozenOp2 = JSON.parse(utf8.decode(invokeWasm(m.frozenMod, 2, cert)));
  const wenOp2A = JSON.parse(utf8.decode(invokeWasm(m.wenMod, 2, cert)));
  const wenOp2B = JSON.parse(utf8.decode(invokeWasm(m.wenMod, 2, cert)));

  assert.equal(wenOp2A.ok, frozenOp2.ok, `${wenFilePath}: op 2 ok mismatch`);
  assert.equal(wenOp2A.ok, wenOp2B.ok, `${wenFilePath}: op 2 determinism ok mismatch`);

  let exportInfo;
  let outLeanPath = null;
  if (frozenOp1.stratum === 'S1') {
    assert.equal(frozenOp2.ok, true, `${wenFilePath}: frozen op 2 failed`);
    assert.equal(wenOp2A.ok, true, `${wenFilePath}: wen-kernel op 2 failed`);
    assert.equal(wenOp2A.lean4, wenOp2B.lean4, `${wenFilePath}: wen-kernel op 2 non-deterministic`);
    assert.equal(wenOp2A.lean4, frozenOp2.lean4, `${wenFilePath}: op 2 Lean 4 export mismatch vs frozen kernel`);
    assertLean4Clean(wenOp2A.lean4, wenFilePath);
    const leanBytes = Buffer.byteLength(wenOp2A.lean4, 'utf8');
    const theoremCount = (wenOp2A.lean4.match(/^theorem\s+/gm) || []).length;

    if (outLeanDir) {
      mkdirSync(outLeanDir, { recursive: true });
      const stem = path.basename(absWen, path.extname(absWen));
      outLeanPath = path.join(outLeanDir, `${stem}.lean`);
      writeFileSync(outLeanPath, wenOp2A.lean4, 'utf8');
    }

    exportInfo = {
      ok: true,
      deterministic: true,
      byte_identical: true,
      bytes: leanBytes,
      sha256: sha256Hex(Buffer.from(wenOp2A.lean4, 'utf8')),
      theorem_count: theoremCount,
      zero_axiom_static_check: true,
      out_lean_path: outLeanPath,
    };
  } else {
    assert.equal(frozenOp2.ok, false, `${wenFilePath}: non-S1 op 2 must reject on frozen kernel`);
    assert.equal(wenOp2A.ok, false, `${wenFilePath}: non-S1 op 2 must reject on wen-kernel`);
    assert.equal(wenOp2A.code, frozenOp2.code, `${wenFilePath}: non-S1 op 2 code mismatch`);
    assert.equal(wenOp2B.code, wenOp2A.code, `${wenFilePath}: non-S1 op 2 determinism code mismatch`);
    exportInfo = {
      ok: false,
      deterministic: true,
      byte_identical: true,
      code: wenOp2A.code,
      out_lean_path: null,
    };
  }

  return {
    ok: true,
    file: wenFilePath,
    goal_origin: elabRes.goal_origin,
    dcert_bytes: cert.length,
    goal_dcert_bytes: goal.length,
    dcert_sha256: frozenOp1.sha256,
    wen_kernel: {
      bytes: m.wenKernelBytes.length,
      sha256: m.wenKernelSha256,
      imports: 0,
      floats: 0,
    },
    frozen_kernel: {
      bytes: FROZEN_KERNEL_BYTES,
      sha256: FROZEN_KERNEL_SHA256,
    },
    op1_parity: {
      ok: true,
      root_id: wenOp1.root_id,
      stratum: wenOp1.stratum,
      steps: wenOp1.steps,
      frozen: frozenOp1,
      wen: wenOp1,
    },
    op2_export: exportInfo,
  };
}

function parseArgs(argv) {
  let file = null;
  let outLeanDir = null;
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--out-lean') {
      if (i + 1 >= argv.length) throw new Error('--out-lean requires a directory path');
      outLeanDir = argv[++i];
    } else if (a === '-h' || a === '--help') {
      console.error('Usage: node --no-maglev daoli-wasm/wen-kernel/triangle_verify.mjs <file.wen> [--out-lean <dir>]');
      process.exit(0);
    } else if (a.startsWith('-')) {
      throw new Error(`Unknown option: ${a}`);
    } else if (!file) {
      file = a;
    } else {
      throw new Error(`Unexpected extra argument: ${a}`);
    }
  }
  if (!file) {
    throw new Error('Usage: node --no-maglev daoli-wasm/wen-kernel/triangle_verify.mjs <file.wen> [--out-lean <dir>]');
  }
  return { file, outLeanDir };
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  try {
    const { file, outLeanDir } = parseArgs(process.argv.slice(2));
    const receipt = triangleVerifyFile(file, { outLeanDir });
    console.log(JSON.stringify(receipt, null, 2));
    if (!receipt.ok) process.exitCode = 1;
  } catch (err) {
    console.error(JSON.stringify({ ok: false, error: String(err && err.message ? err.message : err) }, null, 2));
    process.exitCode = 1;
  }
}
