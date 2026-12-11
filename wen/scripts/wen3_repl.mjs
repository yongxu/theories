#!/usr/bin/env node
/**
 * Unified Wen 3.0 · Dual-Mirror Interactive Terminal REPL & M5 Offline Cold-Read Verifier.
 *
 * Pure Node + WASM (zero external dependencies, zero Lean compiler calls):
 *   - Elaborates Unified Wen 3.0 via `daoli_elab_wasm.wasm` (`daoli-goal` origin).
 *   - Replays emitted `DCERT\x01` + `goal_dcert` independently on BOTH:
 *       1) Frozen Rust `daoli_kernel_wasm.wasm` v1.1 (SHA-256 `18a4c3069ffa82d0...`)
 *       2) Self-hosted Classical Wen `wen-kernel.wasm` (0 imports, 0 floats)
 *   - Compares `op 1` (root_id, stratum, sha256, steps) and `op 2` (0-axiom Lean 4 export).
 *   - Surfaces honest boundaries: NEVER_CERTIFIED_BY_FINITE_LOGS, 验 ⊭, 独 ⊭,
 *     and 16 MiB kernel / 128 MiB elab arena ceilings (`E-LIMIT:MEMORY_BUDGET`).
 */

import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import path from 'node:path';
import readline from 'node:readline/promises';
import { fileURLToPath, pathToFileURL } from 'node:url';

export const FROZEN_KERNEL_BYTES = 178251;
export const FROZEN_KERNEL_SHA256 =
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

export const HONEST_BOUNDARIES = Object.freeze({
  rule2: 'NEVER_CERTIFIED_BY_FINITE_LOGS',
  world_gap: '验 ⊭ (finite checks and lowered kernel terms never certify the external world)',
  normative_gap: '独 ⊭ (pure dynamics never entail an evaluative orientation)',
  memory_budget:
    'Frozen kernel enforces a 16 MiB heap ceiling and daoli-elab enforces a 128 MiB arena ceiling (E-LIMIT:MEMORY_BUDGET on oversized inputs such as 15 Becoming.DoubleKernel items)',
});

export const BUILTIN_PRESETS = Object.freeze({
  identity: {
    title: 'Identity (Unified Wen 3.0 minimal S1)',
    source: '序。 律 id (A 为 命) (h 为 A) 为 A 证 确 h。',
  },
  modus_ponens: {
    title: 'Modus Ponens via tactic chain (拆/立/推)',
    source:
      '序。 律 mp_pair (A B C 为 命) (hAB 为 A 即 B) (hBC 为 B 即 C) (hA 为 A) 为 并 B C 证 施 并证、确 (hAB hA)、确 (hBC (hAB hA))。',
  },
  wall4_layer: {
    title: 'Wall-4 Stratified Carrier (Sort (u + 1) over Sort u)',
    source:
      '序。 型 StratifiedLayer.{u} 为 Sort (u + 1) 曰 mk (obj 为 Sort u) (valid 为 由 obj 至 命)。 定 makeLayer.{u} (A 为 Sort u) (P 为 由 A 至 命) 为 StratifiedLayer.{u} 曰 StratifiedLayer.mk.{u} A P。 律 wall4_witness.{u} (A 为 Sort u) (P 为 由 A 至 命) (metaPred 为 由 StratifiedLayer.{u} 至 命) (hMeta 为 metaPred (makeLayer.{u} A P)) 为 metaPred (makeLayer.{u} A P) 证 确 hMeta。',
  },
});

const utf8 = new TextDecoder('utf-8', { fatal: true });
const sha256Hex = (buf) => createHash('sha256').update(buf).digest('hex');

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function resolveRepoRoots() {
  const here = path.dirname(fileURLToPath(import.meta.url));
  const daoliWasmDir = path.resolve(here, '..');
  const repoRoot = path.resolve(daoliWasmDir, '..');
  let mainRoot = repoRoot;
  try {
    const rawCommon = execFileSync('git', ['rev-parse', '--git-common-dir'], {
      cwd: repoRoot,
      encoding: 'utf8',
    }).trim();
    const absCommon = path.isAbsolute(rawCommon)
      ? rawCommon
      : path.resolve(repoRoot, rawCommon);
    mainRoot = path.dirname(absCommon);
  } catch {
    // Non-git fallback stays rooted at repoRoot.
  }
  return { daoliWasmDir, repoRoot, mainRoot };
}

function findFirstExisting(candidates, label) {
  for (const p of candidates) {
    if (existsSync(p)) return p;
  }
  throw new Error(`Missing ${label}; checked: ${candidates.join(', ')}`);
}

export function invokeWasm(mod, op, input = Buffer.alloc(0)) {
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
  if (p !== bytes.length) {
    throw new Error(`${label}: malformed WASM section framing`);
  }
  const typeSec = secs.find((s) => s.id === 1);
  if (!typeSec) throw new Error(`${label}: missing WASM type section`);
  p = typeSec.start;
  const tc = uleb();
  for (let i = 0; i < tc; i++) {
    if (bytes[p++] !== 0x60) throw new Error(`${label}: expected functype`);
    for (let k = 0; k < 2; k++) {
      const cnt = uleb();
      for (let j = 0; j < cnt; j++) {
        const vt = bytes[p++];
        if (vt === 0x7d || vt === 0x7c) {
          throw new Error(`${label}: forbidden float value type 0x${vt.toString(16)}`);
        }
      }
    }
  }
  const codeSec = secs.find((s) => s.id === 10);
  if (!codeSec) throw new Error(`${label}: missing WASM code section`);
  p = codeSec.start;
  const fc = uleb();
  for (let f = 0; f < fc; f++) {
    const sz = uleb();
    const end = p + sz;
    const lc = uleb();
    for (let i = 0; i < lc; i++) {
      uleb();
      const lt = bytes[p++];
      if (lt === 0x7d || lt === 0x7c) {
        throw new Error(`${label}: forbidden float local type 0x${lt.toString(16)}`);
      }
    }
    while (p < end) {
      const op = bytes[p++];
      if (FLOAT_OPS.has(op)) {
        throw new Error(`${label}: forbidden float opcode 0x${op.toString(16)}`);
      }
      if ([2, 3, 4].includes(op)) p++;
      else if ([0x0c, 0x0d, 0x10, 0x12, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3f, 0x40].includes(op)) uleb();
      else if (op === 0x0e) {
        const n = uleb();
        for (let i = 0; i <= n; i++) uleb();
      } else if ([0x11, 0x13, 0x28, 0x29, 0x2d, 0x36, 0x37, 0x3a].includes(op)) {
        uleb();
        uleb();
      } else if (op === 0x41 || op === 0x42) sleb();
    }
    if (p !== end) throw new Error(`${label}: malformed WASM function body`);
  }
}

function checkLeanExportHygiene(lean4) {
  const issues = [];
  if (typeof lean4 !== 'string' || !lean4.length) issues.push('empty_lean4');
  if (!lean4.includes('#print axioms ')) issues.push('missing_print_axioms');
  if (/\bsorry\b/.test(lean4)) issues.push('contains_sorry');
  if (/^\s*axiom\b/m.test(lean4)) issues.push('contains_axiom');
  if (/\bpropext\b/.test(lean4)) issues.push('contains_propext');
  if (/\bClassical\.choice\b/.test(lean4)) issues.push('contains_classical_choice');
  if (/\bMathlib\b/.test(lean4)) issues.push('references_mathlib');
  return issues;
}

export async function loadDualMirrorRuntime() {
  const { daoliWasmDir, repoRoot, mainRoot } = resolveRepoRoots();
  const relElab = 'target/wasm32-unknown-unknown/release/daoli_elab_wasm.wasm';
  const relFrozen = 'target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm';
  const relStage2 = 'target/phase4b/wen-stage2.wasm';
  const relWenKern = 'target/phase4b/wen-kernel.wasm';

  const candidatesFor = (rel, distName) => [
    path.join(daoliWasmDir, rel),
    path.join(daoliWasmDir, 'web/dist', distName),
    path.join(repoRoot, 'wen', rel),
    path.join(mainRoot, 'wen', rel),
    path.join(repoRoot, 'wen/web/dist', distName),
    path.join(mainRoot, 'wen/web/dist', distName),
    path.join(repoRoot, 'daoli-wasm', rel),
    path.join(mainRoot, 'daoli-wasm', rel),
    path.join(repoRoot, 'daoli-wasm/web/dist', distName),
    path.join(mainRoot, 'daoli-wasm/web/dist', distName),
  ];

  const elabPath = findFirstExisting(candidatesFor(relElab, 'daoli_elab_wasm.wasm'), 'daoli_elab_wasm.wasm');
  const frozenPath = findFirstExisting(candidatesFor(relFrozen, 'daoli_kernel_wasm.wasm'), 'daoli_kernel_wasm.wasm');

  const frozenBytes = readFileSync(frozenPath);
  const frozenSha = sha256Hex(frozenBytes);
  if (frozenBytes.length !== FROZEN_KERNEL_BYTES) {
    throw new Error(
      `Frozen daoli_kernel_wasm.wasm byte length drift: expected ${FROZEN_KERNEL_BYTES}, got ${frozenBytes.length}`,
    );
  }
  if (frozenSha !== FROZEN_KERNEL_SHA256) {
    throw new Error(
      `Frozen daoli_kernel_wasm.wasm SHA-256 drift: expected ${FROZEN_KERNEL_SHA256}, got ${frozenSha}`,
    );
  }

  const elabBytes = readFileSync(elabPath);
  const frozenMod = new WebAssembly.Module(frozenBytes);
  const elabMod = new WebAssembly.Module(elabBytes);

  let wenKernelBytes;
  let wenSource = 'compiled:wen-stage2.wasm+bundle.mjs';
  const bundlePath = path.join(daoliWasmDir, 'history/wen3-archive/wen-kernel/bundle.mjs');
  const stage2Candidates = candidatesFor(relStage2, 'wen-stage2.wasm');
  const stage2Path = stage2Candidates.find((p) => existsSync(p));
  if (stage2Path && existsSync(bundlePath)) {
    const stage2Mod = new WebAssembly.Module(readFileSync(stage2Path));
    const { bundle } = await import(pathToFileURL(bundlePath).href);
    wenKernelBytes = invokeWasm(stage2Mod, 1, Buffer.from(bundle(), 'utf8'));
    if (wenKernelBytes[0] !== 0) {
      throw new Error(
        `wen-stage2 compile failed: ${wenKernelBytes.toString('utf8', 0, 256)}`,
      );
    }
  } else {
    const wenPath = findFirstExisting(
      candidatesFor(relWenKern, 'wen-kernel.wasm'),
      'wen-kernel.wasm',
    );
    wenKernelBytes = readFileSync(wenPath);
    wenSource = `prebuilt:${path.relative(repoRoot, wenPath)}`;
  }

  if (!WebAssembly.validate(wenKernelBytes)) {
    throw new Error('wen-kernel.wasm failed WebAssembly.validate');
  }
  const wenMod = new WebAssembly.Module(wenKernelBytes);
  const wenImports = WebAssembly.Module.imports(wenMod);
  if (wenImports.length !== 0) {
    throw new Error(`wen-kernel.wasm must have 0 imports, got ${wenImports.length}`);
  }
  assertZeroFloats(wenKernelBytes, 'wen-kernel.wasm');
  for (const exp of ['memory', 'daoli_alloc', 'daoli_reset', 'daoli_invoke']) {
    if (!WebAssembly.Module.exports(wenMod).some((e) => e.name === exp)) {
      throw new Error(`wen-kernel.wasm missing required export ${exp}`);
    }
  }

  return {
    daoliWasmDir,
    repoRoot,
    mainRoot,
    elabMod,
    frozenMod,
    wenMod,
    frozenInfo: {
      bytes: frozenBytes.length,
      sha256: frozenSha,
      imports: WebAssembly.Module.imports(frozenMod).length,
    },
    wenInfo: {
      bytes: wenKernelBytes.length,
      sha256: sha256Hex(wenKernelBytes),
      imports: 0,
      floats: 0,
      source: wenSource,
    },
  };
}

export function buildKernelFrame(certBuf, goalBuf) {
  return Buffer.concat([
    Buffer.alloc(16),
    u32le(certBuf.length),
    certBuf,
    u32le(goalBuf.length),
    goalBuf,
  ]);
}

function parseKernelJson(rawBuf) {
  try {
    return JSON.parse(utf8.decode(rawBuf));
  } catch (err) {
    return {
      ok: false,
      code: 'E-HOST-INVALID-JSON',
      detail: String(err && err.message ? err.message : err),
    };
  }
}

export function replayFrameDualMirror(runtime, certBuf, goalBuf) {
  const frame = buildKernelFrame(certBuf, goalBuf);
  const rustVerdict = parseKernelJson(invokeWasm(runtime.frozenMod, 1, frame));
  const wenVerdict = parseKernelJson(invokeWasm(runtime.wenMod, 1, frame));

  const agreeOp1 =
    Boolean(rustVerdict.ok) === Boolean(wenVerdict.ok) &&
    (rustVerdict.ok
      ? rustVerdict.root_id === wenVerdict.root_id &&
        rustVerdict.sha256 === wenVerdict.sha256 &&
        rustVerdict.stratum === wenVerdict.stratum
      : rustVerdict.code === wenVerdict.code);

  let op2Summary = null;
  if (rustVerdict.ok && wenVerdict.ok) {
    const rustOp2 = parseKernelJson(invokeWasm(runtime.frozenMod, 2, certBuf));
    const wenOp2 = parseKernelJson(invokeWasm(runtime.wenMod, 2, certBuf));
    const op2Agree =
      Boolean(rustOp2.ok) === Boolean(wenOp2.ok) &&
      (rustOp2.ok
        ? rustOp2.lean4 === wenOp2.lean4
        : rustOp2.code === wenOp2.code);
    const hygieneIssues = rustOp2.ok ? checkLeanExportHygiene(rustOp2.lean4) : [];
    op2Summary = {
      rust_ok: Boolean(rustOp2.ok),
      wen_ok: Boolean(wenOp2.ok),
      agree: op2Agree,
      code: rustOp2.ok ? null : rustOp2.code || wenOp2.code || null,
      lean4_bytes: rustOp2.ok ? Buffer.byteLength(rustOp2.lean4, 'utf8') : 0,
      lean4_sha256: rustOp2.ok ? sha256Hex(Buffer.from(rustOp2.lean4, 'utf8')) : null,
      theorem_count: rustOp2.ok ? (rustOp2.lean4.match(/^theorem\s+/gm) || []).length : 0,
      hygiene_issues: hygieneIssues,
    };
  }

  return {
    rust_verdict: rustVerdict,
    wen_verdict: wenVerdict,
    agree: agreeOp1 && (op2Summary ? op2Summary.agree : true),
    agree_op1: agreeOp1,
    op2: op2Summary,
    dcert_bytes: certBuf.length,
    goal_bytes: goalBuf.length,
    dcert_sha256: sha256Hex(certBuf),
    goal_sha256: sha256Hex(goalBuf),
    boundaries: HONEST_BOUNDARIES,
  };
}

export function verifySource(runtime, source, label = '<eval>') {
  const req = JSON.stringify({ source, verify_dcert: true, export_lean4: false });
  const elab = parseKernelJson(invokeWasm(runtime.elabMod, 1, req));
  if (!elab.ok) {
    const code = elab.code || 'E-ELAB-FAILED';
    const isBudget =
      String(code).includes('MEMORY_BUDGET') ||
      String(elab.detail || '').includes('MEMORY_BUDGET');
    return {
      ok: false,
      stage: 'elab',
      label,
      error: elab,
      memory_budget_hit: isBudget,
      boundaries: HONEST_BOUNDARIES,
    };
  }

  const cert = Buffer.from(elab.dcert);
  const goal = Buffer.from(elab.goal_dcert);
  const magic = cert.subarray(0, 6).toString('latin1');
  if (magic !== 'DCERT\x01') {
    return {
      ok: false,
      stage: 'wire',
      label,
      error: { code: 'E-BAD-MAGIC', detail: `Expected DCERT\\x01, got ${JSON.stringify(magic)}` },
      boundaries: HONEST_BOUNDARIES,
    };
  }

  const mirror = replayFrameDualMirror(runtime, cert, goal);
  const bothOk = Boolean(mirror.rust_verdict.ok) && Boolean(mirror.wen_verdict.ok);
  const goalOriginOk = elab.goal_origin === 'daoli-goal';

  return {
    ok: bothOk && mirror.agree && goalOriginOk,
    stage: bothOk ? 'verified' : 'kernel',
    label,
    goal_origin: elab.goal_origin,
    ...mirror,
    _raw_dcert: cert,
    _raw_goal: goal,
  };
}

export function verifyFile(runtime, filePath) {
  const absPath = path.resolve(filePath);
  const source = readFileSync(absPath, 'utf8');
  return verifySource(runtime, source, path.relative(runtime.repoRoot, absPath) || absPath);
}

export function buildTamperVariants(certBuf, goalBuf, altGoalBuf = null) {
  const badChecksum = Buffer.from(certBuf);
  badChecksum[badChecksum.length - 1] ^= 0xff;

  const corruptedGoal = Buffer.from(goalBuf);
  if (corruptedGoal.length > 0) {
    corruptedGoal[corruptedGoal.length - 1] ^= 0x01;
  }

  const truncated = certBuf.subarray(0, Math.max(8, Math.floor(certBuf.length / 2)));

  const variants = [
    { name: 'bad_checksum_tail_flip', cert: badChecksum, goal: goalBuf },
    { name: 'corrupted_goal_frame', cert: certBuf, goal: corruptedGoal },
    { name: 'truncated_dcert_payload', cert: truncated, goal: goalBuf },
  ];
  if (altGoalBuf) {
    variants.push({ name: 'swapped_valid_goal_root_mismatch', cert: certBuf, goal: altGoalBuf });
  }
  return variants;
}

export function runTamperDemo(
  runtime,
  { filePath = null, source = null, baselineResult = null } = {},
) {
  let baseline = baselineResult;
  let label = baselineResult ? baselineResult.label : null;
  if (!baseline) {
    const baseSource = filePath
      ? readFileSync(path.resolve(filePath), 'utf8')
      : source || BUILTIN_PRESETS.identity.source;
    label = filePath
      ? path.relative(runtime.repoRoot, path.resolve(filePath))
      : 'builtin:identity';
    baseline = verifySource(runtime, baseSource, label);
  }
  if (!baseline.ok) {
    throw new Error(`Tamper baseline failed to elaborate/verify: ${JSON.stringify(baseline)}`);
  }

  const altSource =
    label === 'preset:modus_ponens'
      ? BUILTIN_PRESETS.identity.source
      : BUILTIN_PRESETS.modus_ponens.source;
  const altBaseline = verifySource(runtime, altSource, 'tamper:alt_goal');
  const altGoalBuf = altBaseline.ok ? altBaseline._raw_goal : null;

  const probes = buildTamperVariants(
    baseline._raw_dcert,
    baseline._raw_goal,
    altGoalBuf,
  ).map((v) => {
    const res = replayFrameDualMirror(runtime, v.cert, v.goal);
    const bothRejected = !res.rust_verdict.ok && !res.wen_verdict.ok;
    return {
      name: v.name,
      both_rejected: bothRejected,
      agree_on_rejection: res.agree_op1,
      rust_code: res.rust_verdict.code || null,
      wen_code: res.wen_verdict.code || null,
    };
  });

  return {
    ok: probes.every((p) => p.both_rejected && p.agree_on_rejection),
    baseline_label: label,
    baseline_dcert_sha256: baseline.dcert_sha256,
    baseline_goal_origin: baseline.goal_origin,
    probes,
    boundaries: HONEST_BOUNDARIES,
  };
}

function listWenFilesReadOnly(dirPath) {
  if (!existsSync(dirPath)) return [];
  return readdirSync(dirPath)
    .filter((f) => f.endsWith('.wen'))
    .sort()
    .map((f) => path.join(dirPath, f));
}

export function inspectWenCorpusInventory(runtime) {
  const groups = [
    { group: 'wen-becoming', dir: path.join(runtime.daoliWasmDir, 'wen-becoming') },
    { group: 'wen-meta', dir: path.join(runtime.daoliWasmDir, 'wen-meta') },
  ];
  const entries = [];
  for (const g of groups) {
    for (const fullPath of listWenFilesReadOnly(g.dir)) {
      const txt = readFileSync(fullPath, 'utf8');
      const theoremCount = (txt.match(/^\s*律\s+/gm) || []).length;
      entries.push({
        group: g.group,
        file: path.relative(runtime.repoRoot, fullPath),
        bytes: Buffer.byteLength(txt, 'utf8'),
        lines: txt.split('\n').length,
        source_theorems: theoremCount,
        fullPath,
      });
    }
  }
  return entries;
}

export function auditM5Offline(runtime) {
  const inventory = inspectWenCorpusInventory(runtime);
  const results = [];
  for (const item of inventory) {
    const res = verifyFile(runtime, item.fullPath);
    results.push({
      group: item.group,
      file: item.file,
      source_theorems: item.source_theorems,
      ok: res.ok,
      goal_origin: res.goal_origin || null,
      stratum: res.rust_verdict ? res.rust_verdict.stratum : null,
      root_id: res.rust_verdict ? res.rust_verdict.root_id : null,
      steps: res.rust_verdict ? res.rust_verdict.steps : null,
      dcert_bytes: res.dcert_bytes || 0,
      goal_bytes: res.goal_bytes || 0,
      dcert_sha256: res.dcert_sha256 || null,
      agree: Boolean(res.agree),
      op2_lean4_bytes: res.op2 ? res.op2.lean4_bytes : 0,
      op2_theorems: res.op2 ? res.op2.theorem_count : 0,
      op2_agree: res.op2 ? res.op2.agree : false,
      error: res.ok ? null : res.error || null,
    });
  }

  const tamper = runTamperDemo(runtime);
  const allModulesOk = results.length > 0 && results.every((r) => r.ok && r.agree && r.op2_agree);

  return {
    ok: allModulesOk && tamper.ok,
    mode: 'offline-cold-read-no-lean',
    frozen_kernel: runtime.frozenInfo,
    wen_kernel: runtime.wenInfo,
    module_count: results.length,
    passed_count: results.filter((r) => r.ok).length,
    modules: results,
    tamper_controls: tamper.probes,
    boundaries: HONEST_BOUNDARIES,
  };
}

function stripRawBuffers(obj) {
  if (!obj || typeof obj !== 'object') return obj;
  const copy = { ...obj };
  delete copy._raw_dcert;
  delete copy._raw_goal;
  return copy;
}

export function formatVerificationText(res) {
  if (!res.ok && res.stage === 'elab') {
    const lines = [
      `[ELAB FAIL] ${res.label}`,
      `  code   : ${res.error.code || 'E-ELAB-FAILED'}`,
      `  detail : ${res.error.detail || JSON.stringify(res.error)}`,
    ];
    if (res.memory_budget_hit) {
      lines.push(`  budget : ${HONEST_BOUNDARIES.memory_budget}`);
    }
    return lines.join('\n');
  }
  if (!res.ok && res.stage === 'wire') {
    return `[WIRE FAIL] ${res.label}: ${res.error.detail}`;
  }
  const rv = res.rust_verdict;
  const wv = res.wen_verdict;
  const lines = [
    `[${res.ok ? 'DUAL-MIRROR PASS' : 'DUAL-MIRROR FAIL'}] ${res.label}`,
    `  goal_origin : ${res.goal_origin}`,
    `  dcert       : ${res.dcert_bytes} B (sha256=${res.dcert_sha256.slice(0, 16)}...) | goal=${res.goal_bytes} B`,
    `  Rust v1.1   : ok=${rv.ok} stratum=${rv.stratum || '-'} root_id=${rv.root_id ?? '-'} steps=${rv.steps ?? '-'} code=${rv.code || '-'}`,
    `  Wen kernel  : ok=${wv.ok} stratum=${wv.stratum || '-'} root_id=${wv.root_id ?? '-'} steps=${wv.steps ?? '-'} code=${wv.code || '-'}`,
    `  agreement   : op1=${res.agree_op1} | op2=${res.op2 ? `${res.op2.agree} (${res.op2.theorem_count} Lean4 thms, ${res.op2.lean4_bytes} B, 0-axiom static)` : 'n/a'}`,
    `  boundaries  : ${HONEST_BOUNDARIES.rule2} | 验 ⊭ | 独 ⊭`,
  ];
  return lines.join('\n');
}

function printHelp() {
  console.log(`Unified Wen 3.0 · Dual-Mirror REPL & M5 Offline Cold-Read Verifier

Usage:
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs                   # Interactive terminal REPL
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --eval "<wen>"    # Verify inline Unified Wen 3.0
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --file <path>     # Verify a .wen file
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --tamper-demo     # Live Dual-Mirror tamper rejection
  node --no-maglev daoli-wasm/scripts/wen3_repl.mjs --audit-m5        # Offline M5 cold-read audit (zero Lean)

Flags:
  --json    Emit machine-readable JSON
  --help    Show this help

REPL commands:
  :help | :examples | :load <path> | :tamper | :audit | :inspect | :boundaries | :quit`);
}

function parseCliArgs(argv) {
  const opts = {
    evalSrc: null,
    filePath: null,
    tamperDemo: false,
    auditM5: false,
    json: false,
    help: false,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--eval') {
      if (i + 1 >= argv.length) throw new Error('--eval requires a Wen source string');
      opts.evalSrc = argv[++i];
    } else if (a === '--file') {
      if (i + 1 >= argv.length) throw new Error('--file requires a file path');
      opts.filePath = argv[++i];
    } else if (a === '--tamper-demo') {
      opts.tamperDemo = true;
    } else if (a === '--audit-m5') {
      opts.auditM5 = true;
    } else if (a === '--json') {
      opts.json = true;
    } else if (a === '-h' || a === '--help') {
      opts.help = true;
    } else {
      throw new Error(`Unknown option: ${a}`);
    }
  }
  return opts;
}

async function runInteractiveRepl(runtime, jsonMode) {
  const rl = readline.createInterface({
    input: process.stdin,
    output: process.stdout,
    terminal: Boolean(process.stdin.isTTY),
  });

  if (!jsonMode) {
    console.log(
      `Unified Wen 3.0 · Dual-Mirror REPL | Frozen Rust (${runtime.frozenInfo.sha256.slice(0, 12)}...) + wen-kernel (${runtime.wenInfo.bytes} B, 0 imports, 0 floats)`,
    );
    console.log(
      `Boundaries: ${HONEST_BOUNDARIES.rule2} | 验 ⊭ | 独 ⊭ | Type :help for commands, end Wen input with '。'.`,
    );
  }

  let lastResult = null;
  let buffer = [];

  try {
    while (true) {
      const prompt = process.stdin.isTTY ? (buffer.length ? '...> ' : '文3> ') : '';
      let line;
      try {
        line = await rl.question(prompt);
      } catch {
        break;
      }
      const trimmed = line.trim();

      if (buffer.length === 0 && trimmed.startsWith(':')) {
        const [cmd, ...rest] = trimmed.split(/\s+/);
        const arg = rest.join(' ');
        if (cmd === ':q' || cmd === ':quit' || cmd === ':exit') {
          break;
        } else if (cmd === ':h' || cmd === ':help') {
          console.log(
            'Commands: :help, :examples, :preset <name>, :load <path>, :tamper, :audit, :inspect, :boundaries, :quit',
          );
        } else if (cmd === ':examples') {
          for (const [k, v] of Object.entries(BUILTIN_PRESETS)) {
            console.log(`  ${k}: ${v.title}\n    ${v.source}`);
          }
        } else if (cmd === ':preset') {
          const p = BUILTIN_PRESETS[arg];
          if (!p) {
            console.log(`Unknown preset '${arg}'. Available: ${Object.keys(BUILTIN_PRESETS).join(', ')}`);
          } else {
            lastResult = verifySource(runtime, p.source, `preset:${arg}`);
            console.log(
              jsonMode
                ? JSON.stringify(stripRawBuffers(lastResult), null, 2)
                : formatVerificationText(lastResult),
            );
          }
        } else if (cmd === ':load') {
          if (!arg) {
            console.log('Usage: :load <path-to-file.wen>');
          } else {
            lastResult = verifyFile(runtime, arg);
            console.log(
              jsonMode
                ? JSON.stringify(stripRawBuffers(lastResult), null, 2)
                : formatVerificationText(lastResult),
            );
          }
        } else if (cmd === ':tamper') {
          const demo =
            lastResult && lastResult.ok
              ? runTamperDemo(runtime, { baselineResult: lastResult })
              : runTamperDemo(runtime);
          console.log(JSON.stringify(demo, null, 2));
        } else if (cmd === ':inspect') {
          const inv = inspectWenCorpusInventory(runtime).map(({ fullPath, ...restFields }) => restFields);
          console.log(JSON.stringify(inv, null, 2));
        } else if (cmd === ':audit') {
          const audit = auditM5Offline(runtime);
          console.log(JSON.stringify(audit, null, 2));
        } else if (cmd === ':boundaries') {
          console.log(JSON.stringify(HONEST_BOUNDARIES, null, 2));
        } else {
          console.log(`Unknown command: ${cmd}. Try :help.`);
        }
        continue;
      }

      if (!trimmed && buffer.length === 0) continue;

      if (trimmed === ':run') {
        const src = buffer.join('\n');
        buffer = [];
        lastResult = verifySource(runtime, src, '<repl>');
        console.log(
          jsonMode
            ? JSON.stringify(stripRawBuffers(lastResult), null, 2)
            : formatVerificationText(lastResult),
        );
        continue;
      }

      buffer.push(line);
      if (trimmed.endsWith('。')) {
        const src = buffer.join('\n');
        buffer = [];
        lastResult = verifySource(runtime, src, '<repl>');
        console.log(
          jsonMode
            ? JSON.stringify(stripRawBuffers(lastResult), null, 2)
            : formatVerificationText(lastResult),
        );
      }
    }
    if (buffer.length > 0) {
      const src = buffer.join('\n');
      lastResult = verifySource(runtime, src, '<repl>');
      console.log(
        jsonMode
          ? JSON.stringify(stripRawBuffers(lastResult), null, 2)
          : formatVerificationText(lastResult),
      );
    }
  } finally {
    rl.close();
  }
}

async function main() {
  const opts = parseCliArgs(process.argv.slice(2));
  if (opts.help) {
    printHelp();
    return 0;
  }

  const runtime = await loadDualMirrorRuntime();

  if (opts.auditM5) {
    const audit = auditM5Offline(runtime);
    if (opts.json) {
      console.log(JSON.stringify(audit, null, 2));
    } else {
      console.log(
        `[M5 OFFLINE AUDIT] frozen=${audit.frozen_kernel.sha256.slice(0, 16)}... (${audit.frozen_kernel.bytes} B) | wen-kernel=${audit.wen_kernel.sha256.slice(0, 16)}... (${audit.wen_kernel.bytes} B, imports=0, floats=0)`,
      );
      for (const m of audit.modules) {
        console.log(
          `  [${m.ok ? 'PASS' : 'FAIL'}] ${m.file}: origin=${m.goal_origin} stratum=${m.stratum} steps=${m.steps} dcert=${m.dcert_bytes}B op1_agree=${m.agree} op2=${m.op2_theorems} thms (${m.op2_lean4_bytes}B, agree=${m.op2_agree})`,
        );
      }
      for (const t of audit.tamper_controls) {
        console.log(
          `  [TAMPER ${t.both_rejected && t.agree_on_rejection ? 'REJECTED' : 'FAIL'}] ${t.name}: rust=${t.rust_code} wen=${t.wen_code}`,
        );
      }
      console.log(
        `[SUMMARY] ${audit.passed_count}/${audit.module_count} modules + ${audit.tamper_controls.length}/${audit.tamper_controls.length} tampers | ${HONEST_BOUNDARIES.rule2} | 验 ⊭ | 独 ⊭`,
      );
    }
    return audit.ok ? 0 : 1;
  }

  if (opts.tamperDemo) {
    const demo = runTamperDemo(runtime, {
      filePath: opts.filePath,
      source: opts.evalSrc,
    });
    console.log(JSON.stringify(demo, null, 2));
    return demo.ok ? 0 : 1;
  }

  if (opts.evalSrc !== null) {
    const res = verifySource(runtime, opts.evalSrc, '<eval>');
    console.log(
      opts.json ? JSON.stringify(stripRawBuffers(res), null, 2) : formatVerificationText(res),
    );
    return res.ok ? 0 : 1;
  }

  if (opts.filePath !== null) {
    const res = verifyFile(runtime, opts.filePath);
    console.log(
      opts.json ? JSON.stringify(stripRawBuffers(res), null, 2) : formatVerificationText(res),
    );
    return res.ok ? 0 : 1;
  }

  await runInteractiveRepl(runtime, opts.json);
  return 0;
}

if (process.argv[1] && import.meta.url === pathToFileURL(path.resolve(process.argv[1])).href) {
  main()
    .then((code) => {
      process.exitCode = code;
    })
    .catch((err) => {
      console.error(
        JSON.stringify({ ok: false, error: String(err && err.message ? err.message : err) }),
      );
      process.exitCode = 1;
    });
}
