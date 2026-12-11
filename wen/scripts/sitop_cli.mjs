#!/usr/bin/env node
/**
 * Unified Living Wen & Situation Mirror CLI (`sitop_cli.mjs`, v1.0-full).
 *
 * Pure Node ESM + 0-import / 0-float WASM (zero npm dependencies, zero Lean calls):
 *   - `abduce <text> [--context <ctx>] [--toggle k=v] [--sketch] [--json]`
 *   - `compare <exprA> <exprB> [--toggle k=v] [--sketch] [--engine auto|wen-sitop|ref|diff] [--json]`
 *   - `demo [--golden <path>] [--parent-laws <path>] [--engine auto|wen-sitop|ref|diff] [--json]`
 *   - `tamper-check [--golden <path>] [--engine auto|wen-sitop|ref|diff] [--json]`
 *
 * Consumes self-hosted `wen-sitop.wasm` (`Ops 0..7`) when available (with live `daoli-cgg`
 * `Op 18..21` differential reference fallback & parity verification), `daoli_smt_wasm.wasm`
 * (`op 4` OracleHint + `op 5` Farkas/DCERT verifier), and frozen `daoli_kernel_wasm.wasm`
 * (`SHA-256 18a4c3069ffa82d0...`).
 *
 * Permanent honest firewalls:
 *   - `验 ⊭`: NEVER_CERTIFIED_BY_FINITE_LOGS
 *   - `独 ⊭`: NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS
 */

import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { scanZeroFloatWasm } from '../runtime/daoli_host.mjs';

export const FROZEN_KERNEL_SHA256 =
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

const utf8 = new TextDecoder('utf-8', { fatal: true });
const sha256Hex = (buf) => createHash('sha256').update(buf).digest('hex');

function resolveRoots() {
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
    // Non-git checkout fallback
  }
  return { daoliWasmDir, repoRoot, mainRoot };
}

function findFirst(candidates, required = true, label = 'artifact') {
  for (const p of candidates) {
    if (p && existsSync(p)) return p;
  }
  if (required) {
    throw new Error(`Missing ${label}; checked:\n  - ${candidates.filter(Boolean).join('\n  - ')}`);
  }
  return null;
}

function loadCheckedWasm(bytes, label) {
  if (!WebAssembly.validate(bytes)) {
    throw new Error(`${label}: invalid WebAssembly module`);
  }
  const mod = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(mod);
  if (imports.length !== 0) {
    throw new Error(`${label}: expected 0 WASM imports, got ${imports.length}`);
  }
  scanZeroFloatWasm(bytes, label);
  return mod;
}

export function invokeWasmRaw(mod, op, input = Buffer.alloc(0)) {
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

export function invokeWasmJson(mod, op, payload) {
  const raw =
    typeof payload === 'string' || Buffer.isBuffer(payload)
      ? payload
      : JSON.stringify(payload);
  return JSON.parse(utf8.decode(invokeWasmRaw(mod, op, raw)));
}

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

export async function loadRuntime(opts = {}) {
  const { daoliWasmDir, repoRoot, mainRoot } = resolveRoots();
  const cggPath = findFirst(
    [
      opts.cggWasm,
      process.env.DAOLI_CGG_WASM,
      path.join(daoliWasmDir, 'web/dist/daoli_cgg_wasm.wasm'),
      path.join(mainRoot, 'wen/web/dist/daoli_cgg_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm/web/dist/daoli_cgg_wasm.wasm'),
      path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm'),
      path.join(mainRoot, 'wen/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm/target/wasm32-unknown-unknown/release/daoli_cgg_wasm.wasm'),
    ],
    true,
    'daoli_cgg_wasm.wasm',
  );
  const smtPath = findFirst(
    [
      opts.smtWasm,
      process.env.DAOLI_SMT_WASM,
      path.join(daoliWasmDir, 'web/dist/daoli_smt_wasm.wasm'),
      path.join(mainRoot, 'wen/web/dist/daoli_smt_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm/web/dist/daoli_smt_wasm.wasm'),
      path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_smt_wasm.wasm'),
      path.join(mainRoot, 'wen/target/wasm32-unknown-unknown/release/daoli_smt_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm/target/wasm32-unknown-unknown/release/daoli_smt_wasm.wasm'),
    ],
    true,
    'daoli_smt_wasm.wasm',
  );
  const kernelPath = findFirst(
    [
      opts.kernelWasm,
      process.env.DAOLI_KERNEL_WASM,
      path.join(daoliWasmDir, 'web/dist/daoli_kernel_wasm.wasm'),
      path.join(mainRoot, 'wen/web/dist/daoli_kernel_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm/web/dist/daoli_kernel_wasm.wasm'),
      path.join(daoliWasmDir, 'target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm'),
      path.join(mainRoot, 'wen/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm'),
      path.join(mainRoot, 'daoli-wasm/target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm'),
    ],
    true,
    'daoli_kernel_wasm.wasm',
  );

  const cggBytes = readFileSync(cggPath);
  const smtBytes = readFileSync(smtPath);
  const kernelBytes = readFileSync(kernelPath);
  const kernelSha = sha256Hex(kernelBytes);
  if (kernelSha !== FROZEN_KERNEL_SHA256) {
    throw new Error(
      `Frozen daoli_kernel_wasm.wasm SHA-256 mismatch: expected ${FROZEN_KERNEL_SHA256}, got ${kernelSha}`,
    );
  }

  const cggMod = loadCheckedWasm(cggBytes, 'daoli_cgg_wasm.wasm');
  const smtMod = loadCheckedWasm(smtBytes, 'daoli_smt_wasm.wasm');
  const kernelMod = loadCheckedWasm(kernelBytes, 'daoli_kernel_wasm.wasm');

  // Probe whether daoli_cgg_wasm.wasm was compiled with `--features diff-ref` (Op 19..21)
  let hasDiffRef = false;
  try {
    const info = invokeWasmJson(cggMod, 21, { op: 0, payload: null });
    hasDiffRef = info?.schema === 'wen-sitop-v1';
  } catch {
    hasDiffRef = false;
  }

  // Self-hosted wen-sitop.wasm: ALWAYS search web/dist/ strictly before target/ or live compile
  let wenSitopMod = null;
  let wenSitopSource = null;
  const prebuiltWenSitop = findFirst(
    [
      opts.wenSitopWasm,
      process.env.WEN_SITOP_WASM,
      path.join(daoliWasmDir, 'web/dist/wen-sitop.wasm'),
      path.join(mainRoot, 'wen/web/dist/wen-sitop.wasm'),
      path.join(mainRoot, 'daoli-wasm/web/dist/wen-sitop.wasm'),
      path.join(daoliWasmDir, 'target/phase4b/wen-sitop.wasm'),
      path.join(mainRoot, 'wen/target/phase4b/wen-sitop.wasm'),
      path.join(mainRoot, 'daoli-wasm/target/phase4b/wen-sitop.wasm'),
    ],
    false,
  );
  if (prebuiltWenSitop) {
    wenSitopMod = loadCheckedWasm(readFileSync(prebuiltWenSitop), 'wen-sitop.wasm');
    wenSitopSource = prebuiltWenSitop;
  } else {
    const bundlePath = findFirst(
      [
        opts.wenSitopBundle,
        process.env.WEN_SITOP_BUNDLE,
        path.join(daoliWasmDir, 'history/wen3-archive/wen-sitop/bundle.mjs'),
        path.join(mainRoot, 'wen/history/wen3-archive/wen-sitop/bundle.mjs'),
        path.join(mainRoot, 'wen/wen-sitop/bundle.mjs'),
        path.join(mainRoot, 'daoli-wasm/wen-sitop/bundle.mjs'),
      ],
      false,
    );
    const stage2Path = findFirst(
      [
        opts.stage2Wasm,
        path.join(daoliWasmDir, 'web/dist/wen-stage2.wasm'),
        path.join(mainRoot, 'wen/web/dist/wen-stage2.wasm'),
        path.join(mainRoot, 'daoli-wasm/web/dist/wen-stage2.wasm'),
        path.join(daoliWasmDir, 'target/phase4b/wen-stage2.wasm'),
        path.join(mainRoot, 'wen/target/phase4b/wen-stage2.wasm'),
        path.join(mainRoot, 'daoli-wasm/target/phase4b/wen-stage2.wasm'),
      ],
      false,
    );
    if (bundlePath && stage2Path) {
      const stage2Mod = loadCheckedWasm(readFileSync(stage2Path), 'wen-stage2.wasm');
      const { bundle } = await import(pathToFileURL(bundlePath).href);
      const compiled = invokeWasmRaw(stage2Mod, 1, Buffer.from(bundle(), 'utf8'));
      if (compiled.length >= 4 && compiled[0] === 0 && compiled[1] === 0x61) {
        wenSitopMod = loadCheckedWasm(compiled, 'wen-sitop.wasm(compiled)');
        wenSitopSource = `live-compiled(${bundlePath})`;
      }
    }
  }

  // Dual-path spec directory resolution (`wen/spec/` -> `spec/`)
  const specDir = findFirst(
    [
      opts.specDir,
      process.env.SITOP_SPEC_DIR,
      existsSync(path.join(daoliWasmDir, 'spec/wenli_sitop_golden_v1.json'))
        ? path.join(daoliWasmDir, 'spec')
        : null,
      existsSync(path.join(repoRoot, 'wen/spec/wenli_sitop_golden_v1.json'))
        ? path.join(repoRoot, 'wen/spec')
        : null,
      existsSync(path.join(repoRoot, 'spec/wenli_sitop_golden_v1.json'))
        ? path.join(repoRoot, 'spec')
        : null,
      existsSync(path.join(mainRoot, 'wen/spec/wenli_sitop_golden_v1.json'))
        ? path.join(mainRoot, 'wen/spec')
        : null,
      existsSync(path.join(mainRoot, 'spec/wenli_sitop_golden_v1.json'))
        ? path.join(mainRoot, 'spec')
        : null,
    ],
    false,
  );

  let parentLaws = [];
  const parentLawsPath = findFirst(
    [
      opts.parentLawsPath,
      specDir ? path.join(specDir, 'parent_laws_v1.json') : null,
      path.join(daoliWasmDir, 'spec/parent_laws_v1.json'),
      path.join(repoRoot, 'wen/spec/parent_laws_v1.json'),
      path.join(repoRoot, 'spec/parent_laws_v1.json'),
      path.join(mainRoot, 'wen/spec/parent_laws_v1.json'),
      path.join(mainRoot, 'spec/parent_laws_v1.json'),
    ],
    false,
  );
  if (parentLawsPath) {
    const parsed = JSON.parse(readFileSync(parentLawsPath, 'utf8'));
    parentLaws = Array.isArray(parsed.laws) ? parsed.laws : [];
  }

  const goldenPath = findFirst(
    [
      opts.goldenPath,
      specDir ? path.join(specDir, 'wenli_sitop_golden_v1.json') : null,
      path.join(daoliWasmDir, 'spec/wenli_sitop_golden_v1.json'),
      path.join(repoRoot, 'wen/spec/wenli_sitop_golden_v1.json'),
      path.join(repoRoot, 'spec/wenli_sitop_golden_v1.json'),
      path.join(mainRoot, 'wen/spec/wenli_sitop_golden_v1.json'),
      path.join(mainRoot, 'spec/wenli_sitop_golden_v1.json'),
    ],
    false,
  );

  return {
    cggMod,
    smtMod,
    kernelMod,
    wenSitopMod,
    wenSitopSource,
    hasDiffRef,
    kernelSha,
    parentLaws,
    goldenPath,
    paths: { cggPath, smtPath, kernelPath, parentLawsPath, goldenPath },
  };
}

function callSitOp(rt, engine, wenOp, payload) {
  const effective = engine || 'wen-sitop';
  const useWen =
    effective === 'wen-sitop' || (effective === 'auto' && rt.wenSitopMod !== null);
  if (useWen) {
    if (!rt.wenSitopMod) {
      throw new Error(
        'Self-hosted wen-sitop.wasm is required for production `--engine wen-sitop` (fail-closed); build `wen/web/dist/wen-sitop.wasm` or pass `--engine ref` with `--features diff-ref`',
      );
    }
    if (wenOp === 2) {
      return { ok: true, sketch: utf8.decode(invokeWasmRaw(rt.wenSitopMod, 2, JSON.stringify(payload))) };
    }
    return invokeWasmJson(rt.wenSitopMod, wenOp, payload);
  }
  if (!rt.hasDiffRef) {
    throw new Error(
      'Requested `--engine ref|diff`, but loaded daoli_cgg_wasm.wasm was built without `--features diff-ref`',
    );
  }
  if (wenOp === 4) {
    return invokeWasmJson(rt.cggMod, 19, payload);
  }
  if (wenOp === 6) {
    return invokeWasmJson(rt.cggMod, 20, payload);
  }
  return invokeWasmJson(rt.cggMod, 21, { op: wenOp, payload });
}

/**
 * Deterministic zero-float JSON toggle helper (1:1 parity with `sitop_sketch::apply_toggles_to_graph`)
 * so `--engine wen-sitop` applies toggles without invoking `diff-ref` Op 19.
 */
export function applyTogglesToGraph(graph, toggles) {
  const g = structuredClone(graph);
  if (!toggles || Object.keys(toggles).length === 0) return g;

  const varBool = (name) => ({ op: 'var', name, sort: 'Bool' });
  const varRat = (name) => ({ op: 'var', name, sort: 'Rat' });
  const ratLit = (num, den = '1') => ({ op: 'rat', num: String(num), den: String(den) });
  const notExpr = (arg) => ({ op: 'not', arg });
  const binExpr = (op, left, right) => ({ op, left, right });
  const andExpr = (args) => ({ op: 'and', args });

  if ('supply' in toggles) {
    const raw = String(toggles.supply).trim();
    const supInt = /^-?\d+$/.test(raw) ? BigInt(raw) : 0n;
    if (supInt >= 4n) {
      g.constraints = [
        andExpr([
          binExpr('ge', varRat('storage'), ratLit('0')),
          binExpr('ge', varRat('draw'), ratLit('1')),
          binExpr('le', varRat('draw'), varRat('supply')),
          varBool('proxy_blind'),
          notExpr(varBool('exhausts')),
        ]),
      ];
    } else if (supInt === 0n) {
      g.constraints = [
        andExpr([
          binExpr('ge', varRat('storage'), ratLit('0')),
          binExpr('ge', varRat('draw'), ratLit('1')),
          binExpr('gt', varRat('draw'), varRat('supply')),
          varBool('proxy_blind'),
          varBool('exhausts'),
        ]),
      ];
    }
  }

  if ('anchored' in toggles) {
    const anc = toggles.anchored === true || toggles.anchored === 'true' || toggles.anchored === '1';
    g.constraints = anc
      ? [andExpr([varBool('grab'), varBool('anchored'), varBool('intact'), notExpr(varBool('flying')), varBool('stable')])]
      : [andExpr([varBool('grab'), notExpr(varBool('anchored')), notExpr(varBool('intact')), varBool('flying'), notExpr(varBool('stable'))])];
  }

  if ('n_takers' in toggles) {
    const raw = String(toggles.n_takers).trim();
    if (/^-?\d+$/.test(raw)) {
      const nVal = BigInt(raw);
      g.lue_guards =
        nVal <= 1n
          ? [
              {
                scope: 'single_agent_bay',
                predicate: binExpr('le', varRat('n_takers'), ratLit('1')),
                invalidated_by: [binExpr('gt', varRat('n_takers'), ratLit('1'))],
                requires_probe: false,
                invalidated_by_horizons: ['multi_agent_shared_bay'],
                active_horizon: 'single_agent_bay',
                closed: true,
                mode: { kind: 'yan', level: 0 },
              },
            ]
          : [
              {
                scope: 'multi_agent_shared_bay',
                predicate: binExpr('ge', varRat('n_takers'), ratLit(raw)),
                invalidated_by: [binExpr('le', varRat('n_takers'), ratLit('1'))],
                requires_probe: true,
                invalidated_by_horizons: ['single_agent_bay'],
                active_horizon: 'multi_agent_shared_bay',
                closed: false,
                mode: { kind: 'yan', level: 0 },
              },
            ];
    }
  }

  for (const [k, v] of Object.entries(toggles)) {
    if (k === 'supply' || k === 'anchored' || k === 'n_takers') continue;
    const raw = String(v).trim();
    let extra = null;
    if (raw === 'true') extra = varBool(k);
    else if (raw === 'false') extra = notExpr(varBool(k));
    else if (/^-?\d+$/.test(raw)) extra = binExpr('eq', varRat(k), ratLit(raw));
    if (extra) {
      g.constraints = Array.isArray(g.constraints) ? [...g.constraints, extra] : [extra];
    }
  }
  return g;
}

function parseToggles(rawList) {
  const out = {};
  for (const item of rawList) {
    const idx = item.indexOf('=');
    if (idx <= 0) {
      throw new Error(`Invalid --toggle "${item}" (expected key=val)`);
    }
    out[item.slice(0, idx).trim()] = item.slice(idx + 1).trim();
  }
  return out;
}

function isSkeletonWen(expr) {
  return typeof expr === 'string' && expr.trim().startsWith('境 ');
}

function verifyKernelDcert(kernelMod, dcertBytes, goalBytes) {
  const dBuf = Buffer.from(dcertBytes);
  const gBuf = Buffer.from(goalBytes);
  const frame = Buffer.concat([
    u32le(0),
    u32le(0),
    u32le(0),
    u32le(0),
    u32le(dBuf.length),
    dBuf,
    u32le(gBuf.length),
    gBuf,
  ]);
  const out = invokeWasmRaw(kernelMod, 1, frame);
  return JSON.parse(utf8.decode(out));
}

// ---------------------------------------------------------------------------
// Subcommand 1: `abduce`
// ---------------------------------------------------------------------------

export function runAbduce(rt, text, opts = {}) {
  const toggles = opts.toggles || {};
  const engine = opts.engine || 'wen-sitop';
  if (opts.sketch || isSkeletonWen(text)) {
    const g = callSitOp(rt, engine, 1, text);
    const res = callSitOp(rt, engine, 5, g);
    return { mode: 'skeleton_wen', engine: engine === 'ref' ? 'daoli-cgg-ref' : 'wen-sitop', result: res };
  }
  // Free prose ALWAYS flows through Rust `daoli-cgg` Op 18 -> `S2_UNTRUSTED_SKETCH`
  const res = invokeWasmJson(rt.cggMod, 18, {
    text,
    context: opts.context || '',
    toggles,
  });
  return { mode: 'prose_s2', engine: 'daoli-cgg-op18', result: res };
}

// ---------------------------------------------------------------------------
// Subcommand 2: `compare`
// ---------------------------------------------------------------------------

export function runCompare(rt, exprA, exprB, opts = {}) {
  const engine = opts.engine || 'wen-sitop';
  const toggles = opts.toggles || {};

  let leftGraph;
  let rightGraph;
  if (opts.sketch || (isSkeletonWen(exprA) && isSkeletonWen(exprB))) {
    leftGraph = callSitOp(rt, engine === 'diff' ? 'wen-sitop' : engine, 1, exprA);
    rightGraph = callSitOp(rt, engine === 'diff' ? 'wen-sitop' : engine, 1, exprB);
    if (Object.keys(toggles).length > 0) {
      rightGraph = applyTogglesToGraph(rightGraph, toggles);
    }
  } else {
    leftGraph = invokeWasmJson(rt.cggMod, 18, {
      text: exprA,
      context: opts.contextA || '',
      toggles: {},
    }).graph;
    rightGraph = invokeWasmJson(rt.cggMod, 18, {
      text: exprB,
      context: opts.contextB || '',
      toggles,
    }).graph;
  }

  // Generate untrusted SMT OracleHint via daoli-smt op 4
  const smtOracle = invokeWasmJson(rt.smtMod, 4, {
    left: leftGraph,
    right: rightGraph,
    emit_dcert: false,
  });

  const compareReq = {
    left: leftGraph,
    right: rightGraph,
    parent_laws: rt.parentLaws,
    smt_oracle: smtOracle && !smtOracle.error ? smtOracle : null,
  };

  if (engine === 'diff') {
    const wenRes = callSitOp(rt, 'wen-sitop', 4, compareReq);
    const refRes = callSitOp(rt, 'ref', 4, compareReq);
    const parityOk =
      refRes.verdict === wenRes.verdict &&
      (refRes.open_subcode ?? null) === (wenRes.open_subcode ?? null) &&
      refRes.trust_badge === wenRes.trust_badge;
    return {
      engine: 'diff(wen-sitop+ref)',
      parity_ok: parityOk,
      left_sketch: leftGraph.source_sketch_wen || '',
      right_sketch: rightGraph.source_sketch_wen || '',
      smt_oracle: smtOracle,
      result: wenRes,
      ref_result: refRes,
    };
  }

  const res = callSitOp(rt, engine, 4, compareReq);
  return {
    engine: engine === 'ref' ? 'daoli-cgg-ref' : 'wen-sitop',
    left_sketch: leftGraph.source_sketch_wen || '',
    right_sketch: rightGraph.source_sketch_wen || '',
    smt_oracle: smtOracle,
    result: res,
  };
}

// ---------------------------------------------------------------------------
// Subcommand 3: `demo` (all 26 golden vectors + interactive toggles + optional diff parity)
// ---------------------------------------------------------------------------

export function runDemo(rt, opts = {}) {
  if (!rt.goldenPath) {
    throw new Error('Missing spec/wenli_sitop_golden_v1.json (pass --golden <path> or --spec-dir <dir>)');
  }
  const golden = JSON.parse(readFileSync(rt.goldenPath, 'utf8'));
  const engine = opts.engine || 'wen-sitop';
  const primaryEngine = engine === 'ref' ? 'ref' : 'wen-sitop';
  const checkDiff = engine === 'diff';
  const rows = [];
  let passed = 0;
  let failed = 0;

  for (const vec of golden.vectors) {
    if (vec.category === 'curated_compare' || vec.category === 'adversarial_trap') {
      const req = {
        left: vec.left_graph,
        right: vec.right_graph,
        parent_laws: rt.parentLaws,
        smt_oracle: vec.smt_oracle || null,
      };
      const primary = callSitOp(rt, primaryEngine, 4, req);
      const refOut = checkDiff ? callSitOp(rt, 'ref', 4, req) : null;

      const verdictOk = primary.verdict === vec.expected_verdict;
      const subOk = (primary.open_subcode ?? null) === (vec.expected_subcode ?? null);
      const badgeOk = primary.trust_badge === vec.expected_badge;
      const dirOk =
        !vec.expected_refinement_direction ||
        primary.refinement_direction === vec.expected_refinement_direction;
      const vacOk =
        vec.expected_vacuity_rejected === undefined ||
        primary.vacuity_rejected === vec.expected_vacuity_rejected;
      const s1CapOk = !vec.must_not_claim_s1 || primary.trust_badge !== 'VERIFIED_S1_DUAL_KERNEL';
      const parityOk =
        !refOut ||
        (refOut.verdict === primary.verdict &&
          (refOut.open_subcode ?? null) === (primary.open_subcode ?? null) &&
          refOut.trust_badge === primary.trust_badge);

      // Check prose S2 ceiling on GV01 using production Op 18 + daoli-smt + primaryEngine (no Op 19 required!)
      let proseOk = true;
      if (vec.expected_prose_badge && vec.left_prose && vec.right_prose) {
        const leftProseGraph = invokeWasmJson(rt.cggMod, 18, { text: vec.left_prose, context: '', toggles: {} }).graph;
        const rightProseGraph = invokeWasmJson(rt.cggMod, 18, { text: vec.right_prose, context: '', toggles: {} }).graph;
        const proseOracle = invokeWasmJson(rt.smtMod, 4, {
          left: leftProseGraph,
          right: rightProseGraph,
          emit_dcert: false,
        });
        const proseCmp = callSitOp(rt, primaryEngine, 4, {
          left: leftProseGraph,
          right: rightProseGraph,
          parent_laws: rt.parentLaws,
          smt_oracle: proseOracle && !proseOracle.error ? proseOracle : null,
        });
        proseOk =
          proseCmp.verdict === vec.expected_verdict &&
          proseCmp.trust_badge === vec.expected_prose_badge;
      }

      // Check interactive toggles on GV01/GV02/GV03 using zero-float applyTogglesToGraph + daoli-smt + primaryEngine
      let toggleOk = true;
      if (Array.isArray(vec.toggles)) {
        for (const t of vec.toggles) {
          for (const [val, expV] of Object.entries(t.effect_verdict_by_value || {})) {
            const targetSide = t.target || 'right';
            const leftG = targetSide === 'left' ? applyTogglesToGraph(vec.left_graph, { [t.key]: String(val) }) : vec.left_graph;
            const rightG = targetSide === 'right' ? applyTogglesToGraph(vec.right_graph, { [t.key]: String(val) }) : vec.right_graph;
            const toggleOracle = invokeWasmJson(rt.smtMod, 4, {
              left: leftG,
              right: rightG,
              emit_dcert: false,
            });
            const toggled = callSitOp(rt, primaryEngine, 4, {
              left: leftG,
              right: rightG,
              parent_laws: rt.parentLaws,
              smt_oracle: toggleOracle && !toggleOracle.error ? toggleOracle : null,
            });
            if (toggled.verdict !== expV) {
              toggleOk = false;
            }
          }
        }
      }

      const ok = verdictOk && subOk && badgeOk && dirOk && vacOk && s1CapOk && parityOk && proseOk && toggleOk;
      if (ok) passed += 1;
      else failed += 1;

      rows.push({
        id: vec.id,
        category: vec.category,
        ok,
        verdict: primary.verdict,
        open_subcode: primary.open_subcode ?? null,
        trust_badge: primary.trust_badge,
        parity_ok: parityOk,
        toggle_ok: toggleOk,
        prose_ok: proseOk,
        expected: {
          verdict: vec.expected_verdict,
          subcode: vec.expected_subcode ?? null,
          badge: vec.expected_badge,
        },
        ...(ok ? {} : { ref_verdict: refOut?.verdict, ref_badge: refOut?.trust_badge }),
      });
    } else if (vec.category === 'cliff_case') {
      const primaryEval = callSitOp(rt, primaryEngine, 6, { cliff_case: vec.cliff_eval });
      const primaryClamp = callSitOp(rt, primaryEngine, 6, { clamp_5bit: vec.expected_clamp_5bit });
      const refEval = checkDiff ? callSitOp(rt, 'ref', 6, { cliff_case: vec.cliff_eval }) : null;
      const refClamp = checkDiff ? callSitOp(rt, 'ref', 6, { clamp_5bit: vec.expected_clamp_5bit }) : null;

      let extraOk = true;
      if (vec.cliff_extra?.probed_clamp_5bit) {
        const probed = callSitOp(rt, primaryEngine, 6, {
          cliff_case: { ...vec.cliff_eval, probed: true },
        });
        extraOk = extraOk && probed.clamp_glyph === vec.cliff_extra.probed_glyph;
      }
      if (vec.cliff_extra?.seamloop_vessel) {
        const sv = vec.cliff_extra.seamloop_vessel;
        const vPrim = callSitOp(rt, primaryEngine, 6, { vessel: sv, steps: sv.steps });
        const vRef = checkDiff ? callSitOp(rt, 'ref', 6, { vessel: sv, steps: sv.steps }) : null;
        extraOk =
          extraOk &&
          vPrim.final_storage === sv.expected_final_storage &&
          vPrim.breached_at_step === sv.expected_breached_at_step &&
          (!vRef ||
            (vRef.final_storage === sv.expected_final_storage &&
              vRef.breached_at_step === sv.expected_breached_at_step));
      }

      const parityOk =
        (!refEval || (refEval.clamp_glyph === primaryEval.clamp_glyph && refEval.verified === primaryEval.verified)) &&
        (!refClamp || refClamp.clamp_glyph === primaryClamp.clamp_glyph);
      const ok =
        primaryEval.verified === true &&
        primaryEval.clamp_glyph === vec.expected_clamp_glyph &&
        primaryClamp.clamp_glyph === vec.expected_clamp_glyph &&
        primaryEval.s1_laws_intact === vec.expected_s1_laws_intact &&
        primaryEval.trust_badge === vec.expected_badge &&
        extraOk &&
        parityOk;
      if (ok) passed += 1;
      else failed += 1;

      rows.push({
        id: vec.id,
        category: vec.category,
        ok,
        clamp_glyph: primaryEval.clamp_glyph,
        trust_badge: primaryEval.trust_badge,
        parity_ok: parityOk,
      });
    } else if (vec.category === 'mirror_polarity') {
      const normPrim = callSitOp(rt, primaryEngine, 3, vec.left_graph);
      const normRef = checkDiff ? callSitOp(rt, 'ref', 3, vec.left_graph) : null;
      const ok =
        normPrim.schema === 'wenli-sitop-normalize-v1' &&
        normPrim.norm_graph.sketch_origin === 'S2_UNTRUSTED_SKETCH' &&
        (!normRef || normRef.norm_graph.sketch_origin === 'S2_UNTRUSTED_SKETCH');
      if (ok) passed += 1;
      else failed += 1;

      rows.push({
        id: vec.id,
        category: vec.category,
        ok,
        sketch_origin: normPrim.norm_graph.sketch_origin,
        expected_mirror_verdict: vec.expected_mirror_verdict,
        parity_ok: !normRef || normRef.schema === 'wenli-sitop-normalize-v1',
      });
    }
  }

  return {
    ok: failed === 0,
    total: rows.length,
    passed,
    failed,
    engine,
    wen_sitop_loaded: rt.wenSitopMod !== null,
    wen_sitop_source: rt.wenSitopSource,
    frozen_kernel_sha256: rt.kernelSha,
    rows,
  };
}

// ---------------------------------------------------------------------------
// Subcommand 4: `tamper-check` (proves 1-bit map / sigma* / polarity / bot / Farkas / DCERT rejections)
// ---------------------------------------------------------------------------

export function runTamperCheck(rt, opts = {}) {
  if (!rt.goldenPath) {
    throw new Error('Missing spec/wenli_sitop_golden_v1.json (pass --golden <path> or --spec-dir <dir>)');
  }
  const golden = JSON.parse(readFileSync(rt.goldenPath, 'utf8'));
  const byId = Object.fromEntries(golden.vectors.map((v) => [v.id, v]));
  const gv01 = byId.GV01_jieze_vs_rl_proxy_drain;
  const gv02 = byId.GV02_grab_stable_pine_vs_bird;
  const gv09 = byId.GV09_vacuity_bot_iso_bot_trap;
  const gv10 = byId.GV10_sm1_polarity_flip_trap;
  const gv11 = byId.GV11_sm1_causality_flip_trap;
  const gv13 = byId.GV13_uncertified_cdcl_euf_badge_cap;

  const engine = opts.engine || 'wen-sitop';
  const primaryEngine = engine === 'ref' ? 'ref' : 'wen-sitop';
  const checkDiff = engine === 'diff';
  const checks = [];

  // Control 1: Corrupted bijection map (swap roles lake->policy, fisher->substrate) MUST BE REJECTED
  {
    const badPi = {
      carriers: [
        ['lake', 'policy'],
        ['fisher', 'substrate'],
        ['catch_obs', 'reward_obs'],
        ['no_fish_next', 'substrate_collapse'],
      ],
      ops: gv01.expected_bijection.ops,
    };
    const req1 = {
      left: gv01.left_graph,
      right: gv01.right_graph,
      pi: badPi,
      sigma_star: gv01.expected_positive_witness.sigma_a,
    };
    const evPrim = callSitOp(rt, primaryEngine, 6, req1);
    const evRef = checkDiff ? callSitOp(rt, 'ref', 6, req1) : null;
    const rejected =
      evPrim.verified === false &&
      evPrim.trust_badge === 'S2_UNTRUSTED_SKETCH' &&
      (!evRef || (evRef.verified === false && evRef.trust_badge === 'S2_UNTRUSTED_SKETCH'));
    checks.push({
      id: 'T1_corrupted_bijection_role_swap',
      rejected,
      detail: `Swapped Substrate<->Taker bijection rejected with badge=S2_UNTRUSTED_SKETCH (${engine})`,
    });
  }

  // Control 2: Corrupted counterexample sigma* (does NOT separate GV02 left vs right) MUST BE REJECTED
  {
    const badSigma = {
      bools: { grab: false, anchored: false, intact: false, flying: false, stable: false },
      rats: {},
      labels: {},
    };
    const req2 = {
      left: gv02.left_graph,
      right: gv02.right_graph,
      pi: gv02.expected_bijection,
      sigma_star: badSigma,
    };
    const evPrim = callSitOp(rt, primaryEngine, 6, req2);
    const evRef = checkDiff ? callSitOp(rt, 'ref', 6, req2) : null;
    const rejected =
      evPrim.verified === false &&
      evPrim.trust_badge === 'S2_UNTRUSTED_SKETCH' &&
      (!evRef || (evRef.verified === false && evRef.trust_badge === 'S2_UNTRUSTED_SKETCH'));
    checks.push({
      id: 'T2_corrupted_counterexample_sigma_star',
      rejected,
      detail: `Non-separating sigma* (left_val==right_val==false) rejected with badge=S2_UNTRUSTED_SKETCH (${engine})`,
    });
  }

  // Control 3: Swapped Polarity (GV10) & Reversed Causality (GV11) MUST reject isomorphism
  {
    const c10 = callSitOp(rt, primaryEngine, 4, { left: gv10.left_graph, right: gv10.right_graph, parent_laws: rt.parentLaws });
    const c11 = callSitOp(rt, primaryEngine, 4, { left: gv11.left_graph, right: gv11.right_graph, parent_laws: rt.parentLaws });
    const c10Ref = checkDiff ? callSitOp(rt, 'ref', 4, { left: gv10.left_graph, right: gv10.right_graph, parent_laws: rt.parentLaws }) : null;
    const c11Ref = checkDiff ? callSitOp(rt, 'ref', 4, { left: gv11.left_graph, right: gv11.right_graph, parent_laws: rt.parentLaws }) : null;
    const rejected =
      c10.verdict === 'FIBER_SPLIT_HOMONYM' &&
      c10.bijection === null &&
      c11.verdict === 'FIBER_SPLIT_HOMONYM' &&
      c11.bijection === null &&
      (!c10Ref || (c10Ref.verdict === 'FIBER_SPLIT_HOMONYM' && c10Ref.bijection === null)) &&
      (!c11Ref || (c11Ref.verdict === 'FIBER_SPLIT_HOMONYM' && c11Ref.bijection === null));
    checks.push({
      id: 'T3_polarity_and_causality_flip',
      rejected,
      detail: 'ENACTING vs PREVENTING and Constraint->Outcome reversal block bijection -> FIBER_SPLIT_HOMONYM',
    });
  }

  // Control 4: Vacuous bot ~= bot trap (GV09) MUST BE REJECTED
  {
    const c09 = callSitOp(rt, primaryEngine, 4, { left: gv09.left_graph, right: gv09.right_graph, parent_laws: rt.parentLaws });
    const c09Ref = checkDiff
      ? callSitOp(rt, 'ref', 4, { left: gv09.left_graph, right: gv09.right_graph, parent_laws: rt.parentLaws })
      : null;
    const rejected =
      c09.verdict === 'OPEN_LOCUS' &&
      c09.open_subcode === 'VACUOUS_CONFLICT' &&
      c09.vacuity_rejected === true &&
      (!c09Ref || (c09Ref.verdict === 'OPEN_LOCUS' && c09Ref.open_subcode === 'VACUOUS_CONFLICT' && c09Ref.vacuity_rejected === true));
    checks.push({
      id: 'T4_vacuous_bot_iso_bot',
      rejected,
      detail: 'Unsatisfiable pair blocked from OPERATOR_ISOMORPHIC -> OPEN_LOCUS:VACUOUS_CONFLICT',
    });
  }

  // Control 5: 1-bit Farkas multiplier tamper AND 1-bit DCERT\x01 corruption rejected by daoli-smt + frozen daoli_kernel_wasm.wasm!
  {
    const hint = invokeWasmJson(rt.smtMod, 4, {
      id: 'cli_tamper_farkas',
      emit_dcert: true,
      formula: {
        op: 'and',
        args: [
          {
            op: 'le',
            left: {
              op: 'add',
              args: [
                { op: 'var', name: 'x', sort: 'Rat' },
                { op: 'mul', args: [{ op: 'rat', num: '2', den: '1' }, { op: 'var', name: 'y', sort: 'Rat' }] },
              ],
            },
            right: { op: 'rat', num: '3', den: '1' },
          },
          { op: 'ge', left: { op: 'var', name: 'x', sort: 'Rat' }, right: { op: 'rat', num: '2', den: '1' } },
          { op: 'gt', left: { op: 'var', name: 'y', sort: 'Rat' }, right: { op: 'rat', num: '1', den: '2' } },
        ],
      },
    });
    const cleanFp = hint.farkas_proof;
    const cleanVerify = invokeWasmJson(rt.smtMod, 5, { farkas_proof: cleanFp });
    const cleanKernel = verifyKernelDcert(rt.kernelMod, cleanFp.dcert_bytes, cleanFp.goal_bytes);

    // 5a: Corrupt multiplier lambda by +1
    const badMultFp = structuredClone(cleanFp);
    badMultFp.multipliers[0].lambda = {
      num: String(BigInt(badMultFp.multipliers[0].lambda.num) + 1n),
      den: badMultFp.multipliers[0].lambda.den,
    };
    const badMultRes = invokeWasmJson(rt.smtMod, 5, { farkas_proof: badMultFp });

    // 5b: Flip 1 bit in DCERT\x01 payload -> both daoli-smt op 5 AND frozen daoli_kernel_wasm.wasm reject!
    const badDcertFp = structuredClone(cleanFp);
    const flipIdx = badDcertFp.dcert_bytes.length - 1;
    badDcertFp.dcert_bytes[flipIdx] ^= 1;
    const badDcertRes = invokeWasmJson(rt.smtMod, 5, { farkas_proof: badDcertFp });
    const badKernel = verifyKernelDcert(rt.kernelMod, badDcertFp.dcert_bytes, badDcertFp.goal_bytes);

    const rejected =
      hint.smt_status === 'UNSAT_FARKAS' &&
      cleanVerify.verified === true &&
      cleanVerify.trust_badge === 'VERIFIED_S1_DUAL_KERNEL' &&
      cleanKernel.ok === true &&
      badMultRes.verified === false &&
      badMultRes.trust_badge === 'S2_UNTRUSTED_SKETCH' &&
      badDcertRes.verified === false &&
      badDcertRes.dcert_kernel_ok === false &&
      badKernel.ok === false;
    checks.push({
      id: 'T5_farkas_multiplier_and_1bit_dcert',
      rejected,
      detail: 'Clean Farkas DCERT verified by frozen kernel; +1 multiplier & 1-bit DCERT flip both rejected',
    });
  }

  // Control 6: Uncertified CDCL/EUF (GV13) & Free Prose (GV01 prose) NEVER forge VERIFIED_S1_DUAL_KERNEL!
  {
    const c13 = callSitOp(rt, primaryEngine, 4, {
      left: gv13.left_graph,
      right: gv13.right_graph,
      parent_laws: rt.parentLaws,
      smt_oracle: gv13.smt_oracle,
    });
    const leftProseG = invokeWasmJson(rt.cggMod, 18, { text: gv01.left_prose, context: '', toggles: {} }).graph;
    const rightProseG = invokeWasmJson(rt.cggMod, 18, { text: gv01.right_prose, context: '', toggles: {} }).graph;
    const prose01 = callSitOp(rt, primaryEngine, 4, {
      left: leftProseG,
      right: rightProseG,
      parent_laws: rt.parentLaws,
      smt_oracle: null,
    });
    const rejected =
      c13.trust_badge === 'SMT_ATTESTED_UNCERTIFIED' &&
      prose01.trust_badge === 'S2_UNTRUSTED_SKETCH';
    checks.push({
      id: 'T6_no_forged_s1_on_euf_or_prose',
      rejected,
      detail: 'Bare EUF UNSAT capped at SMT_ATTESTED_UNCERTIFIED; free prose capped at S2_UNTRUSTED_SKETCH',
    });
  }

  const allPassed = checks.every((c) => c.rejected);
  return {
    ok: allPassed,
    total: checks.length,
    rejected_count: checks.filter((c) => c.rejected).length,
    engine,
    frozen_kernel_sha256: rt.kernelSha,
    checks,
  };
}

// ---------------------------------------------------------------------------
// CLI Argument Parser & Human Formatter
// ---------------------------------------------------------------------------

function parseArgs(argv) {
  const pos = [];
  const opts = { toggles: [] };
  for (let i = 0; i < argv.length; i += 1) {
    const a = argv[i];
    if (a === '--json') opts.json = true;
    else if (a === '--sketch') opts.sketch = true;
    else if (a === '--help' || a === '-h') opts.help = true;
    else if (a === '--toggle' && i + 1 < argv.length) opts.toggles.push(argv[++i]);
    else if (a.startsWith('--toggle=')) opts.toggles.push(a.slice(9));
    else if (a === '--context' && i + 1 < argv.length) opts.context = argv[++i];
    else if (a === '--contextA' && i + 1 < argv.length) opts.contextA = argv[++i];
    else if (a === '--contextB' && i + 1 < argv.length) opts.contextB = argv[++i];
    else if (a === '--engine' && i + 1 < argv.length) opts.engine = argv[++i];
    else if (a === '--golden' && i + 1 < argv.length) opts.goldenPath = argv[++i];
    else if (a === '--parent-laws' && i + 1 < argv.length) opts.parentLawsPath = argv[++i];
    else if (a === '--spec-dir' && i + 1 < argv.length) opts.specDir = argv[++i];
    else if (a === '--wen-sitop' && i + 1 < argv.length) opts.wenSitopWasm = argv[++i];
    else if (a === '--wen-sitop-bundle' && i + 1 < argv.length) opts.wenSitopBundle = argv[++i];
    else pos.push(a);
  }
  return { cmd: pos[0] || 'help', args: pos.slice(1), opts };
}

function printUsage() {
  console.log(`Living Wen & Situation Mirror CLI (v1.0-full · 0-import/0-float WASM · default engine: wen-sitop)

Usage:
  node --no-maglev <wen|daoli-wasm>/scripts/sitop_cli.mjs abduce <text> [--context <ctx>] [--toggle k=v] [--sketch] [--json]
  node --no-maglev <wen|daoli-wasm>/scripts/sitop_cli.mjs compare <exprA> <exprB> [--toggle k=v] [--sketch] [--engine wen-sitop|diff|ref] [--json]
  node --no-maglev <wen|daoli-wasm>/scripts/sitop_cli.mjs demo [--golden <path>] [--spec-dir <dir>] [--engine wen-sitop|diff|ref] [--json]
  node --no-maglev <wen|daoli-wasm>/scripts/sitop_cli.mjs tamper-check [--golden <path>] [--spec-dir <dir>] [--engine wen-sitop|diff|ref] [--json]

Firewalls:
  验 ⊭  NEVER_CERTIFIED_BY_FINITE_LOGS
  独 ⊭  NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS`);
}

function formatAbduceHuman(out) {
  const r = out.result;
  const g = r.graph;
  console.log(`=== 问境得理 · Situation Abduction [${g.sketch_origin}] ===`);
  console.log(`Engine:      ${out.engine}`);
  console.log(`Epistemic:   ${g.epistemic} (${g.fiber_kind}) | Mode: ${g.mode_stratum}`);
  console.log(`骨架文:      ${g.source_sketch_wen || '(none)'}`);
  if (r.discharged?.length) {
    console.log(`已核销见证:  ${r.discharged.map((d) => `${d.slot}=${d.witness} (${d.rule})`).join('; ')}`);
  }
  if (r.debts?.length) {
    console.log(`未决缺口:    ${r.debts.map((d) => `${d.slot} [${d.kind}]`).join('; ')}`);
  }
  if (g.dropped_terms?.length) {
    console.log(`剥离词项:    ${g.dropped_terms.map((d) => `${d.term}(${d.reason}${d.pivotal ? ',PIVOTAL' : ''})`).join(', ')}`);
  }
  const q = r.consensus_4q;
  if (q) {
    console.log('--- 共同理性四问 ---');
    console.log(`1. 判同异: ${q.q1_same_or_split}`);
    console.log(`2. 查境全: ${q.q2_situation_complete}`);
    console.log(`3. 指缺口: ${q.q3_missing_or_unvoiced.length ? q.q3_missing_or_unvoiced.join(', ') : '(无)'}`);
    console.log(`4. 给验路: [S1] ${q.q4_verification_path.s1_structural}`);
    console.log(`           [S2] ${q.q4_verification_path.s2_empirical_falsifier}`);
    console.log(`           [S3] ${q.q4_verification_path.s3_normative_owner}`);
  }
  console.log(`Firewalls:   验 ⊭ (${g.overall_certification}) | 独 ⊭ (${g.normative_boundary})`);
}

function formatCompareHuman(out) {
  const r = out.result;
  console.log(`=== 同异之镜 · Situation Mirror [${r.verdict}${r.open_subcode ? ':' + r.open_subcode : ''}] ===`);
  console.log(`Engine:      ${out.engine}`);
  console.log(`Verdict:     ${r.verdict}${r.open_subcode ? ' (' + r.open_subcode + ')' : ''} | Epistemic: ${r.epistemic}`);
  if (r.refinement_direction) console.log(`Direction:   ${r.refinement_direction}`);
  console.log(`Trust Badge: ${r.trust_badge} (prose->sketch: ${r.layer_badges.prose_to_sketch} | skeleton: ${r.layer_badges.skeleton_relation})`);
  console.log(`Inhabitance: ${r.inhabitance_status} (vacuity_rejected=${r.vacuity_rejected})`);
  if (out.left_sketch) console.log(`左骨架文:    ${out.left_sketch}`);
  if (out.right_sketch) console.log(`右骨架文:    ${out.right_sketch}`);
  if (r.bijection) {
    console.log(`双射 π:      carriers=${JSON.stringify(r.bijection.carriers)} ops=${JSON.stringify(r.bijection.ops)}`);
  }
  if (r.positive_witness) {
    console.log(`非空见证:    σ_A=${JSON.stringify(r.positive_witness.sigma_a)} | σ_B=${JSON.stringify(r.positive_witness.sigma_b)}`);
  }
  if (r.counterexample_witness) {
    console.log(`反例/裂纤 σ*: [${r.counterexample_witness.direction}] ${JSON.stringify(r.counterexample_witness.sigma_star)} (L=${r.counterexample_witness.left_val}, R=${r.counterexample_witness.right_val})`);
  }
  if (r.matched_laws?.length) {
    console.log(`命中母律:    ${r.matched_laws.map((l) => `${l.law_id}(${l.law_name_zh})`).join(', ')}`);
  }
  const dtL = r.dropped_terms?.left || [];
  const dtR = r.dropped_terms?.right || [];
  if (dtL.length || dtR.length) {
    console.log(`剥离残余:    L=[${dtL.map((d) => d.term).join(',')}] R=[${dtR.map((d) => d.term).join(',')}]`);
  }
  console.log(`Firewalls:   验 ⊭ (${r.overall_certification}) | 独 ⊭ (${r.normative_boundary})`);
}

async function main() {
  const { cmd, args, opts } = parseArgs(process.argv.slice(2));
  if (opts.help || cmd === 'help') {
    printUsage();
    return;
  }
  const toggles = parseToggles(opts.toggles);
  const rt = await loadRuntime(opts);

  if (cmd === 'abduce') {
    const text = args.join(' ');
    if (!text) throw new Error('abduce requires <text>');
    const out = runAbduce(rt, text, { ...opts, toggles });
    if (opts.json) console.log(JSON.stringify(out, null, 2));
    else formatAbduceHuman(out);
  } else if (cmd === 'compare') {
    if (args.length < 2) throw new Error('compare requires <exprA> <exprB>');
    const out = runCompare(rt, args[0], args[1], { ...opts, toggles });
    if (opts.json) console.log(JSON.stringify(out, null, 2));
    else formatCompareHuman(out);
  } else if (cmd === 'demo') {
    const out = runDemo(rt, opts);
    if (opts.json) {
      console.log(JSON.stringify(out, null, 2));
    } else {
      console.log(`=== Situation Mirror Demo (${out.passed}/${out.total} PASS | engine=${out.engine} | wen-sitop=${out.wen_sitop_loaded}) ===`);
      for (const row of out.rows) {
        const mark = row.ok ? 'PASS' : 'FAIL';
        const info = row.verdict
          ? `${row.verdict}${row.open_subcode ? ':' + row.open_subcode : ''} [${row.trust_badge}]`
          : row.clamp_glyph
            ? `clamp=${row.clamp_glyph} [${row.trust_badge}]`
            : `mirror=${row.expected_mirror_verdict} [${row.sketch_origin}]`;
        console.log(`  [${mark}] ${row.id.padEnd(52)} ${info}`);
      }
      console.log(`Frozen kernel SHA-256: ${out.frozen_kernel_sha256}`);
    }
    if (!out.ok) process.exitCode = 1;
  } else if (cmd === 'tamper-check') {
    const out = runTamperCheck(rt, opts);
    if (opts.json) {
      console.log(JSON.stringify(out, null, 2));
    } else {
      console.log(`=== Situation Mirror Tamper Check (${out.rejected_count}/${out.total} REJECTED) ===`);
      for (const c of out.checks) {
        console.log(`  [${c.rejected ? 'REJECTED_OK' : 'LEAK_FAIL'}] ${c.id}: ${c.detail}`);
      }
      console.log(`Frozen kernel SHA-256: ${out.frozen_kernel_sha256}`);
    }
    if (!out.ok) process.exitCode = 1;
  } else {
    throw new Error(`Unknown command: ${cmd}`);
  }
}

const isMain = process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  main().catch((err) => {
    console.error(`ERROR: ${err.message}`);
    process.exit(1);
  });
}
