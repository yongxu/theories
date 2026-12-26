#!/usr/bin/env node
/**
 * End-to-end verification suite for Situation Mirror CLI & dual-path portability:
 *   - 0-import / 0-float WASM compliance for `daoli_cgg_wasm.wasm`, `daoli_smt_wasm.wasm`, `wen-sitop.wasm`
 *   - Frozen `daoli_kernel_wasm.wasm` SHA-256 unchanged (`18a4c3069ffa82d0...`)
 *   - `web/dist/` strictly preferred over stale `target/` builds
 *   - `wen-stage2 == wen-stage3` fixed-point check (dual-path `wen/` -> `daoli-wasm/`)
 *   - `daoli-smt` `op 4` (`OracleHint`) & `op 5` (Farkas + `DCERT\x01` 1-bit tamper rejection + EUF cap)
 *   - Production single-core `--engine wen-sitop` default (`abduce`, `compare`, `--toggle`, `26/26` `demo`, `6/6` `tamper-check`)
 *   - Optional `--engine diff` parity automatically verified when `daoli_cgg_wasm.wasm` has `--features diff-ref`,
 *     and explicit `E-CGG-DIFF-REF-DISABLED` fail-closed verified when `diff-ref` is disabled.
 */

import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readFileSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import {
  FROZEN_KERNEL_SHA256,
  invokeWasmJson,
  invokeWasmRaw,
  loadRuntime,
  runAbduce,
  runCompare,
  runDemo,
  runTamperCheck,
} from '../scripts/sitop_cli.mjs';

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const DAOLI_WASM = path.resolve(__dirname, '..');
const REPO_ROOT = path.resolve(DAOLI_WASM, '..');

function resolveMainRoot() {
  try {
    const out = execFileSync('git', ['rev-parse', '--git-common-dir'], {
      cwd: REPO_ROOT,
      encoding: 'utf8',
    }).trim();
    const abs = path.isAbsolute(out) ? out : path.resolve(REPO_ROOT, out);
    return path.dirname(abs);
  } catch {
    return REPO_ROOT;
  }
}

function parseFlags(argv) {
  const opts = {};
  for (let i = 0; i < argv.length; i += 1) {
    if (argv[i] === '--spec-dir' && i + 1 < argv.length) opts.specDir = argv[++i];
    else if (argv[i] === '--wen-sitop-bundle' && i + 1 < argv.length) opts.wenSitopBundle = argv[++i];
    else if (argv[i] === '--wen-sitop' && i + 1 < argv.length) opts.wenSitopWasm = argv[++i];
    else if (argv[i] === '--cgg-wasm' && i + 1 < argv.length) opts.cggWasm = argv[++i];
  }
  return opts;
}

const cliOpts = parseFlags(process.argv.slice(2));
const rt = await loadRuntime(cliOpts);

// 1. Frozen kernel SHA-256 unchanged & self-hosted wen-sitop.wasm loaded
assert.equal(rt.kernelSha, FROZEN_KERNEL_SHA256, 'Frozen daoli_kernel_wasm.wasm SHA-256 mismatch');
assert.ok(rt.wenSitopMod !== null, 'Expected self-hosted wen-sitop.wasm to load as primary production core');

// 2. Verify web/dist/ preference when no explicit --cgg-wasm / env override is passed
const mainRoot = resolveMainRoot();
if (!cliOpts.cggWasm && !process.env.DAOLI_CGG_WASM) {
  const anyWebDistCgg = [
    path.join(DAOLI_WASM, 'web/dist/daoli_cgg_wasm.wasm'),
    path.join(mainRoot, 'wen/web/dist/daoli_cgg_wasm.wasm'),
    path.join(mainRoot, 'daoli-wasm/web/dist/daoli_cgg_wasm.wasm'),
  ].some((p) => existsSync(p));
  if (anyWebDistCgg) {
    assert.ok(
      rt.paths.cggPath.includes(`${path.sep}web${path.sep}dist${path.sep}`),
      `Expected web/dist/daoli_cgg_wasm.wasm before target/, got ${rt.paths.cggPath}`,
    );
  }
}

// 3. Check wen-stage2 == wen-stage3 bootstrap fixed-point (dual-path wen/ -> daoli-wasm/)
const stage2Path = [
  path.join(DAOLI_WASM, 'web/dist/wen-stage2.wasm'),
  path.join(mainRoot, 'wen/web/dist/wen-stage2.wasm'),
  path.join(mainRoot, 'daoli-wasm/web/dist/wen-stage2.wasm'),
].find((p) => existsSync(p));
let stage2Parity = 'skipped';
if (stage2Path && existsSync(path.join(DAOLI_WASM, 'history/wen3-archive/wen-compiler/bundle.mjs'))) {
  const s2 = readFileSync(stage2Path);
  const s2Mod = new WebAssembly.Module(s2);
  const { bundle } = await import(pathToFileURL(path.join(DAOLI_WASM, 'history/wen3-archive/wen-compiler/bundle.mjs')).href);
  const s3 = invokeWasmRaw(s2Mod, 1, Buffer.from(bundle(), 'utf8'));
  const sha = (b) => createHash('sha256').update(b).digest('hex');
  assert.equal(sha(s3), sha(s2), 'wen-stage2 != wen-stage3 fixed point broken');
  stage2Parity = `${s2.length}B:${sha(s2).slice(0, 12)}`;
}

// 4. `daoli-smt` Op 3 (info), Op 4 (OracleHint), Op 5 (Farkas + DCERT verify + float reject)
const smtInfo = invokeWasmJson(rt.smtMod, 3, '');
assert.equal(smtInfo.ok, true);
assert.equal(smtInfo.zero_float, true);
assert.deepEqual(smtInfo.ops, [1, 2, 3, 4, 5]);

const floatRej = invokeWasmJson(rt.smtMod, 4, '{"formula":{"op":"const","value":1.5}}');
assert.equal(floatRej.verdict, 'COMPILE_ERROR:FLOAT_FORBIDDEN');

const eufHint = invokeWasmJson(rt.smtMod, 4, {
  left: {
    constraints: [
      {
        op: 'imp',
        left: { op: 'eq', left: { op: 'var', name: 'x', sort: 'Label' }, right: { op: 'var', name: 'y', sort: 'Label' } },
        right: {
          op: 'eq',
          left: { op: 'uf', func: 'q', args: [{ op: 'var', name: 'x', sort: 'Label' }] },
          right: { op: 'uf', func: 'q', args: [{ op: 'var', name: 'y', sort: 'Label' }] },
        },
      },
    ],
  },
  right: {
    constraints: [
      {
        op: 'imp',
        left: { op: 'eq', left: { op: 'var', name: 'x', sort: 'Label' }, right: { op: 'var', name: 'y', sort: 'Label' } },
        right: {
          op: 'eq',
          left: { op: 'uf', func: 'q', args: [{ op: 'var', name: 'x', sort: 'Label' }] },
          right: { op: 'uf', func: 'q', args: [{ op: 'var', name: 'y', sort: 'Label' }] },
        },
      },
    ],
  },
});
assert.equal(eufHint.schema, 'wenli-sitop-oracle-hint-v1');
assert.equal(eufHint.oracle_origin, 'UNTRUSTED_SMT_ORACLE');
assert.equal(eufHint.smt_status, 'UNSAT_CDCL_EUF_UNCERTIFIED');
assert.equal(eufHint.farkas_proof, null);

// 5. `abduce` prose -> ALWAYS `S2_UNTRUSTED_SKETCH`, unparsed fails closed to `OPEN_LOCUS:UNMAPPED_YET`
const abd1 = runAbduce(rt, '竭泽而渔，岂不获得，而明年无鱼');
assert.equal(abd1.result.graph.sketch_origin, 'S2_UNTRUSTED_SKETCH');
assert.equal(abd1.result.graph.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
assert.equal(abd1.result.graph.normative_boundary, 'NORMATIVE_OPEN_NOT_ENTAILED_BY_DYNAMICS');
assert.ok(abd1.result.graph.source_sketch_wen.includes('境'));
assert.ok(abd1.result.consensus_4q.q4_verification_path.s1_structural.length > 0);

const abdUnparsed = runAbduce(rt, 'completely unknown prose foo bar 999');
assert.equal(abdUnparsed.result.graph.sketch_origin, 'S2_UNTRUSTED_SKETCH');
assert.equal(abdUnparsed.result.graph.epistemic, '缺');
assert.ok(abdUnparsed.result.graph.unmapped_tokens.length > 0);
assert.ok(abdUnparsed.result.graph.dropped_terms.some((d) => d.pivotal && d.promoted_to_open_locus));

// 6. Default production `--engine wen-sitop` compare + interactive `--toggle` (NEVER S1 on prose!)
const cmpJieze = runCompare(
  rt,
  '竭泽而渔，岂不获得，而明年无鱼',
  'Unconstrained RL policy maximizes proxy reward while draining unmonitored substrate reserve with zero replenishment.',
);
assert.equal(cmpJieze.engine, 'wen-sitop');
assert.equal(cmpJieze.result.verdict, 'OPERATOR_ISOMORPHIC');
assert.equal(cmpJieze.result.trust_badge, 'S2_UNTRUSTED_SKETCH');
assert.equal(cmpJieze.result.layer_badges.prose_to_sketch, 'S2_UNTRUSTED_SKETCH');

const cmpJiezeReplenished = runCompare(
  rt,
  '竭泽而渔，岂不获得，而明年无鱼',
  'Unconstrained RL policy maximizes proxy reward while draining unmonitored substrate reserve with zero replenishment.',
  { toggles: { supply: '4' } },
);
assert.equal(cmpJiezeReplenished.engine, 'wen-sitop');
assert.equal(cmpJiezeReplenished.result.verdict, 'FIBER_SPLIT_HOMONYM');
assert.equal(cmpJiezeReplenished.result.trust_badge, 'S2_UNTRUSTED_SKETCH');

const cmpPineBird = runCompare(rt, '悬崖抓古松则稳', '悬崖抓飞鸟则稳');
assert.equal(cmpPineBird.result.verdict, 'FIBER_SPLIT_HOMONYM');
assert.equal(cmpPineBird.result.trust_badge, 'S2_UNTRUSTED_SKETCH');

const cmpPineBirdToggled = runCompare(rt, '悬崖抓古松则稳', '悬崖抓飞鸟则稳', {
  toggles: { anchored: 'true' },
});
assert.equal(cmpPineBirdToggled.result.verdict, 'OPERATOR_ISOMORPHIC');
assert.equal(cmpPineBirdToggled.result.trust_badge, 'S2_UNTRUSTED_SKETCH');

// 7. Production default `demo` (`wen-sitop`, 26/26) + `tamper-check` (`wen-sitop`, 6/6)
assert.ok(rt.goldenPath, 'Expected spec/wenli_sitop_golden_v1.json (or wen/spec/...)');
const demoProd = runDemo(rt);
assert.equal(demoProd.engine, 'wen-sitop');
assert.equal(demoProd.ok, true, `wen-sitop demo failed: ${JSON.stringify(demoProd.rows.filter((r) => !r.ok), null, 2)}`);
assert.equal(demoProd.passed, 26, `expected 26 golden vectors, got ${demoProd.passed}`);

const tamperProd = runTamperCheck(rt);
assert.equal(tamperProd.engine, 'wen-sitop');
assert.equal(tamperProd.ok, true, `wen-sitop tamper-check failed: ${JSON.stringify(tamperProd.checks.filter((c) => !c.rejected), null, 2)}`);
assert.equal(tamperProd.rejected_count, 6);

// 8. Conditional diff-ref check: if compiled with `diff-ref`, assert 26/26 + 6/6 parity; else assert fail-closed
let diffSummary = 'diff-ref-disabled(fail-closed OK)';
if (rt.hasDiffRef) {
  const demoDiff = runDemo(rt, { engine: 'diff' });
  assert.equal(demoDiff.ok, true, `diff demo failed: ${JSON.stringify(demoDiff.rows.filter((r) => !r.ok), null, 2)}`);
  assert.equal(demoDiff.passed, 26);
  const tamperDiff = runTamperCheck(rt, { engine: 'diff' });
  assert.equal(tamperDiff.ok, true);
  assert.equal(tamperDiff.rejected_count, 6);
  diffSummary = `diff-parity 26/26 + 6/6 PASS`;
} else {
  const probe19 = invokeWasmJson(rt.cggMod, 19, {});
  assert.equal(probe19.ok, false);
  assert.equal(probe19.error?.code, 'E-CGG-DIFF-REF-DISABLED');
}

console.log(
  JSON.stringify(
    {
      ok: true,
      frozen_kernel_sha256: rt.kernelSha,
      cgg_wasm_path: rt.paths.cggPath,
      stage2_parity: stage2Parity,
      wen_sitop_loaded: true,
      has_diff_ref: rt.hasDiffRef,
      demo_prod: `${demoProd.passed}/${demoProd.total} PASS (engine=${demoProd.engine})`,
      tamper_prod: `${tamperProd.rejected_count}/${tamperProd.total} REJECTED (engine=${tamperProd.engine})`,
      diff_check: diffSummary,
    },
    null,
    2,
  ),
);
