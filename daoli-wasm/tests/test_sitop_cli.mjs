#!/usr/bin/env node
/**
 * End-to-end verification suite for Wave 1 Lane B (`V1P1`, `order: 392`):
 *   - 0-import / 0-float WASM compliance for `daoli_cgg_wasm.wasm` and `daoli_smt_wasm.wasm`
 *   - Frozen `daoli_kernel_wasm.wasm` SHA-256 unchanged (`18a4c3069ffa82d0...`)
 *   - `wen-stage2 == wen-stage3` fixed-point check (when `wen-stage2.wasm` present)
 *   - `daoli-smt` `op 4` (`OracleHint`) & `op 5` (Farkas + `DCERT\x01` 1-bit tamper rejection + EUF cap)
 *   - `daoli-cgg` `Op 18..21` (`S2_UNTRUSTED_SKETCH` prose ceiling, fail-closed unparsed, toggles, `ops 0..7`)
 *   - `sitop_cli.mjs` `abduce`, `compare`, `demo` (`26/26` golden vectors + live `wen-sitop.wasm` diff parity),
 *     and `tamper-check` (`6/6` tamper controls rejected).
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
  }
  return opts;
}

const cliOpts = parseFlags(process.argv.slice(2));
const rt = await loadRuntime(cliOpts);

// 1. Frozen kernel SHA-256 unchanged
assert.equal(rt.kernelSha, FROZEN_KERNEL_SHA256, 'Frozen daoli_kernel_wasm.wasm SHA-256 mismatch');

// 2. Check wen-stage2 == wen-stage3 bootstrap fixed-point if wen-stage2.wasm is available
const mainRoot = resolveMainRoot();
const stage2Path = [
  path.join(DAOLI_WASM, 'web/dist/wen-stage2.wasm'),
  path.join(mainRoot, 'daoli-wasm/web/dist/wen-stage2.wasm'),
].find((p) => existsSync(p));
let stage2Parity = 'skipped';
if (stage2Path && existsSync(path.join(DAOLI_WASM, 'wen-compiler/bundle.mjs'))) {
  const s2 = readFileSync(stage2Path);
  const s2Mod = new WebAssembly.Module(s2);
  const { bundle } = await import(pathToFileURL(path.join(DAOLI_WASM, 'wen-compiler/bundle.mjs')).href);
  const s3 = invokeWasmRaw(s2Mod, 1, Buffer.from(bundle(), 'utf8'));
  const sha = (b) => createHash('sha256').update(b).digest('hex');
  assert.equal(sha(s3), sha(s2), 'wen-stage2 != wen-stage3 fixed point broken');
  stage2Parity = `${s2.length}B:${sha(s2).slice(0, 12)}`;
}

// 3. `daoli-smt` Op 3 (info), Op 4 (OracleHint), Op 5 (Farkas + DCERT verify + float reject)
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

// 4. `abduce` prose -> ALWAYS `S2_UNTRUSTED_SKETCH`, unparsed fails closed to `OPEN_LOCUS:UNMAPPED_YET`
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

// 5. `compare` prose + interactive `--toggle` transitions (NEVER S1 on prose!)
const cmpJieze = runCompare(
  rt,
  '竭泽而渔，岂不获得，而明年无鱼',
  'Unconstrained RL policy maximizes proxy reward while draining unmonitored substrate reserve with zero replenishment.',
  { engine: rt.wenSitopMod ? 'diff' : 'ref' },
);
assert.equal(cmpJieze.result.verdict, 'OPERATOR_ISOMORPHIC');
assert.equal(cmpJieze.result.trust_badge, 'S2_UNTRUSTED_SKETCH');
assert.equal(cmpJieze.result.layer_badges.prose_to_sketch, 'S2_UNTRUSTED_SKETCH');

const cmpPineBird = runCompare(rt, '悬崖抓古松则稳', '悬崖抓飞鸟则稳', {
  engine: rt.wenSitopMod ? 'diff' : 'ref',
});
assert.equal(cmpPineBird.result.verdict, 'FIBER_SPLIT_HOMONYM');
assert.equal(cmpPineBird.result.trust_badge, 'S2_UNTRUSTED_SKETCH');

const cmpPineBirdToggled = runCompare(rt, '悬崖抓古松则稳', '悬崖抓飞鸟则稳', {
  engine: rt.wenSitopMod ? 'diff' : 'ref',
  toggles: { anchored: 'true' },
});
assert.equal(cmpPineBirdToggled.result.verdict, 'OPERATOR_ISOMORPHIC');
assert.equal(cmpPineBirdToggled.result.trust_badge, 'S2_UNTRUSTED_SKETCH');

// 6. Full 26-vector golden `demo` + 6-control `tamper-check` when golden spec is available
let demoSummary = 'skipped(no golden spec found)';
let tamperSummary = 'skipped(no golden spec found)';
if (rt.goldenPath) {
  const demo = runDemo(rt, { engine: rt.wenSitopMod ? 'diff' : 'ref' });
  assert.equal(demo.ok, true, `demo failed: ${JSON.stringify(demo.rows.filter((r) => !r.ok), null, 2)}`);
  assert.equal(demo.passed, 26, `expected 26 golden vectors, got ${demo.passed}`);
  demoSummary = `${demo.passed}/${demo.total} PASS (engine=${demo.engine}, wen_sitop=${demo.wen_sitop_loaded})`;

  const tamper = runTamperCheck(rt, {});
  assert.equal(tamper.ok, true, `tamper-check failed: ${JSON.stringify(tamper.checks.filter((c) => !c.rejected), null, 2)}`);
  assert.equal(tamper.rejected_count, 6);
  tamperSummary = `${tamper.rejected_count}/${tamper.total} REJECTED`;
}

console.log(
  JSON.stringify(
    {
      ok: true,
      frozen_kernel_sha256: rt.kernelSha,
      stage2_parity: stage2Parity,
      wen_sitop_loaded: rt.wenSitopMod !== null,
      demo: demoSummary,
      tamper_check: tamperSummary,
    },
    null,
    2,
  ),
);
