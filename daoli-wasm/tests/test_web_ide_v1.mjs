// Headless E2E verification for the Offline Browser IDE (`daoli-wasm/web/`):
// PRC6 M4.3 IDE v1 checks (kept unchanged) + PRC8 M5.5 IDE v2 checks (M5.3 elab, 语 · Semantic CGG
// Op 12 / Op 13, M5.3 surface projection, strict CSP).
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { execFileSync, spawn } from 'node:child_process';
import net from 'node:net';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import { createHandler, projectUnifiedSurface, selectCggOp, moduleEnvelope } from '../web/worker.mjs';
import { examples, stageExamples, stage0OnlyExamples, elabExamples, smtExamples, cggExamples } from '../web/examples.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

// 1. Copy all zero-import WASMs into web/dist/ and inspect manifest
execFileSync(process.execPath, [path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
const manifest = JSON.parse(readFileSync(path.join(root, 'web/dist/manifest.json'), 'utf8'));
for (const req of ['daoli_core_wasm', 'daoli_kernel_wasm', 'daoli_stage0_wasm', 'daoli_elab_wasm', 'daoli_smt_wasm', 'daoli_cgg_wasm', 'wen-stage2']) {
  assert.ok(manifest[req]?.bytes > 1000, `manifest missing ${req}`);
}
console.log('PASS web/dist manifest carries all required zero-import WASMs:', Object.keys(manifest).join(', '));

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// 2. Tab 1: Unified 文 1.0 elab + independent daoli-kernel DCERT replay + Lean 4 export + tri-surface projection
const elabOut = await handler({ tab: 'elab', input: elabExamples['Modus Ponens (文 1.0)'] });
assert.equal(elabOut.ok, true, JSON.stringify(elabOut));
assert.equal(elabOut.verdict, 'PROVED_DUAL_REFEREE_OK');
assert.equal(elabOut.kernel?.ok, true);
assert.ok(elabOut.dcert_bytes > 100);
assert.match(elabOut.lean4, /#print axioms mp/);
console.log(`PASS IDE Tab 1 (elab + independent kernel): ${elabOut.dcert_bytes} B DCERT, 0-axiom Lean 4 ready`);

const indOut = await handler({ tab: 'elab', input: elabExamples['Nat Induction (归纳证明)'] });
assert.equal(indOut.ok, true, JSON.stringify(indOut));
assert.equal(indOut.kernel?.ok, true);
const fw2Out = await handler({ tab: 'elab', input: elabExamples['Firewall 2 Guard (S3 ⊬ S1 负例)'] });
assert.equal(fw2Out.ok, false, 'Firewall 2 taint drop must be rejected');
assert.equal(fw2Out.verdict, 'E-FW2-TAINT-DROP');
console.log('PASS IDE Tab 1 induction proof (PROVED_DUAL_REFEREE_OK) + Firewall 2 negative control (E-FW2-TAINT-DROP)');

// Tri-surface projection round-trip re-proves cleanly!
const asciiProj = projectUnifiedSurface(elabExamples['Modus Ponens (文 1.0)'], 'ascii');
assert.match(asciiProj, /prelude;/);
assert.match(asciiProj, /theorem mp/);
assert.match(asciiProj, /by \{/);
assert.match(asciiProj, /intro P Q hpq hp;/, '引 inside a tactic block stays intro');
assert.doesNotMatch(asciiProj, /\bimport\b/, '引 inside a tactic block must not become import');
const reproved = await handler({ tab: 'elab', input: asciiProj });
assert.equal(reproved.ok, true, 'ASCII-projected proof must pass dual referee');
assert.equal(reproved.kernel?.ok, true);
console.log('PASS IDE tri-surface 文 -> EN ASCII projection re-proves through dual referee');

// 3. Tab 2: Surface, Tab 3: Dual Referee + SVG model, Tab 4: Symbolic SMT, Tab 5: FB4 Monitor
const surfOut = await handler({ tab: 'surface', input: examples.surface });
assert.ok(surfOut.ok);
const refOut = await handler({ tab: 'referee', input: examples.referee });
assert.equal(refOut.kernel?.ok, true);
assert.equal(refOut.model?.n, 3);
const smtSat = await handler({ tab: 'smt', input: smtExamples['Exact Rational QF_LRA'] });
assert.equal(smtSat.status, 'SAT');
assert.equal(smtSat.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
const smtUnsat = await handler({ tab: 'smt', input: smtExamples['Unsat Budget Conflict'] });
assert.equal(smtUnsat.status, 'UNSAT');
const monOut = await handler({ tab: 'monitor', input: examples.monitor });
assert.equal(monOut.verdict, 'REFUTED');
assert.equal(monOut.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
console.log('PASS IDE Tabs 2–5 (surface, referee+model, smt SAT/UNSAT, monitor+Rule 2)');

// 4. Tab 6: Stage 2 self-hosted compiler now runs 100% of stageExamples (stage0OnlyExamples is empty!)
assert.equal(stage0OnlyExamples.size, 0, 'Stage 2 must support all stageExamples');
for (const [name, src] of Object.entries(stageExamples)) {
  const r0 = await handler({ tab: 'stage0', input: src, compiler: 'stage0', profile: 'mvp' });
  const r2 = await handler({ tab: 'stage0', input: src, compiler: 'stage2', profile: 'mvp' });
  assert.equal(r0.imports, 0, `stage0 ${name} imports`);
  assert.equal(r2.imports, 0, `stage2 ${name} imports`);
  assert.equal(r2.result, r0.result, `stage2 vs stage0 parity on ${name}`);
}
console.log(`PASS IDE Tab 6: Stage 2 self-hosted 文 matches Stage 0 on 100% (${Object.keys(stageExamples).length}/${Object.keys(stageExamples).length}) of examples`);

// ---------------------------------------------------------------------------------------------
// PRC8 M5.5 · IDE v2
// ---------------------------------------------------------------------------------------------

// v2-1. Tab 1 M5.3: 算 (SMT delegate) and 构/类/例, each replayed in the independent daoli-kernel
for (const name of ['M5.3 算 SMT Proof', 'M5.3 构/类/例 Struct+Class']) {
  const out = await handler({ tab: 'elab', input: elabExamples[name] });
  assert.equal(out.ok, true, `${name}: ${JSON.stringify({ ...out, certificate: undefined, goal: undefined })}`);
  assert.equal(out.verdict, 'PROVED_DUAL_REFEREE_OK', name);
  assert.equal(out.kernel?.ok, true, name);
  assert.ok(out.dcert_bytes > 6, name);
  console.log(`PASS IDE v2 Tab 1 [${name}]: ${out.dcert_bytes} B DCERT, independent kernel ACCEPTED`);
}

// v2-2. Tab 1 M5.3 multi-module 引 DAG `{ entry, modules }`, replayed in daoli_kernel_wasm
const dagEnvelope = elabExamples['M5.3 Multi-Module 引 DAG'];
assert.ok(moduleEnvelope(dagEnvelope), 'object envelope is recognised');
assert.ok(moduleEnvelope(JSON.stringify(dagEnvelope)), 'JSON text envelope is recognised');
assert.equal(moduleEnvelope(elabExamples['Modus Ponens (文 1.0)']), null, '文 source stays a single-source request');
const dagOut = await handler({ tab: 'elab', input: dagEnvelope });
assert.equal(dagOut.ok, true, JSON.stringify({ ...dagOut, certificate: undefined, goal: undefined, cache: undefined }));
assert.equal(dagOut.verdict, 'PROVED_DUAL_REFEREE_OK');
assert.equal(dagOut.kernel?.ok, true);
assert.equal(dagOut.entry, 'D');
assert.equal(dagOut.goal_origin, 'elaborated-statement');
assert.deepEqual([...dagOut.module_order].sort(), ['A', 'B', 'C', 'D']);
assert.equal(dagOut.module_order[0], 'A');
assert.equal(dagOut.module_order[dagOut.module_order.length - 1], 'D');
assert.equal(dagOut.modules.length, 4);
assert.ok(dagOut.cache?.A?.dcert?.length > 6, 'per-module DCERT cache entry for A');
const dagText = await handler({ tab: 'elab', input: JSON.stringify(dagEnvelope) });
assert.equal(dagText.ok, true, 'JSON-text envelope (as typed in the IDE) proves too');
assert.equal(dagText.kernel?.sha256, dagOut.kernel?.sha256);
const dagCached = await handler({ tab: 'elab', input: { ...dagEnvelope, cache: { A: dagOut.cache.A } } });
assert.equal(dagCached.ok, true, JSON.stringify({ ...dagCached, certificate: undefined, goal: undefined, cache: undefined }));
assert.equal(dagCached.modules.find((m) => m.name === 'A')?.cache_hit, true);
console.log(`PASS IDE v2 Tab 1 multi-module 引 DAG (${dagOut.module_order.join(' → ')}): PROVED_DUAL_REFEREE_OK + verified .dcert cache hit`);

// v2-3. M5.3 surface projection: 引/构/类/例/算/化/得/链 <-> import/struct/class/instance/smt/simp/have/calc
const m53Wen = `序;
引 A;
构 偶 (甲 : Type) 曰 { 首 : 甲; 次 : 甲 };
类 Pointed (B : Type) 曰 { pt : B };
例 natPointed : Pointed DNat := Pointed.mk 5;
律 t : ∀ (P : 命), P → P := 证 { 引 hp; 得 h : P := hp; 化; 链 [ a = b := hab; _ = c := hbc ]; 算 };`;
const m53Ascii = projectUnifiedSurface(m53Wen, 'ascii');
assert.match(m53Ascii, /^prelude;$/m);
assert.match(m53Ascii, /^import A;$/m, 'top-level 引 projects to import');
assert.match(m53Ascii, /^struct 偶 \(甲 : Type\) where \{/m);
assert.match(m53Ascii, /^class Pointed \(B : Type\) where \{/m);
assert.match(m53Ascii, /^instance natPointed : /m);
assert.match(m53Ascii, /by \{ intro hp; have h : P := hp; simp; calc \[ a = b := hab; _ = c := hbc \]; smt \};/, m53Ascii);
assert.equal(projectUnifiedSurface(m53Ascii, 'wen'), m53Wen, '文 -> EN -> 文 round trip');
const m53Zh = projectUnifiedSurface(m53Wen, 'zh');
assert.match(m53Zh, /^导入 A;$/m);
assert.match(m53Zh, /^结构 偶 /m);
assert.match(m53Zh, /^型类 Pointed /m);
assert.match(m53Zh, /^实例 natPointed /m);
assert.match(m53Zh, /引入 hp; 既得 h : P := hp; 化简; 等链 \[/);
assert.match(m53Zh, /机算 \};/);
assert.equal(projectUnifiedSurface(m53Zh, 'wen'), m53Wen, '文 -> 中文 -> 文 round trip');
assert.match(projectUnifiedSurface('import A;\nclass C where { x : DNat };\nstructure S where { y : DNat };', 'wen'), /^引 A;\n类 C 曰 \{ x : DNat \};\n构 S 曰/);
assert.match(projectUnifiedSurface('导入 A;\n类型类 C 曰 { x : DNat };', 'ascii'), /^import A;\nclass C where/);
console.log('PASS IDE v2 M5.3 projection: 引/构/类/例/算/化/得/链 <-> import/struct/class/instance/smt/simp/have/calc (文/中文/EN round trips)');

// v2-4. Tab 语 · Semantic CGG — Op 12 (`cgg-wall3-v1` SemExpr wire)
const cggKeys = Object.keys(cggExamples);
assert.ok(cggKeys.length >= 5, 'at least five CGG examples');
const cgg = async (name) => handler({ tab: 'cgg', input: cggExamples[name] });

const op12Ok = await cgg('Op 12 · S1 若开，则流 (KERNEL_VERIFIED)');
assert.equal(op12Ok.cgg_op, 12);
assert.equal(op12Ok.ok, true, JSON.stringify(op12Ok));
assert.equal(op12Ok.status, 'KERNEL_VERIFIED');
assert.equal(op12Ok.verdict, 'KERNEL_VERIFIED');
assert.equal(op12Ok.kernel_verified, true);
assert.equal(op12Ok.kernel_stratum, 'S1');
assert.equal(op12Ok.root_id, 34);
assert.ok(op12Ok.dcert_len > 6);
assert.equal(op12Ok.sha256?.length, 64);
assert.deepEqual(op12Ok.cgg_checker, { ok: true, error_codes: [] }, 'unary K1.App passes cgg_checker');
assert.equal(op12Ok.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
// The same wire as `{ op, payload }` and as JSON text yields the same certificate.
const flatWire = cggExamples['Op 12 · S1 若开，则流 (KERNEL_VERIFIED)'];
const op12Env = await handler({ tab: 'cgg', input: JSON.stringify({ op: 12, payload: flatWire }) });
assert.equal(op12Env.status, 'KERNEL_VERIFIED');
assert.equal(op12Env.sha256, op12Ok.sha256);

const op12Fw2 = await cgg('Op 12 · FW2 S1→S3 smuggle (REJECTED_FW2)');
assert.equal(op12Fw2.cgg_op, 12);
assert.equal(op12Fw2.ok, false, JSON.stringify(op12Fw2));
assert.equal(op12Fw2.status, 'REJECTED_FW2');
assert.equal(op12Fw2.verdict, 'REJECTED_FW2');
assert.deepEqual(op12Fw2.error_codes, ['E-CGG-FW2-TAINT']);
assert.equal(op12Fw2.errors?.[0]?.python_code, 'E-FW2-SMUGGLE');
assert.equal(op12Fw2.kernel_verified, false);
assert.equal(op12Fw2.dcert_len, undefined, 'Firewall 2 stops before any kernel call');

const op12Rule2 = await cgg('Op 12 · Rule 2 鲲 依然未知 (UNDECIDED_UNMAPPED_YET)');
assert.equal(op12Rule2.cgg_op, 12);
assert.equal(op12Rule2.ok, true, JSON.stringify(op12Rule2));
assert.equal(op12Rule2.status, 'UNDECIDED_UNMAPPED_YET');
assert.equal(op12Rule2.kernel_verified, false);
assert.deepEqual(op12Rule2.unmapped_glyphs, ['鲲'], '依然未知 kept, never erased');
assert.equal(op12Rule2.dcert_len, undefined);
assert.equal(op12Rule2.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
console.log('PASS IDE v2 Tab 语 Op 12: KERNEL_VERIFIED (cgg_checker ok) · REJECTED_FW2 (E-CGG-FW2-TAINT) · UNDECIDED_UNMAPPED_YET (鲲)');

// v2-5. Tab 语 · Semantic CGG — Op 13 (`VerbSchema` spec)
assert.equal(selectCggOp(cggExamples['Op 13 · VerbSchema 抓 neutral S1 (KERNEL_VERIFIED)']).op, 13, 'kind cgg-verb-schema-v1 selects Op 13');
assert.equal(selectCggOp(flatWire).op, 12, 'kind cgg-wall3-v1 selects Op 12');
assert.equal('kind' in selectCggOp(flatWire).payload, false, 'flat envelope keys are stripped');
const op13Ok = await cgg('Op 13 · VerbSchema 抓 neutral S1 (KERNEL_VERIFIED)');
assert.equal(op13Ok.cgg_op, 13);
assert.equal(op13Ok.ok, true, JSON.stringify(op13Ok));
assert.equal(op13Ok.status, 'KERNEL_VERIFIED');
assert.equal(op13Ok.kernel_verified, true);
assert.equal(op13Ok.verb, '抓');
assert.equal(op13Ok.stratum, 'S1');
assert.equal(op13Ok.kernel_stratum, 'S1');
assert.equal(op13Ok.operator_kind, 'VERB_ACTION');
assert.equal(op13Ok.effect_count, 2);
assert.equal(op13Ok.root_id, 34);
assert.equal(op13Ok.sha256?.length, 64);
assert.deepEqual(op13Ok.cgg_checker, { ok: true, error_codes: [] });

const op13Fw2 = await cgg('Op 13 · VerbSchema 指 S3 + lean_anchors (REJECTED_FW2)');
assert.equal(op13Fw2.cgg_op, 13);
assert.equal(op13Fw2.ok, false, JSON.stringify(op13Fw2));
assert.equal(op13Fw2.status, 'REJECTED_FW2');
assert.deepEqual(op13Fw2.error_codes, ['E-CGG-FW2-TAINT']);
assert.equal(op13Fw2.errors?.[0]?.python_code, 'E-FW2-SMUGGLE');
assert.equal(op13Fw2.errors?.[0]?.message, "E-FW2-SMUGGLE: Stratum S3 VerbSchema '指' cannot declare lean_anchors");
assert.equal(op13Fw2.kernel_verified, false);
assert.equal(op13Fw2.dcert_len, undefined);
console.log('PASS IDE v2 Tab 语 Op 13: VerbSchema 抓 S1 KERNEL_VERIFIED · 指 S3 + lean_anchors REJECTED_FW2 (E-FW2-SMUGGLE)');

// v2-6. Static offline / strict-CSP shape of the IDE page
const indexHtml = readFileSync(path.join(root, 'web/index.html'), 'utf8');
const stylesCss = readFileSync(path.join(root, 'web/styles.css'), 'utf8');
assert.match(indexHtml, /<button role="tab" id="tab-cgg" data-tab="cgg" aria-selected="false" aria-controls="workbench">语 · Semantic CGG<\/button>/);
assert.match(indexHtml, /Seeing the Way \/ 见道 · PRC8 IDE v2/);
assert.match(indexHtml, /http-equiv="Content-Security-Policy" content="default-src 'self';/);
assert.doesNotMatch(indexHtml, /(?:src|href)=["']?(?:https?:)?\/\//i, 'no external scripts, styles or fonts');
assert.doesNotMatch(stylesCss, /@import|url\(\s*["']?(?:https?:)?\/\//i, 'no external CSS imports or fonts');
console.log('PASS IDE v2 page: 语 · Semantic CGG tab, PRC8 IDE v2 footer, meta CSP default-src \'self\', 0 external URLs');

// 5. Verify local loopback HTTP server serves all IDE assets with strict CSP
const port = await new Promise((resolve, reject) => {
  const probe = net.createServer();
  probe.on('error', reject);
  probe.listen(0, '127.0.0.1', () => {
    const p = probe.address().port;
    probe.close(() => resolve(p));
  });
});
const srv = spawn(process.execPath, [path.join(root, 'web/serve_local.mjs')], {
  env: { ...process.env, PORT: String(port) },
  stdio: ['ignore', 'pipe', 'pipe'],
});
try {
  await new Promise((resolve, reject) => {
    const t = setTimeout(() => reject(new Error('serve_local timeout')), 5000);
    srv.stdout.on('data', (d) => {
      if (d.toString().includes(String(port))) { clearTimeout(t); resolve(); }
    });
    srv.on('exit', (code) => { clearTimeout(t); reject(new Error(`serve_local exited ${code}`)); });
  });
  for (const asset of ['/', '/app.mjs', '/worker.mjs', '/viz.mjs', '/examples.mjs', '/styles.css', '/dist/manifest.json', '/dist/daoli_cgg_wasm.wasm']) {
    const resp = await fetch(`http://127.0.0.1:${port}${asset}`);
    assert.equal(resp.status, 200, `GET ${asset}`);
    const csp = resp.headers.get('content-security-policy') || '';
    assert.match(csp, /default-src 'self'/, `strict CSP on ${asset}`);
    assert.match(csp, /object-src 'none'/, `object-src 'none' on ${asset}`);
    assert.doesNotMatch(csp, /https?:|\*/, `no remote or wildcard sources on ${asset}`);
    await resp.arrayBuffer();
  }
  const outside = await fetch(`http://127.0.0.1:${port}/../tests/test_web_ide_v1.mjs`);
  assert.equal(outside.status, 404, 'serve_local.mjs never serves outside web/');
  await outside.arrayBuffer();
  console.log('PASS serve_local.mjs serves all IDE v2 assets (incl. daoli_cgg_wasm) with strict CSP default-src \'self\'');
} finally {
  srv.kill('SIGTERM');
}
console.log('PASS PRC6 M4.3 Offline Browser IDE v1 E2E');
console.log('PASS PRC8 M5.5 Offline 见道 IDE v2 E2E (M5.3 elab + DAG, 语 · Semantic CGG Op 12/13, M5.3 projection, strict CSP)');
