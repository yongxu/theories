// Headless E2E verification for Unified Wen 3.0 Dual-Mirror Workbench (`daoli-wasm/web/`).
import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { readFileSync } from 'node:fs';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { validateContractModule } from '../runtime/daoli_host.mjs';
import { applyDcertTamper, createHandler } from '../web/worker.mjs';
import { elabExamples, wen3PresetNames } from '../web/examples.mjs';
import { renderVisual } from '../web/viz.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const FROZEN_KERNEL_BYTES = 178251;
const FROZEN_KERNEL_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

// 1. Copy WASMs via copy_wasm.mjs and verify wen-kernel.wasm + frozen daoli_kernel_wasm.wasm
execFileSync(process.execPath, ['--no-maglev', path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
const manifest = JSON.parse(readFileSync(path.join(root, 'web/dist/manifest.json'), 'utf8'));

for (const req of [
  'daoli_core_wasm',
  'daoli_kernel_wasm',
  'daoli_stage0_wasm',
  'daoli_elab_wasm',
  'daoli_smt_wasm',
  'daoli_cgg_wasm',
  'wen-kernel',
]) {
  assert.ok(manifest[req]?.bytes > 1000, `manifest missing ${req}`);
  assert.match(manifest[req]?.sha256 ?? '', /^[0-9a-f]{64}$/, `manifest missing sha256 for ${req}`);
}

assert.equal(manifest.daoli_kernel_wasm.bytes, FROZEN_KERNEL_BYTES, 'frozen Rust kernel byte length');
assert.equal(manifest.daoli_kernel_wasm.sha256, FROZEN_KERNEL_SHA256, 'frozen Rust kernel SHA-256');
assert.equal(manifest['wen-kernel'].bytes, 194449, 'wen-kernel.wasm expected 194,449 B');

for (const wasmName of Object.keys(manifest)) {
  const bytes = new Uint8Array(readFileSync(path.join(root, 'web/dist', `${wasmName}.wasm`)));
  await validateContractModule(bytes, {
    label: wasmName,
    strictExports: wasmName !== 'wen-stage2' && wasmName !== 'wen-kernel' && wasmName !== 'wen-sitop',
  });
}
console.log('PASS copy_wasm.mjs: all WASMs valid, 0 imports, 0 floats, 4-export buffer ABI, frozen kernel SHA-256 untouched');

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// 2. (a) Unified Wen 3.0 elaboration + real Dual-Mirror agreement (Rust v1.1 <-> wen-kernel.wasm)
assert.equal(wen3PresetNames.length, 3, 'Expected 3 Unified Wen 3.0 presets');
let firstPresetRes = null;
for (const presetName of wen3PresetNames) {
  const src = elabExamples[presetName];
  assert.equal(typeof src, 'string', `Missing elabExamples preset: ${presetName}`);
  const out = await handler({ tab: 'elab', input: src });
  assert.equal(out.ok, true, `${presetName}: ${JSON.stringify({ ...out, certificate: undefined, goal: undefined })}`);
  assert.equal(out.verdict, 'PROVED_DUAL_REFEREE_OK', presetName);
  assert.equal(out.agree, true, `${presetName}: Dual-Mirror must agree`);
  assert.equal(out.goal_origin, 'daoli-goal', `${presetName}: goal_origin must be daoli-goal`);
  assert.ok(out.dcert_bytes > 100, `${presetName}: dcert_bytes > 100`);
  assert.match(out.dcert_sha256 ?? '', /^[0-9a-f]{64}$/, `${presetName}: dcert_sha256`);

  assert.equal(out.rust_verdict?.ok, true, `${presetName}: Rust kernel ok`);
  assert.equal(out.rust_verdict?.code, 'ACCEPTED', `${presetName}: Rust kernel ACCEPTED`);
  assert.equal(out.rust_verdict?.stratum, 'S1', `${presetName}: Rust kernel S1`);
  assert.equal(out.wen_verdict?.ok, true, `${presetName}: Wen kernel ok`);
  assert.equal(out.wen_verdict?.code, 'ACCEPTED', `${presetName}: Wen kernel ACCEPTED`);
  assert.equal(out.wen_verdict?.stratum, 'S1', `${presetName}: Wen kernel S1`);
  assert.equal(out.wen_verdict?.root_id, out.rust_verdict?.root_id, `${presetName}: root_id parity`);
  assert.equal(out.wen_verdict?.sha256, out.rust_verdict?.sha256, `${presetName}: bundle sha256 parity`);

  assert.equal(out.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS', `${presetName}: Rule 2 boundary`);
  assert.match(out.boundaries?.firewall_1 ?? '', /验 ⊭/, `${presetName}: Firewall 1 boundary`);
  assert.match(out.boundaries?.firewall_2 ?? '', /独 ⊭/, `${presetName}: Firewall 2 boundary`);
  assert.match(out.lean4 ?? '', /#print axioms /, `${presetName}: 0-axiom Lean 4 export`);
  assert.doesNotMatch(out.lean4 ?? '', /^\s*axiom\s+/m, `${presetName}: zero axioms in Lean 4 export`);

  if (!firstPresetRes) firstPresetRes = out;
  console.log(
    `PASS (a) Unified Wen 3.0 [${presetName}]: agree=${out.agree}, goal_origin=${out.goal_origin}, ${out.dcert_bytes} B, sha256=${out.dcert_sha256.slice(0, 12)}…`,
  );
}

// Also verify multi-module DAG and portable dcert tab carry Dual-Mirror telemetry
const dagOut = await handler({ tab: 'elab', input: elabExamples['M5.3 Multi-Module 引 DAG'] });
assert.equal(dagOut.ok, true);
assert.equal(dagOut.agree, true);
assert.equal(dagOut.rust_verdict?.code, 'ACCEPTED');
assert.equal(dagOut.wen_verdict?.code, 'ACCEPTED');
assert.match(dagOut.dcert_sha256 ?? '', /^[0-9a-f]{64}$/);

const dcertTabOut = await handler({
  tab: 'dcert',
  input: { dcert: firstPresetRes.certificate, goal: firstPresetRes.goal },
});
assert.equal(dcertTabOut.ok, true);
assert.equal(dcertTabOut.agree, true);
assert.equal(dcertTabOut.rust_verdict?.code, 'ACCEPTED');
assert.equal(dcertTabOut.wen_verdict?.code, 'ACCEPTED');
console.log('PASS (a2) Multi-module 引 DAG & portable DCERT Op 5 Dual-Mirror agreement verified');

// 3. (b) Real Dual-Mirror rejection when .dcert is tampered (agree === true on rejection)
const tamperExpectations = [
  { mode: 'checksum', expectedCode: 'E-CERT-BAD-CHECKSUM' },
  { mode: 'root_goal', expectedCode: 'E-KERNEL-TYPE-MISMATCH' },
  { mode: 'taint_drop', expectedCode: 'E-READ-IMPORT' },
  { mode: 'budget', expectedCode: 'E-LIMIT:MEMORY_BUDGET' },
];

const sampleSource = elabExamples[wen3PresetNames[0]];
const tamperOutputs = {};
for (const { mode, expectedCode } of tamperExpectations) {
  const res = await handler({ tab: 'elab', input: sampleSource, tamper: mode });
  assert.equal(res.ok, false, `tamper=${mode} must be rejected`);
  assert.equal(res.agree, true, `tamper=${mode}: both kernels must agree on rejection`);
  assert.equal(res.tamper_applied, mode, `tamper_applied=${mode}`);
  assert.equal(res.rust_verdict?.ok, false, `tamper=${mode}: Rust kernel rejects`);
  assert.equal(res.wen_verdict?.ok, false, `tamper=${mode}: Wen kernel rejects`);
  assert.equal(res.rust_verdict?.code, expectedCode, `tamper=${mode}: Rust code`);
  assert.equal(res.wen_verdict?.code, expectedCode, `tamper=${mode}: Wen code`);
  assert.equal(res.verdict, expectedCode, `tamper=${mode}: top-level verdict`);
  assert.equal(res.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS');
  if (mode === 'budget') {
    assert.match(res.budget_note ?? '', /E-LIMIT:MEMORY_BUDGET/, 'budget_note surfaced');
    assert.match(res.boundaries?.budget_note ?? '', /E-LIMIT:MEMORY_BUDGET/, 'boundaries.budget_note surfaced');
  }
  tamperOutputs[mode] = res;
  console.log(`PASS (b) Tamper [${mode}]: Rust=${res.rust_verdict.code}, Wen=${res.wen_verdict.code}, agree=${res.agree}`);
}

// Direct applyDcertTamper + dcert tab verification
const rawTampered = applyDcertTamper(
  new Uint8Array(firstPresetRes.certificate),
  new Uint8Array(firstPresetRes.goal),
  'checksum',
);
const dcertTamperOut = await handler({
  tab: 'dcert',
  input: { dcert: [...rawTampered.certBytes], goal: [...rawTampered.goalBytes] },
});
assert.equal(dcertTamperOut.ok, false);
assert.equal(dcertTamperOut.agree, true);
assert.equal(dcertTamperOut.rust_verdict?.code, 'E-CERT-BAD-CHECKSUM');
assert.equal(dcertTamperOut.wen_verdict?.code, 'E-CERT-BAD-CHECKSUM');

// 4. (c) UI preset loading, Dual-Mirror Inspector & NEVER_CERTIFIED_BY_FINITE_LOGS boundary surface, strict CSP
const indexHtml = readFileSync(path.join(root, 'web/index.html'), 'utf8');
const stylesCss = readFileSync(path.join(root, 'web/styles.css'), 'utf8');
const vizMjs = readFileSync(path.join(root, 'web/viz.mjs'), 'utf8');
const appMjs = readFileSync(path.join(root, 'web/app.mjs'), 'utf8');
const workerMjs = readFileSync(path.join(root, 'web/worker.mjs'), 'utf8');

assert.match(indexHtml, /证 · Prove \(文 3\.0 Dual-Mirror\)/, 'Tab 1 upgraded to 文 3.0 Dual-Mirror');
assert.match(indexHtml, /id="elab-tamper-controls"/, 'Tamper injection toolbar present');
assert.match(indexHtml, /id="elab-tamper"/, 'Tamper injection selector present');
assert.match(indexHtml, /id="elab-tamper-run"/, 'Tamper injection run button present');
assert.match(indexHtml, /http-equiv="Content-Security-Policy" content="default-src 'self';/, 'strict CSP meta tag');
assert.doesNotMatch(indexHtml, /(?:src|href)=["']?(?:https?:)?\/\//i, 'no external scripts/styles');
assert.doesNotMatch(stylesCss, /@import|url\(\s*["']?(?:https?:)?\/\//i, 'no external CSS');
for (const [fname, txt] of [['viz.mjs', vizMjs], ['app.mjs', appMjs], ['worker.mjs', workerMjs]]) {
  assert.doesNotMatch(txt, /https?:\/\/(?!www\.w3\.org\/2000\/svg)/i, `${fname} zero external URLs`);
  assert.doesNotMatch(txt, /\.innerHTML\s*=/, `${fname} avoids innerHTML`);
}
assert.doesNotMatch(vizMjs, /['"]style['"]\s*:/, 'viz.mjs avoids inline style attributes');

// Mock DOM rendering checks for Dual-Mirror Inspector (accept, tamper reject, budget note, mismatch)
{
  const makeNode = (tag) => ({
    tagName: tag,
    attrs: {},
    children: [],
    textContent: '',
    listeners: {},
    hidden: false,
    setAttribute(k, v) { this.attrs[k] = String(v); },
    append(...kids) { this.children.push(...kids); },
    replaceChildren(...kids) { this.children = [...kids]; },
    addEventListener(ev, fn) { this.listeners[ev] = fn; },
    get childElementCount() { return this.children.length; },
  });
  const collectText = (n) => [n.textContent, ...(n.children || []).map(collectText)].join('\n');
  globalThis.document = {
    createElement: (tag) => makeNode(tag),
    createElementNS: (_ns, tag) => makeNode(tag),
  };
  try {
    const box = makeNode('div');
    renderVisual(box, 'elab', firstPresetRes);
    const acceptTxt = collectText(box);
    assert.match(acceptTxt, /Dual-Mirror Certificate & Wall-4 Inspector/);
    assert.match(acceptTxt, /AGREE · 2\/2 Kernels ACCEPT/);
    assert.match(acceptTxt, /goal_origin: daoli-goal/);
    assert.match(acceptTxt, /DCERT preview:/);
    assert.match(acceptTxt, /NEVER_CERTIFIED_BY_FINITE_LOGS/);
    assert.match(acceptTxt, /验 ⊭/);
    assert.match(acceptTxt, /独 ⊭/);

    renderVisual(box, 'elab', tamperOutputs.taint_drop);
    const tamperTxt = collectText(box);
    assert.match(tamperTxt, /AGREE · 2\/2 Kernels REJECT \(E-READ-IMPORT\)/);
    assert.match(tamperTxt, /Tamper Injected: taint_drop/);

    renderVisual(box, 'elab', tamperOutputs.budget);
    const budgetTxt = collectText(box);
    assert.match(budgetTxt, /E-LIMIT:MEMORY_BUDGET/);

    renderVisual(box, 'elab', {
      ...firstPresetRes,
      ok: false,
      verdict: 'E-DUAL-MIRROR-MISMATCH',
      agree: false,
      wen_verdict: { ...firstPresetRes.wen_verdict, ok: false, code: 'E-TEST-MISMATCH' },
    });
    const mismatchTxt = collectText(box);
    assert.match(mismatchTxt, /MISMATCH · Rust vs Wen Disagree/);
  } finally {
    delete globalThis.document;
  }
}
console.log('PASS (c) UI presets, Dual-Mirror Inspector DOM, NEVER_CERTIFIED_BY_FINITE_LOGS boundaries, and strict CSP verified');

// 5. Loopback server serves wen-kernel.wasm + IDE assets with strict CSP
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
  for (const asset of ['/', '/app.mjs', '/worker.mjs', '/viz.mjs', '/examples.mjs', '/styles.css', '/dist/manifest.json', '/dist/daoli_kernel_wasm.wasm', '/dist/wen-kernel.wasm']) {
    const resp = await fetch(`http://127.0.0.1:${port}${asset}`);
    assert.equal(resp.status, 200, `GET ${asset}`);
    const csp = resp.headers.get('content-security-policy') || '';
    assert.match(csp, /default-src 'self'/, `strict CSP on ${asset}`);
    assert.match(csp, /object-src 'none'/, `object-src 'none' on ${asset}`);
    await resp.arrayBuffer();
  }
  console.log('PASS serve_local.mjs serves wen-kernel.wasm and all Dual-Mirror Workbench assets with strict CSP');
} finally {
  srv.kill('SIGTERM');
}

console.log('PASS Unified Wen 3.0 Dual-Mirror Workbench E2E (test_web_ide_wen3.mjs)');
