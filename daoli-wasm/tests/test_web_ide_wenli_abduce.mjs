// Headless E2E verification for 镜 · 文言反推 (`WenLi Op 17`) in `daoli-wasm/web/`.
import assert from 'node:assert/strict';
import { execFileSync, spawn } from 'node:child_process';
import { readFileSync } from 'node:fs';
import net from 'node:net';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { validateContractModule } from '../runtime/daoli_host.mjs';
import { createHandler } from '../web/worker.mjs';
import { wenliAbducePresets, wenliAbduceExamples } from '../web/examples.mjs';
import { renderWenLiAbducePanel } from '../web/app.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

const FROZEN_KERNEL_BYTES = 178251;
const FROZEN_KERNEL_SHA256 = '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9';

// 1. Copy WASMs via copy_wasm.mjs and validate zero-import / zero-float + frozen kernel
execFileSync(process.execPath, ['--no-maglev', path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
const manifest = JSON.parse(readFileSync(path.join(root, 'web/dist/manifest.json'), 'utf8'));
assert.equal(manifest.daoli_kernel_wasm.bytes, FROZEN_KERNEL_BYTES, 'frozen Rust kernel byte length');
assert.equal(manifest.daoli_kernel_wasm.sha256, FROZEN_KERNEL_SHA256, 'frozen Rust kernel SHA-256');
{
  const cggBytes = new Uint8Array(readFileSync(path.join(root, 'web/dist/daoli_cgg_wasm.wasm')));
  await validateContractModule(cggBytes, { label: 'daoli_cgg_wasm', strictExports: true });
}

const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// 2. Verify all 10 required Classical Chinese presets through Op 17 (`tab: 'abduce'`)
assert.equal(wenliAbducePresets.length, 10, '10 Classical Chinese presets registered');
const resultsByText = new Map();
for (const text of wenliAbducePresets) {
  const res = await handler({ tab: 'abduce', input: text });
  assert.equal(res.schema_version, 'wenli-abduce-v1', `${text}: schema_version`);
  assert.equal(res.pipeline_schema, 'wenli-unified-pipeline-v1', `${text}: pipeline_schema`);
  assert.equal(res.cgg_op, 17, `${text}: cgg_op`);
  assert.equal(res.ok, true, `${text}: ok`);
  assert.equal(typeof res.slot_dispatch, 'object', `${text}: slot_dispatch Op 8`);
  assert.equal(typeof res.fiber_ir_gate, 'object', `${text}: fiber_ir_gate Op 7`);
  assert.equal(res.certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS', `${text}: Rule 2 certification`);
  assert.equal(res.overall_certification, 'NEVER_CERTIFIED_BY_FINITE_LOGS', `${text}: overall_certification`);
  resultsByText.set(text, res);
}

const rZhua = resultsByText.get('抓则稳');
assert.equal(rZhua.verdict.kind, 'QueV');
assert.equal(rZhua.verdict.badge, '缺');
assert.equal(rZhua.mode.sealable, false);
assert.ok(rZhua.open_debts.length >= 1, '抓则稳 has open debts');

const rDeng = resultsByText.get('登危崖，见铁索，抓则稳');
assert.equal(rDeng.verdict.kind, 'DingV');
assert.equal(rDeng.verdict.badge, '定');
assert.equal(rDeng.mode.sealable, true);
assert.equal(rDeng.unified_sealable, true);
assert.equal(rDeng.fiber_ir_gate.verdict, 'SEALABLE_S1');
assert.equal(rDeng.fiber_ir_gate.sealable, true);
assert.equal(rDeng.information_preserved, true);
assert.ok(rDeng.discharged_witnesses.length >= 1, '登危崖，见铁索，抓则稳 discharges witnesses');

const rNiao = resultsByText.get('见飞鸟，抓则稳');
assert.equal(rNiao.verdict.kind, 'FalseV');
assert.equal(rNiao.verdict.badge, '⊥');
assert.equal(rNiao.mode.sealable, false);
assert.ok(rNiao.conflicts.length >= 1, '见飞鸟，抓则稳 reports static conflict');

const rDuan = resultsByText.get('见铁索，抓之，索断，乃坠');
assert.equal(rDuan.verdict.kind, 'StepRetired');
assert.equal(rDuan.verdict.badge, '退');
assert.equal(rDuan.mode.sealable, false);
assert.ok(rDuan.retired_steps.length >= 1, '见铁索，抓之，索断，乃坠 emits retired_steps');

const rShui = resultsByText.get('水能载舟，亦能覆舟');
assert.equal(rShui.verdict.kind, 'QueV');
assert.equal(rShui.verdict.badge, '缺');
assert.equal(rShui.mode.sealable, false);
assert.ok(rShui.open_debts.some((d) => d.kind === 'polaritySplit'), '水能载舟，亦能覆舟 detects polaritySplit');

const rJieZe = resultsByText.get('竭泽而渔，岂不获得，而明年无鱼');
assert.equal(rJieZe.verdict.kind, 'QueV');
assert.equal(rJieZe.verdict.badge, '缺');
assert.equal(rJieZe.mode.sealable, false);
assert.ok(rJieZe.open_debts.some((d) => d.kind === 'replenishment'), '竭泽而渔 detects replenishment debt');

const rZhiZhi = resultsByText.get('知止而后有定');
assert.equal(rZhiZhi.verdict.kind, 'QueV');
assert.equal(rZhiZhi.mode.sealable, false);
assert.ok(rZhiZhi.skeleton.relations.length >= 1, '知止而后有定 extracts compositional relations');

const rTian = resultsByText.get('天行健，君子以自强不息');
assert.equal(rTian.mode.base, 'yuan');
assert.equal(rTian.mode.stratum, 'S3');
assert.equal(rTian.mode.sealable, false);
assert.ok(rTian.mode_split.yuan_s3.length >= 1, '天行健 places S3 offers into yuan_s3');

const rJiaRu = resultsByText.get('假如抓则稳');
assert.equal(rJiaRu.mode.base, 'yan');
assert.equal(rJiaRu.mode.sealable, false);
assert.ok(rJiaRu.unmapped_yet.includes('如'), '假如抓则稳 preserves Rule 2 如');

const rShuiShen = resultsByText.get('水能载舟，亦能覆舟，故君当慎之');
assert.equal(rShuiShen.mode.base, 'yuan');
assert.equal(rShuiShen.mode.sealable, false);
assert.ok(rShuiShen.meta_forks.length >= 1, '水能载舟，亦能覆舟，故君当慎之 records 当 MetaFork');

console.log('PASS all 10 Classical Chinese presets via Op 17 (wenli-abduce-v1)');

// 3. Interactive Context box cross-clause NoErasure discharge
const ctxOut = await handler({ tab: 'abduce', input: '抓则稳', context: '登危崖，见铁索' });
assert.equal(ctxOut.verdict.kind, 'DingV');
assert.equal(ctxOut.verdict.badge, '定');
assert.equal(ctxOut.mode.sealable, true);
assert.equal(ctxOut.information_preserved, true);
assert.ok(ctxOut.discharged_witnesses.length >= 1, 'context discharges 抓则稳 witnesses');
assert.equal(ctxOut.context_text, '登危崖，见铁索');

const ctxPreset = wenliAbduceExamples['Context 跨句消解示例 (Context=登危崖，见铁索 | Text=抓则稳)'];
const ctxJsonOut = await handler({ tab: 'abduce', input: JSON.stringify(ctxPreset) });
assert.deepEqual(ctxJsonOut.verdict, ctxOut.verdict);
assert.deepEqual(ctxJsonOut.discharged_witnesses, ctxOut.discharged_witnesses);
assert.equal(ctxOut.unified_sealable, true);
assert.equal(ctxOut.fiber_ir_gate.verdict, 'SEALABLE_S1');

// WENLI-FOLD P2 boundary checks in unified pipeline
const wuOut = await handler({ tab: 'abduce', input: '毋自欺也' });
assert.equal(wuOut.mode.base, 'yuan');
assert.equal(wuOut.mode.stratum, 'S3');
assert.equal(wuOut.mode.sealable, false);
assert.equal(wuOut.unified_sealable, false);
assert.equal(wuOut.fiber_ir_gate.code, 'E-SEAL-S3-NORMATIVE');

const bareTieOut = await handler({ tab: 'abduce', input: '铁索' });
assert.equal(bareTieOut.verdict.kind, 'QueV');
assert.equal(bareTieOut.mode.sealable, false);
assert.equal(bareTieOut.unified_sealable, false);
assert.equal(bareTieOut.fiber_ir_gate.sealable, false);

console.log('PASS interactive Context box cross-clause NoErasure discharge & P2 unified gates');

// 4. Mock DOM rendering of all 6 panels via renderWenLiAbducePanel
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
  globalThis.document = { createElement: (tag) => makeNode(tag) };
  try {
    const box = makeNode('div');

    renderWenLiAbducePanel(box, ctxOut);
    const dingTxt = collectText(box);
    assert.match(dingTxt, /Verdict: 定 \(DingV/);
    assert.match(dingTxt, /Sealable: true/);
    assert.match(dingTxt, /NoErasure 信息未擦除: true/);
    assert.match(dingTxt, /Compositional Skeleton/);
    assert.match(dingTxt, /Discharged Witnesses · 信息未擦除/);
    assert.match(dingTxt, /4-Wall Mode Split/);
    assert.match(dingTxt, /Stage 1 · WENLI5 Slot Dispatch \(Op 8/);
    assert.match(dingTxt, /Stage 3 · WENLI4 FiberIR SealGate \(Op 7\)/);
    assert.match(dingTxt, /理 S1 \(li_s1\)/);
    assert.match(dingTxt, /愿 S3 ∅_dyn \(yuan_s3\)/);

    renderWenLiAbducePanel(box, rDuan);
    const tuiTxt = collectText(box);
    assert.match(tuiTxt, /Verdict: 退 \(StepRetired/);
    assert.match(tuiTxt, /退 铁索\.intact/);

    renderWenLiAbducePanel(box, rNiao);
    const botTxt = collectText(box);
    assert.match(botTxt, /Verdict: ⊥ \(FalseV/);
    assert.match(botTxt, /⊥ FalseV · 飞鸟/);

    renderWenLiAbducePanel(box, rShuiShen);
    const forkTxt = collectText(box);
    assert.match(forkTxt, /MetaFork: 当/);
  } finally {
    delete globalThis.document;
  }
}
console.log('PASS renderWenLiAbducePanel DOM checks across DingV/StepRetired/FalseV/MetaFork');

// 5. Strict CSP, zero external URLs, zero innerHTML, zero /Users/ leaks, tab preservation
const indexHtml = readFileSync(path.join(root, 'web/index.html'), 'utf8');
const stylesCss = readFileSync(path.join(root, 'web/styles.css'), 'utf8');
const appMjs = readFileSync(path.join(root, 'web/app.mjs'), 'utf8');
const workerMjs = readFileSync(path.join(root, 'web/worker.mjs'), 'utf8');
const examplesMjs = readFileSync(path.join(root, 'web/examples.mjs'), 'utf8');

for (const id of ['tab-elab', 'tab-surface', 'tab-referee', 'tab-smt', 'tab-monitor', 'tab-stage0', 'tab-cgg', 'tab-abduce', 'tab-rosetta']) {
  assert.match(indexHtml, new RegExp(`id="${id}"`), `index.html contains ${id}`);
}
assert.match(indexHtml, /镜 · 文言反推 \(WenLi Op 17\)/);
assert.match(indexHtml, /id="abduce-controls"/);
assert.match(indexHtml, /id="abduce-context"/);
assert.match(indexHtml, /http-equiv="Content-Security-Policy" content="default-src 'self';/);
assert.doesNotMatch(indexHtml, /(?:src|href)=["']?(?:https?:)?\/\//i);
assert.doesNotMatch(indexHtml, /\sstyle=/i);
assert.doesNotMatch(stylesCss, /@import|url\(\s*["']?(?:https?:)?\/\//i);

const usersPathRe = new RegExp('/' + 'Users/');
for (const [fname, txt] of [
  ['index.html', indexHtml],
  ['styles.css', stylesCss],
  ['app.mjs', appMjs],
  ['worker.mjs', workerMjs],
  ['examples.mjs', examplesMjs],
]) {
  assert.doesNotMatch(txt, usersPathRe, `${fname} zero local user path leaks`);
  assert.doesNotMatch(txt, /https?:\/\/(?!www\.w3\.org\/2000\/svg)/i, `${fname} zero external URLs`);
  assert.doesNotMatch(txt, /\.innerHTML\s*=/, `${fname} avoids innerHTML`);
}
console.log('PASS strict CSP, zero external URLs, zero innerHTML, and all 9 tabs preserved');

// 6. Loopback serve_local.mjs serves updated IDE assets with strict CSP
const port = await new Promise((resolve, reject) => {
  const probe = net.createServer();
  probe.on('error', reject);
  probe.listen(0, '127.0.0.1', () => {
    const p = probe.address().port;
    probe.close(() => resolve(p));
  });
});
const srv = spawn(process.execPath, ['--no-maglev', path.join(root, 'web/serve_local.mjs')], {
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
  for (const asset of ['/', '/app.mjs', '/worker.mjs', '/examples.mjs', '/styles.css', '/dist/manifest.json', '/dist/daoli_cgg_wasm.wasm']) {
    const resp = await fetch(`http://127.0.0.1:${port}${asset}`);
    assert.equal(resp.status, 200, `GET ${asset}`);
    const csp = resp.headers.get('content-security-policy') || '';
    assert.match(csp, /default-src 'self'/);
    await resp.arrayBuffer();
  }
  console.log('PASS serve_local.mjs serves WenLi Op 17 IDE assets with strict CSP');
} finally {
  srv.kill('SIGTERM');
}

console.log('PASS 镜 · 文言反推 (WenLi Op 17) E2E (test_web_ide_wenli_abduce.mjs)');
