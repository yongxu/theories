import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import {
  createHandler,
  projectUnifiedSurface,
  materializeOverlayToWen,
  materializeOverlayToClassicalElab,
} from '../web/worker.mjs';
import { examples, stageExamples, elabExamples, cggExamples } from '../web/examples.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23');
const root = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
execFileSync(process.execPath, [path.join(root, 'web/copy_wasm.mjs')], { stdio: 'inherit' });
const readDist = async (name) => new Uint8Array(readFileSync(path.join(root, 'web/dist', `${name}.wasm`)));
const handler = await createHandler(readDist);

// 1. All 5 WEN3 living canon files compile directly AND under ascii/zh projections
const canonFiles = [
  '01_dao_laws.wen',
  '02_yuan_guan.wen',
  '03_open_coinage.wen',
  '04_open_operators.wen',
  '05_form_transform.wen',
];

for (const fname of canonFiles) {
  const src = readFileSync(path.join(root, 'examples/wen_living_canon', fname), 'utf8');
  for (const [label, candidate] of [
    ['raw', src],
    ['ascii', projectUnifiedSurface(src, 'ascii')],
    ['zh', projectUnifiedSurface(src, 'zh')],
  ]) {
    const out = await handler({ tab: 'elab', input: candidate });
    assert.equal(out.ok, true, `${fname} (${label}) failed elab: ${JSON.stringify(out)}`);
    assert.equal(out.verdict, 'PROVED_DUAL_REFEREE_OK', `${fname} (${label}) verdict mismatch`);
    assert.equal(out.kernel?.ok, true, `${fname} (${label}) kernel replay failed`);
  }
}
console.log('PASS all 5 WEN3 canon files pass elab + kernel in raw, ascii, and zh surfaces');

// 2. Projection edge cases: quotes, contextual 型/函, non-splitting idents, M5.3 backward compat
{
  const quoteSrc = '序。\n愿 护 「名 π 为 由 数 至 数。」。\n律 eq : 同 零 零 证 自反。';
  const quoteAscii = projectUnifiedSurface(quoteSrc, 'ascii');
  assert.ok(quoteAscii.includes('「名 π 为 由 数 至 数。」'), 'preserves Han nested quotes verbatim');

  const doubleQuoteSrc = '序。\n愿 双 「引『名 数 至。』定」 曰 「然」。\n律 ok 曰 固 证 确 固然。';
  assert.ok(projectUnifiedSurface(doubleQuoteSrc, 'ascii').includes('「引『名 数 至。』定」'));

  const exprTypeAndFun = '序。\n名 元阶 为 型 曰 数。\n名 恒射 为 由 数 至 数 曰 函 x => x。\n名 恒存 为 数 曰 态之存。\n域 主 客。';
  const ascii = projectUnifiedSurface(exprTypeAndFun, 'ascii');
  assert.match(ascii, /def 元阶 : Type/);
  assert.match(ascii, /fun x => x/);
  assert.ok(ascii.includes('态之存'), 'compound CJK identifier preserved unsplit');
  assert.ok(ascii.includes('域 主 客'), 'domain keyword preserved for elab');

  // M5.3 backward-compat guarantees
  const m53 = '引 Foo;\n律 t : ∀ x, x → x := 证 { 引 x hx; 确 hx; };';
  assert.equal(projectUnifiedSurface(projectUnifiedSurface(m53, 'ascii'), 'wen'), m53);
  assert.equal(projectUnifiedSurface(projectUnifiedSurface(m53, 'zh'), 'wen'), m53);
  assert.match(
    projectUnifiedSurface('import A;\nclass C where { x : DNat };', 'wen'),
    /^引 A;\n类 C 曰 \{ x : DNat \};/,
  );
}
console.log('PASS tri-surface projection preserves quotes, contextual 型/函, compound glyphs, and M5.3 compat');

// 3. materializeOverlayToClassicalElab + FW2 guard + backward-compat materializeOverlayToWen
{
  assert.equal(
    materializeOverlayToWen([{ glyph: '鲲', category: 'CARRIER', stratum: 'S2', provenance: 'interactive_overlay' }]),
    '[S2 CARRIER] 鲲者，物也。',
  );
  const elabPrelude = materializeOverlayToClassicalElab([
    { glyph: '鲲', category: 'CARRIER', stratum: 'S2', provenance: 'interactive_overlay' },
    { glyph: '护生', category: 'PRED', stratum: 'S3', provenance: 'interactive_overlay' },
    { glyph: '俗论', category: 'PROPERTY', stratum: 'U', provenance: 'interactive_overlay' },
  ]);
  assert.deepEqual(elabPrelude.split('\n'), [
    '域 鲲。',
    '愿 护生 曰 「护生者，愿也。」。',
    '读 俗论 曰 「俗论者，读也。」。',
  ]);
  const fullProgram = `序。\n${elabPrelude}\n律 鲲恒 曰 凡 (x 为 鲲)，x 同于 x 证 入 x、自反。`;
  const res = await handler({ tab: 'elab', input: fullProgram });
  assert.equal(res.ok, true, `Materialized WEN3 program failed elab: ${JSON.stringify(res)}`);
  assert.equal(res.verdict, 'PROVED_DUAL_REFEREE_OK');

  assert.throws(
    () => materializeOverlayToClassicalElab([{ glyph: '坏', stratum: 'S3', lean_anchors: ['bad'], provenance: 'interactive_overlay' }]),
    /E-FW2-SMUGGLE/,
  );
  assert.throws(
    () => materializeOverlayToClassicalElab([{ glyph: '读坏', stratum: 'U', lean_anchors: ['bad'], provenance: 'interactive_overlay' }]),
    /E-FW2-SMUGGLE/,
  );
}
console.log('PASS materializeOverlayToClassicalElab compiles in daoli-elab and enforces FW2');

// 4. Default example, WEN3 elabExamples, Op 15 cggExamples, and Primer v3 HTML check
{
  assert.equal(examples.elab, elabExamples['文 · 道律篇 (无花括号古文体)']);
  for (const key of [
    '文 · 道律篇 (无花括号古文体)',
    '文 · 开合篇 (域 主 客 · 上下文论域)',
    '文 · 文码篇 (纯文言代数型与零铭)',
    '文 · 造符篇 (文言为体 · 数学造符)',
  ]) {
    const out = await handler({ tab: 'elab', input: elabExamples[key] });
    assert.equal(out.ok, true, `elabExamples[${key}] failed`);
    assert.equal(out.verdict, 'PROVED_DUAL_REFEREE_OK');
  }

  const expectedFates = [
    ['Op 15 · 疏文 互动立义 鲲观乙 (OPEN_LOCUS)', 'OPEN_LOCUS'],
    ['Op 15 · 疏文 道律盲区 (PROJECTED)', 'PROJECTED'],
    ['Op 15 · 疏文 元贯双极 (INTACT)', 'INTACT'],
    ['Op 15 · 疏文 零与然否原生词 (INTACT)', 'INTACT'],
  ];
  for (const [key, fate] of expectedFates) {
    assert.ok(key in cggExamples, `missing cggExamples[${key}]`);
    const out = await handler({ tab: 'cgg', input: cggExamples[key] });
    assert.equal(out.ok, true, `cggExamples[${key}] failed: ${JSON.stringify(out)}`);
    assert.equal(out.fate, fate, `cggExamples[${key}] fate mismatch`);
  }

  const resolvedKun = await handler({
    tab: 'cgg',
    input: `${materializeOverlayToWen([{ glyph: '鲲', category: 'CARRIER', stratum: 'S2', provenance: 'interactive_overlay' }])}\n${cggExamples['Op 15 · 疏文 互动立义 鲲观乙 (OPEN_LOCUS)']}`,
  });
  assert.equal(resolvedKun.ok, true);
  assert.notEqual(resolvedKun.fate, 'OPEN_LOCUS', 'Materialize to Wen resolves 鲲观乙 OPEN_LOCUS');

  const html = readFileSync(path.join(root, 'web/index.html'), 'utf8');
  assert.match(html, /Primer · 文 3\.0 速查/);
  assert.match(html, /二十前奏/);
  assert.match(html, /可执行古典体（行）/);
  assert.match(html, /一动无标/);
  assert.match(html, /入口 主。/);
  assert.match(html, /bytes\.\*/);
  const execPrimerLine = html.split('\n').find((line) => line.includes('可执行古典体（行）')) || '';
  for (const removed of ['整', '小整', '闭函']) {
    assert.ok(!execPrimerLine.includes(removed), `WEN5 executable Primer must not advertise removed type ${removed}`);
  }
  assert.doesNotMatch(html, /https?:\/\//i, 'offline IDE must contain zero remote URLs');

  // 5. WEN5 Map-native IDE executable classical canons (Stage 0 + Stage 2 parity + live Primer)
  const panoramaTitle = '文 · 道枢运行篇 (纯文言全栈 · 擦除与污点)';
  const emitterTitle = '文 · 铸码篇 (纯文言 WASM 发射器)';
  assert.equal(examples.stage0, stageExamples[panoramaTitle]);
  {
    const src = stageExamples[panoramaTitle];
    assert.ok(src, `missing stageExamples entry: ${panoramaTitle}`);
    for (const forbidden of ['{', '}', ';', 'i64', 'i32', 'Bytes', 'Closure', 'fn ', 'let ', 'return ', '整', '小整', '列', '闭函', '不大于', '升']) {
      assert.ok(!src.includes(forbidden), `${panoramaTitle} must stay WEN5 Map-native untyped without ${JSON.stringify(forbidden)}`);
    }
  }
  {
    const src = stageExamples[emitterTitle];
    assert.ok(src, `missing stageExamples entry: ${emitterTitle}`);
    for (const forbidden of ['{', '}', ';', 'i64', 'i32', 'Bytes', 'Closure', 'fn ', 'let ', 'return ', '整', '小整', '列', '闭函', '字节取区', '字节取', '列建', '列接', '列推', '列成']) {
      assert.ok(!src.includes(forbidden), `${emitterTitle} must stay WEN5 honest WASM substrate without ${JSON.stringify(forbidden)}`);
    }
    assert.ok(src.includes('bytes.from_buffer') && src.includes('vec.bytes'), `${emitterTitle} must use honest bytes.*/vec.* substrate calls`);
  }
  for (const compiler of ['stage0', 'stage2']) {
    const panoramaOut = await handler({
      tab: 'stage0',
      compiler,
      input: stageExamples[panoramaTitle],
      runtimeInput: '',
    });
    assert.equal(panoramaOut.valid, true, `${compiler} panorama compile/run failed: ${panoramaOut.error}`);
    assert.equal(panoramaOut.result, '42', `${compiler} panorama must evaluate to 42`);
    const entry = panoramaOut.audit?.functions?.find((f) => f.name === panoramaOut.audit.entry);
    assert.deepEqual(entry?.anf_eff, { stratum: 'S2', offers: [15], eff_vars: [] }, `${compiler} panorama ANF effect`);

    const emitterDefault = await handler({
      tab: 'stage0',
      compiler,
      input: stageExamples[emitterTitle],
      runtimeInput: '',
    });
    assert.equal(emitterDefault.valid, true, `${compiler} emitter default failed: ${emitterDefault.error}`);
    const modDefault = new WebAssembly.Module(Uint8Array.from(emitterDefault.resultBytes));
    assert.equal(new WebAssembly.Instance(modDefault).exports.run(), 42n, `${compiler} emitter empty input -> 42`);

    const emitterEight = await handler({
      tab: 'stage0',
      compiler,
      input: stageExamples[emitterTitle],
      runtimeInput: '8',
    });
    assert.equal(emitterEight.valid, true, `${compiler} emitter "8" failed: ${emitterEight.error}`);
    const modEight = new WebAssembly.Module(Uint8Array.from(emitterEight.resultBytes));
    assert.equal(new WebAssembly.Instance(modEight).exports.run(), 8n, `${compiler} emitter "8" -> 8`);
  }
}
console.log('PASS all WEN4a/WEN5 IDE examples, Op 15 CGG round-trips, and WEN3+WEN5 Primer HTML verified');
