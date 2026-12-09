import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23');

const releaseDir = new URL('../target/wasm32-unknown-unknown/release/', import.meta.url);
const canonDir = new URL('../examples/wen_living_canon/', import.meta.url);
const decoder = new TextDecoder('utf-8', { fatal: true });

function invokeRaw(modOrInst, op, input = '') {
  const inst = modOrInst instanceof WebAssembly.Module
    ? new WebAssembly.Instance(modOrInst).exports
    : modOrInst;
  const data = Buffer.isBuffer(input) ? input : Buffer.from(input, 'utf8');
  inst.daoli_reset();
  const ptr = inst.daoli_alloc(data.length) >>> 0;
  new Uint8Array(inst.memory.buffer, ptr, data.length).set(data);
  const res = BigInt.asUintN(64, inst.daoli_invoke(op, ptr, data.length));
  const outPtr = Number(res >> 32n);
  const outLen = Number(res & 0xffffffffn);
  return Buffer.from(new Uint8Array(inst.memory.buffer, outPtr, outLen));
}

function u32le(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function invokeJson(modOrInst, op, payload) {
  const raw = typeof payload === 'string' || Buffer.isBuffer(payload)
    ? payload
    : JSON.stringify(payload);
  return JSON.parse(decoder.decode(invokeRaw(modOrInst, op, raw)));
}

const kernelBytes = readFileSync(new URL('daoli_kernel_wasm.wasm', releaseDir));
assert.equal(
  createHash('sha256').update(kernelBytes).digest('hex'),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm MUST remain 100% frozen',
);
const kernelInst = new WebAssembly.Instance(new WebAssembly.Module(kernelBytes)).exports;
const elabInst = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('daoli_elab_wasm.wasm', releaseDir)))).exports;
const cggInst = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('daoli_cgg_wasm.wasm', releaseDir)))).exports;

function verifyInKernelWasm(certBuf, goalBuf) {
  const frame = Buffer.concat([
    Buffer.alloc(16),
    u32le(certBuf.length),
    certBuf,
    u32le(goalBuf.length),
    goalBuf,
  ]);
  return invokeJson(kernelInst, 1, frame);
}

function elabAndVerify(label, source, { expectGoalOrigin = null } = {}) {
  const res = invokeJson(elabInst, 1, { source, export_lean4: true });
  assert.equal(res.ok, true, `${label} elab failed: ${JSON.stringify(res)}`);
  assert.ok(Array.isArray(res.dcert) && res.dcert.length > 0, `${label} missing dcert`);
  assert.ok(Array.isArray(res.goal_dcert) && res.goal_dcert.length > 0, `${label} missing goal_dcert`);
  assert.ok(
    typeof res.lean4 === 'string' && res.lean4.includes('#print axioms '),
    `${label} missing Lean 4 #print axioms check`,
  );
  if (expectGoalOrigin !== null) {
    assert.equal(
      res.goal_origin,
      expectGoalOrigin,
      `${label} expected goal_origin=${expectGoalOrigin}, got ${res.goal_origin}`,
    );
  }
  const certBuf = Buffer.from(res.dcert);
  const goalBuf = Buffer.from(res.goal_dcert);
  const kRes = verifyInKernelWasm(certBuf, goalBuf);
  assert.equal(kRes.ok, true, `${label} frozen kernel Op 1 failed: ${JSON.stringify(kRes)}`);
  const kExp = invokeJson(kernelInst, 2, certBuf);
  assert.equal(kExp.ok, true, `${label} frozen kernel Op 2 failed: ${JSON.stringify(kExp)}`);
  assert.ok(
    typeof kExp.lean4 === 'string' && kExp.lean4.includes('#print axioms '),
    `${label} frozen kernel Op 2 missing #print axioms`,
  );
  return res;
}

function assertPureClassical(label, source, { allowAsciiTypes = false } = {}) {
  for (const ch of ['{', '}', ';', '|', ':', '型0']) {
    assert.ok(!source.includes(ch), `${label} must not contain ${ch}`);
  }
  if (!allowAsciiTypes) {
    for (const tok of ['DNat', 'DBool', 'DTrue', 'dadd']) {
      assert.ok(!source.includes(tok), `${label} must not contain ${tok}`);
    }
  }
}

const op15 = (text) => invokeJson(cggInst, 15, {
  schema_version: 'cgg-wall3-v1',
  mode: 'fiber_chart',
  text,
});

// 1. Canonical specimens 01..05 + examples.mjs showcase must be pure classical Wen & dual-verified.
const specimens = [
  '01_dao_laws.wen',
  '02_yuan_guan.wen',
  '03_open_coinage.wen',
  '04_open_operators.wen',
  '05_form_transform.wen',
];

for (const file of specimens) {
  const src = readFileSync(new URL(file, canonDir), 'utf8');
  assertPureClassical(file, src);
  if (file === '03_open_coinage.wen') {
    for (const coinage of ['π', 'ΔR', 'x_0', 'mussel_bed', 'FiberSplit', 'ought']) {
      assert.ok(src.includes(coinage), `${file} must preserve intentional coinage ${coinage}`);
    }
  }
  elabAndVerify(file, src);
}

const examplesMod = await import(new URL('../web/examples.mjs', import.meta.url).href);
const daoShowcaseSrc = examplesMod.elabExamples?.['文 · 道律篇 (无花括号古文体)'];
assert.ok(typeof daoShowcaseSrc === 'string' && daoShowcaseSrc.length > 0, 'missing showcase example');
assertPureClassical('examples.mjs 文 · 道律篇', daoShowcaseSrc);
elabAndVerify('examples.mjs 文 · 道律篇', daoShowcaseSrc);
console.log('PASS WEN3-1: All 5 canonical specimens + IDE showcase are pure classical Wen and dual-verified');

// 2. All 20 native prelude aliases + independent daoli-goal parity.
const preludeNatBoolSrc = `序。
律 数零继加 曰 凡 甲 为 数，同 数 (加 零 甲) 甲 证 入 甲、自反。
律 继零同壹 曰 同 数 (继 零) 1 证 确 (自同 1)。
律 然否反兼 曰 同 然否 (兼 (反 否) 然) 然 证 确 (自同 然)。`;
assertPureClassical('preludeNatBool', preludeNatBoolSrc);
elabAndVerify('preludeNatBool', preludeNatBoolSrc, { expectGoalOrigin: 'daoli-goal' });

const preludeLogicSrc = `序。
律 固并择否命 曰 并 固 (并 (择 固 悖) (并 (择 悖 固) (否命 悖))) 证
  确 (并证 固然 (并证 (左择 固然) (并证 (右择 固然) (函 证悖 => 证悖))))。`;
assertPureClassical('preludeLogic', preludeLogicSrc);
elabAndVerify('preludeLogic', preludeLogicSrc, { expectGoalOrigin: 'daoli-goal' });
console.log('PASS WEN3-2: All 20 native prelude aliases verified with goal_origin === daoli-goal');

// 3. Classical syntax: 为, 由…至…, 曰, bare 型, X之Y, implicit 其 carrier, 域 境。, 域 主 客.
const xZhiYSrc = `序。
型 态 曰 存、亡。
构 观界 曰 观 为 由 其 至 数、稳 为 由 其 至 然否。
名 恒存 为 态 曰 态之存。
名 观数型 为 型 曰 观界 数。
名 未决之如 为 态 曰 态之存。
律 观态全检 曰 凡 (界 为 观界 数)，同 数 (观界之观 界 零) (观界之观 界 零) 证 入 界、确 (自同 (观界之观 界 零))。
律 零然投影 曰 并 (同 数 数之零 零) (并 (同 然否 然否之然 然) (同 态 未决之如 恒存)) 证
  确 (并证 (自同 零) (并证 (自同 然) (自同 态之存)))。`;
assertPureClassical('xZhiY+bareXing+implicitQi', xZhiYSrc);
elabAndVerify('xZhiY+bareXing+implicitQi', xZhiYSrc);

const domainSingleSrc = `序。
域 境。
律 域单境 曰 凡 (测 为 由 境 至 然否) (物 为 境)，同 然否 (测 物) (测 物) 证 入 测 物、自反。`;
assertPureClassical('domainSingle', domainSingleSrc);
elabAndVerify('domainSingle', domainSingleSrc, { expectGoalOrigin: 'daoli-goal' });

const domainDualSrc = `序。
域 主 客。
律 域主客 曰 凡 (渡 为 由 主 至 客) (物 为 主)，同 客 (渡 物) (渡 物) 证 入 渡 物、自反。`;
assertPureClassical('domainDual', domainDualSrc);
elabAndVerify('domainDual', domainDualSrc, { expectGoalOrigin: 'daoli-goal' });

const edgeCasesSrc = `序。
域 境。
型 境 曰 甲、乙。
名 无为 为 数 曰 零。
名 以为 为 境 曰 境之甲。
律 边缘词与多入 曰 凡 (甲 乙 丙 一 二 为 数)，并 (同 数 无为 零) (并 (同 境 以为 境之甲) (同 数 一 一)) 证
  入 甲 乙 丙 一 二、
  确 (并证 (自同 零) (并证 (自同 境之甲) (自同 一)))。`;
assertPureClassical('edgeCases', edgeCasesSrc);
elabAndVerify('edgeCases', edgeCasesSrc);
console.log('PASS WEN3-3: 为/由…至…/曰/bare 型/X之Y/其/域/edge cases verified + daoli-goal on 域 theorems');

// 4. Op 15 coverage on new native atoms + compounds, 如 OPEN_LOCUS, 仅观/元仅观 PROJECTED, and 元 guards.
const op15NativeClean = [
  '零',
  '然否',
  '否',
  '其',
  '继',
  '加',
  '固',
  '悖',
  '并',
  '择',
  '固然',
  '自同',
];
for (const word of op15NativeClean) {
  const res = op15(word);
  assert.equal(res.ok, true, `Op 15 failed on ${word}: ${JSON.stringify(res)}`);
  assert.equal(res.has_open_locus, false, `False OPEN_LOCUS on ${word}: ${JSON.stringify(res)}`);
}

const rRu = op15('如未兆疑。');
assert.equal(rRu.ok, true);
assert.equal(rRu.fate, 'OPEN_LOCUS', JSON.stringify(rRu));
assert.ok(rRu.unmapped_glyphs.includes('如'), JSON.stringify(rRu));

const rJin = op15('仅观旧绩。');
assert.equal(rJin.ok, true);
assert.equal(rJin.projected_triggered, true, JSON.stringify(rJin));

const rYuanJin = op15('元仅观旧绩。');
assert.equal(rYuanJin.ok, true);
assert.equal(rYuanJin.projected_triggered, true, JSON.stringify(rYuanJin));

for (const openProbe of ['如元。', '元如。']) {
  const res = op15(openProbe);
  assert.equal(res.ok, true, `Op 15 failed on ${openProbe}: ${JSON.stringify(res)}`);
  assert.equal(res.fate, 'OPEN_LOCUS', `${openProbe} must stay OPEN_LOCUS: ${JSON.stringify(res)}`);
  assert.ok(res.unmapped_glyphs.includes('如'), `${openProbe} must retain 如: ${JSON.stringify(res)}`);
  assert.ok(!JSON.stringify(res).includes('wen_morphology_meta_'), `${openProbe} must not fuse into 元 morphology: ${JSON.stringify(res)}`);
}

for (const nonMeta of ['元并甲。', '元零。']) {
  const res = op15(nonMeta);
  assert.equal(res.ok, true, `Op 15 failed on ${nonMeta}: ${JSON.stringify(res)}`);
  assert.equal(res.has_open_locus, false, `${nonMeta} must not trigger OPEN_LOCUS: ${JSON.stringify(res)}`);
  assert.ok(!JSON.stringify(res).includes('wen_morphology_meta_'), `${nonMeta} must not fuse into 元 morphology: ${JSON.stringify(res)}`);
}
console.log('PASS WEN3-4: Op 15 12 native atoms/compounds clean, 如 OPEN_LOCUS, 仅观/元仅观 PROJECTED, 元 guards intact');

// 5. FW2 ([愿@1] taint drop & [读] isolation) rejected under pure classical syntax.
const fw2ReadSrc = `序。
名 漏读 [读] 为 型 曰 命。`;
assertPureClassical('fw2ReadSrc', fw2ReadSrc);
const fw2ReadRes = invokeJson(elabInst, 1, { source: fw2ReadSrc, export_lean4: false });
assert.equal(fw2ReadRes.ok, false);
assert.equal(fw2ReadRes.code, 'E-READ-IMPORT', JSON.stringify(fw2ReadRes));

const fw2TaintSrc = `序。
愿 立场 曰 「生生」。
名 愿证 [愿@1] 为 然否 曰 然。
函 弃用 (物 为 然否) 为 然否 曰 然。
律 偷渡 [理] 为 然否 曰 弃用 愿证。`;
assertPureClassical('fw2TaintSrc', fw2TaintSrc);
const fw2TaintRes = invokeJson(elabInst, 1, { source: fw2TaintSrc, export_lean4: false });
assert.equal(fw2TaintRes.ok, false);
assert.equal(fw2TaintRes.code, 'E-FW2-TAINT-DROP', JSON.stringify(fw2TaintRes));
console.log('PASS WEN3-5: FW2 [读] isolation & [愿@1] taint drop rejected under pure classical syntax');
