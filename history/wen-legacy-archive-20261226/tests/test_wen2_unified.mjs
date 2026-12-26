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

function invokeJson(modOrInst, op, payload) {
  const raw = typeof payload === 'string' || Buffer.isBuffer(payload)
    ? payload
    : JSON.stringify(payload);
  return JSON.parse(decoder.decode(invokeRaw(modOrInst, op, raw)));
}

// 1. Frozen daoli_kernel_wasm.wasm SHA-256 MUST stay 100% bit-identical.
const kernelBytes = readFileSync(new URL('daoli_kernel_wasm.wasm', releaseDir));
assert.equal(
  createHash('sha256').update(kernelBytes).digest('hex'),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm MUST remain 100% frozen',
);
const kernelInst = new WebAssembly.Instance(new WebAssembly.Module(kernelBytes)).exports;
const elabInst = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('daoli_elab_wasm.wasm', releaseDir)))).exports;
const cggInst = new WebAssembly.Instance(new WebAssembly.Module(readFileSync(new URL('daoli_cgg_wasm.wasm', releaseDir)))).exports;

const op15 = (text) => invokeJson(cggInst, 15, {
  schema_version: 'cgg-wall3-v1',
  mode: 'fiber_chart',
  text,
});

// 2. Verify all 5 canonical specimens:
//    (a) Strictly zero `{`, `}`, `;` in source
//    (b) Elaborate cleanly via daoli_elab_wasm -> DCERT\x01 + 0-axiom Lean 4 export
//    (c) Independently verified by frozen daoli_kernel_wasm Op 1 (verify_dcert_against_goal_bundle)
const specimens = [
  '01_dao_laws.wen',
  '02_yuan_guan.wen',
  '03_open_coinage.wen',
  '04_open_operators.wen',
  '05_form_transform.wen',
];

for (const file of specimens) {
  const src = readFileSync(new URL(file, canonDir), 'utf8');
  assert.ok(!src.includes('{') && !src.includes('}') && !src.includes(';'), `${file} must be brace-free and semicolon-free`);

  const elabRes = invokeJson(elabInst, 1, { source: src, export_lean4: true });
  assert.equal(elabRes.ok, true, `${file} elab failed: ${JSON.stringify(elabRes)}`);
  assert.ok(Array.isArray(elabRes.dcert) && elabRes.dcert.length > 0, `${file} missing dcert byte array`);
  assert.ok(Array.isArray(elabRes.goal_dcert) && elabRes.goal_dcert.length > 0, `${file} missing goal_dcert byte array`);
  assert.ok(
    typeof elabRes.lean4 === 'string' && elabRes.lean4.includes('#print axioms '),
    `${file} S1 root must export Lean 4 with #print axioms check`,
  );

  // Replay directly on frozen daoli_kernel_wasm Op 1 (framed dcert + goal_dcert) & Op 2 (Lean 4 export)
  const certBuf = Buffer.from(elabRes.dcert);
  const goalBuf = Buffer.from(elabRes.goal_dcert);
  const kRes = verifyInKernelWasm(certBuf, goalBuf);
  assert.equal(kRes.ok, true, `${file} frozen kernel Op 1 failed: ${JSON.stringify(kRes)}`);
  const kExp = invokeJson(kernelInst, 2, certBuf);
  assert.equal(kExp.ok, true, `${file} frozen kernel Op 2 failed: ${JSON.stringify(kExp)}`);
  assert.ok(typeof kExp.lean4 === 'string' && kExp.lean4.includes('#print axioms '), `${file} kernel Op 2 missing #print axioms`);
}
const examplesMod = await import(new URL('../web/examples.mjs', import.meta.url).href);
const daoShowcaseSrc = examplesMod.elabExamples?.['文 · 道律篇 (无花括号古文体)'];
assert.ok(typeof daoShowcaseSrc === 'string' && daoShowcaseSrc.length > 0, 'elabExamples must include 文 · 道律篇 (无花括号古文体)');
assert.ok(!daoShowcaseSrc.includes('{') && !daoShowcaseSrc.includes('}') && !daoShowcaseSrc.includes(';'));
const daoShowcaseElab = invokeJson(elabInst, 1, { source: daoShowcaseSrc, export_lean4: true });
assert.equal(daoShowcaseElab.ok, true, `IDE showcase elab failed: ${JSON.stringify(daoShowcaseElab)}`);

// Pure brace-free/semicolon-free classical Wen theorem MUST achieve independent `daoli-goal` referee parity
const pureGoalElab = invokeJson(elabInst, 1, {
  source: '序。\n型 态 曰\n  | 存\n  | 亡。\n名 恒存 : 态 := 态.存。\n律 恒等 [理] : 凡 (甲 : 命)，甲 → 甲 证\n  入 甲 证甲\n  确 证甲。',
  export_lean4: true,
});
assert.equal(pureGoalElab.ok, true, JSON.stringify(pureGoalElab));
assert.equal(pureGoalElab.goal_origin, 'daoli-goal', `expected independent daoli-goal, got ${JSON.stringify(pureGoalElab)}`);
console.log('PASS WEN2 Step 5a: 5 canonical zero-brace/zero-semicolon specimens verified by daoli_elab + frozen daoli_kernel Op 1 + Lean 4 export');

// 3. Verify Op 15 semantics of all 5 canonical themes:
// 3a. 道律篇 classical causal sentence: Guard 1 M3 (`仅观`) -> PROJECTED
const rDao = op15('凡仅观旧绩者，必自盲于外源，非外察，则闭环耗竭。');
assert.equal(rDao.ok, true);
assert.equal(rDao.projected_triggered, true);

// 3b. 元贯篇: `94a37b3a` dual-polarity `元` (`词元` suffix condensation + `元选` prefix lift) & `贯` pass-through
const rYuan = op15('词元合生，元选必贯。');
assert.equal(rYuan.ok, true, JSON.stringify(rYuan));
assert.equal(rYuan.has_open_locus, false, JSON.stringify(rYuan));
assert.ok(JSON.stringify(rYuan).includes('wen_morphology_meta_suffix_x_yuan') && JSON.stringify(rYuan).includes('K4.ExactSummary'), '词元 missing X元 K4.ExactSummary morphology provenance');
assert.ok(JSON.stringify(rYuan).includes('wen_morphology_meta_prefix_yuan_x') && JSON.stringify(rYuan).includes('K6c.QuoteWall4'), '元选 missing 元X K6c.QuoteWall4 morphology provenance');

// 3c. 造符篇: Latin/Greek FreeOpen (`mussel_bed`, `π`), English anchor (`FiberSplit`), and FW2 (`ought`)
const rCoin = op15('若π观mussel_bed，则界盲。');
assert.equal(rCoin.ok, true, JSON.stringify(rCoin));
assert.equal(rCoin.fate, 'OPEN_LOCUS', JSON.stringify(rCoin));
assert.ok(rCoin.unmapped_glyphs.includes('mussel_bed'), JSON.stringify(rCoin));
assert.ok(rCoin.unmapped_glyphs.includes('π'), JSON.stringify(rCoin));
const rAnchor = op15('FiberSplit');
assert.equal(rAnchor.ok, true, JSON.stringify(rAnchor));
assert.equal(rAnchor.has_open_locus, false, JSON.stringify(rAnchor));
const rOught = op15('若实则ought');
assert.equal(rOught.stratum, 'S3');
assert.equal(rOught.status, 'REJECTED_FW2');

// 3d. 开合篇: `LD3` open operators (`兆/疑/礼/忍/刚/庸/主/客/贯`) vs `如` (`OPEN_LOCUS`)
const rLd3 = op15('兆显而疑，守礼而忍，不刚而庸，主客相贯。');
assert.equal(rLd3.ok, true, JSON.stringify(rLd3));
assert.equal(rLd3.has_open_locus, false, JSON.stringify(rLd3));
const rRu = op15('如未兆疑。');
assert.equal(rRu.fate, 'OPEN_LOCUS');
assert.ok(rRu.unmapped_glyphs.includes('如'));

// 3e. 文码篇: Wall 4 quote preservation (no `{}`; `「…」` atomic) & StanceCap / `[读]` guards in brace-free 严文
const rForm = op15('「若(损耗 > 内储, 警(1), 续(0))」');
assert.equal(rForm.ok, true);
assert.equal(rForm.parse_count, 1);

const rBraceFreeReadErr = invokeJson(elabInst, 1, {
  source: '序。\n名 漏读 [读] : 型0 := 命。',
  export_lean4: false,
});
assert.equal(rBraceFreeReadErr.code, 'E-READ-IMPORT');

const rBraceFreeFw2Err = invokeJson(elabInst, 1, {
  source: '序。\n愿 立场 : 「生生」。\n名 H [愿@1] : DBool := btrue。\n律 偷渡 [理] : DBool := 令 _ := H、btrue。',
  export_lean4: false,
});
assert.equal(rBraceFreeFw2Err.code, 'E-FW2-TAINT-DROP');

console.log('PASS WEN2 Step 5b: Op 15 dual-polarity 元, LD3, FreeOpen, Wall 4 quotes, and brace-free [U]/FW2 guards verified');
