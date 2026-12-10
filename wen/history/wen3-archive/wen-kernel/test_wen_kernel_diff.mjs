// Differential verification harness for pure-Wen self-hosted μCIC kernel (`wen-kernel.wasm`)
// against frozen Rust `daoli_kernel_wasm.wasm` v1.1.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, readdirSync } from 'node:fs';
import { bundle } from './bundle.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23 (--no-maglev)');

const sha = (b) => createHash('sha256').update(b).digest('hex');
const utf8 = new TextDecoder('utf-8', { fatal: true });

// 1. Verify frozen daoli_kernel_wasm.wasm is untouched.
const frozenPath = new URL('../target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm', import.meta.url);
const frozenBytes = readFileSync(frozenPath);
assert.equal(frozenBytes.length, 178251, 'frozen daoli_kernel_wasm.wasm size must remain 178251 B');
assert.equal(
  sha(frozenBytes),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'frozen daoli_kernel_wasm.wasm SHA-256 must remain untouched',
);
const frozenMod = new WebAssembly.Module(frozenBytes);

// 2. WASM section & zero-float bytecode scanner.
function wasmSections(b) {
  let p = 8;
  const out = [];
  const u = () => {
    let n = 0, k = 0;
    while (true) {
      const x = b[p++];
      n += (x & 127) * 2 ** k;
      if (!(x & 128)) return n;
      k += 7;
    }
  };
  while (p < b.length) {
    const id = b[p++];
    const len = u();
    out.push({ id, start: p, end: p + len });
    p += len;
  }
  assert.equal(p, b.length, 'WASM section framing');
  return out;
}

function assertZeroFloats(b, label) {
  const secs = wasmSections(b);
  const typeSec = secs.find((s) => s.id === 1);
  assert.ok(typeSec, `${label}: missing type section`);
  let p = typeSec.start;
  const u = () => {
    let n = 0, k = 0;
    while (true) {
      const x = b[p++];
      n += (x & 127) * 2 ** k;
      if (!(x & 128)) return n;
      k += 7;
    }
  };
  const count = u();
  for (let i = 0; i < count; i++) {
    assert.equal(b[p++], 0x60, `${label}: expected functype`);
    const np = u();
    for (let j = 0; j < np; j++) {
      const vt = b[p++];
      assert.ok(vt !== 0x7d && vt !== 0x7c, `${label}: float param type found`);
    }
    const nr = u();
    for (let j = 0; j < nr; j++) {
      const vt = b[p++];
      assert.ok(vt !== 0x7d && vt !== 0x7c, `${label}: float result type found`);
    }
  }
  const codeSec = secs.find((s) => s.id === 10);
  assert.ok(codeSec, `${label}: missing code section`);
  p = codeSec.start;
  const fnCount = u();
  const FLOAT_OPS = new Set([
    0x2a, 0x2b, 0x38, 0x39, 0x43, 0x44,
    ...Array.from({ length: 12 }, (_, i) => 0x5b + i),
    ...Array.from({ length: 28 }, (_, i) => 0x8b + i),
    ...Array.from({ length: 9 }, (_, i) => 0xb7 + i),
  ]);
  for (let f = 0; f < fnCount; f++) {
    const sz = u();
    const end = p + sz;
    const locals = u();
    for (let i = 0; i < locals; i++) {
      u();
      const lt = b[p++];
      assert.ok(lt !== 0x7d && lt !== 0x7c, `${label}: float local type found`);
    }
    while (p < end) {
      const op = b[p++];
      assert.ok(!FLOAT_OPS.has(op), `${label}: float opcode 0x${op.toString(16)} found`);
      if ([2, 3, 4].includes(op)) p++;
      else if ([0x0c, 0x0d, 0x10, 0x12, 0x20, 0x21, 0x22, 0x23, 0x24, 0x3f, 0x40].includes(op)) u();
      else if (op === 0x0e) { const n = u(); for (let i = 0; i <= n; i++) u(); }
      else if ([0x11, 0x13, 0x28, 0x29, 0x2d, 0x36, 0x37, 0x3a].includes(op)) { u(); u(); }
      else if (op === 0x41 || op === 0x42) { while (b[p++] & 128) {} }
    }
    assert.equal(p, end);
  }
}

function invoke(mod, op, input = Buffer.alloc(0)) {
  const e = new WebAssembly.Instance(mod).exports;
  e.daoli_reset();
  const p = e.daoli_alloc(input.length) >>> 0;
  new Uint8Array(e.memory.buffer, p, input.length).set(input);
  const res = BigInt.asUintN(64, e.daoli_invoke(op, p, input.length));
  return Buffer.from(new Uint8Array(e.memory.buffer, Number(res >> 32n), Number(res & 0xffffffffn)));
}

// 3. Compile wen-kernel via BOTH wen-stage2.wasm AND daoli_stage0_wasm.wasm.
const wenSource = bundle();
const stage0Mod = new WebAssembly.Module(
  readFileSync(new URL('../target/wasm32-unknown-unknown/release/daoli_stage0_wasm.wasm', import.meta.url)),
);
const stage2Mod = new WebAssembly.Module(
  readFileSync(new URL('../target/phase4b/wen-stage2.wasm', import.meta.url)),
);

const wenFromStage0Bytes = invoke(stage0Mod, 1, Buffer.from(wenSource, 'utf8'));
assert.equal(wenFromStage0Bytes[0], 0, `stage0 compile failed: ${wenFromStage0Bytes.toString('utf8', 0, 512)}`);
assert.equal(WebAssembly.validate(wenFromStage0Bytes), true);
const wenFromStage0Mod = new WebAssembly.Module(wenFromStage0Bytes);
assert.deepEqual(WebAssembly.Module.imports(wenFromStage0Mod), []);
assertZeroFloats(wenFromStage0Bytes, 'wen-kernel (stage0)');

const wenBytes = invoke(stage2Mod, 1, Buffer.from(wenSource, 'utf8'));
assert.equal(wenBytes[0], 0, `stage2 compile failed: ${wenBytes.toString('utf8', 0, 512)}`);
assert.equal(WebAssembly.validate(wenBytes), true);
const wenMod = new WebAssembly.Module(wenBytes);
assert.deepEqual(WebAssembly.Module.imports(wenMod), []);
assertZeroFloats(wenBytes, 'wen-kernel (stage2)');

for (const exp of ['memory', 'daoli_alloc', 'daoli_reset', 'daoli_invoke']) {
  assert.ok(
    WebAssembly.Module.exports(wenMod).some((e) => e.name === exp),
    `missing buffer ABI export ${exp}`,
  );
}
for (const [label, m] of [['stage2', wenMod], ['stage0', wenFromStage0Mod]]) {
  const e = new WebAssembly.Instance(m).exports;
  e.daoli_reset();
  const p0 = e.daoli_alloc(32);
  assert.notEqual(e.daoli_alloc(32), p0, `${label}: bump alloc advances`);
  e.daoli_reset();
  assert.equal(e.daoli_alloc(32), p0, `${label}: reset rewinds cursor`);
}
console.log(
  `PASS compile: stage2->wen-kernel.wasm ${wenBytes.length} B (0 imports, 0 floats), stage0->${wenFromStage0Bytes.length} B`,
);

// Wire helpers
const u32 = (n) => {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
};
const strWire = (s) => {
  const buf = Buffer.isBuffer(s) ? s : Buffer.from(s, 'utf8');
  return Buffer.concat([u32(buf.length), buf]);
};
const taintWire = (stratum, offers = [], effVars = []) => Buffer.concat([
  Buffer.from([stratum]),
  u32(offers.length), ...offers.map(u32),
  u32(effVars.length), ...effVars.map(u32),
]);
const S1 = taintWire(1);
const U = taintWire(4);
const L0 = Buffer.from([0]);
const L1 = Buffer.from([1, 0]);
const LSucc = (l) => Buffer.concat([Buffer.from([1]), l]);
const LMax = (a, b) => Buffer.concat([Buffer.from([2]), a, b]);
const LIMax = (a, b) => Buffer.concat([Buffer.from([3]), a, b]);
const LParam = (p) => Buffer.concat([Buffer.from([4]), u32(p)]);
const TSort = (l) => Buffer.concat([Buffer.from([0]), l]);
const TVar = (i) => Buffer.concat([Buffer.from([1]), u32(i)]);
const TConst = (id, lvls = [], effs = []) => Buffer.concat([
  Buffer.from([2]), u32(id), u32(lvls.length), ...lvls, u32(effs.length), ...effs,
]);
const TPi = (role, dom, cod, de = S1, le = S1) => Buffer.concat([Buffer.from([3, role]), de, le, dom, cod]);
const TLam = (role, dom, body, de = S1, ce = S1) => Buffer.concat([Buffer.from([4, role]), de, ce, dom, body]);
const TApp = (f, a) => Buffer.concat([Buffer.from([5]), f, a]);
const TLet = (dom, val, body) => Buffer.concat([Buffer.from([6]), dom, val, body]);

function declDefWire({
  id, name, levelParams = 0, effParams = 0, eff = S1,
  partial = false, transparent = false, constraints = [], ty, val,
}) {
  return Buffer.concat([
    Buffer.from([1]), u32(id), strWire(name), u32(levelParams), u32(effParams), eff,
    Buffer.from([partial ? 1 : 0, transparent ? 1 : 0]),
    u32(constraints.length), ...constraints.flatMap(([p, l]) => [u32(p), l]),
    ty, val,
  ]);
}
function declThmWire({
  id, name, levelParams = 0, effParams = 0, eff = S1,
  partial = false, constraints = [], ty, proof,
}) {
  return Buffer.concat([
    Buffer.from([2]), u32(id), strWire(name), u32(levelParams), u32(effParams), eff,
    Buffer.from([partial ? 1 : 0]),
    u32(constraints.length), ...constraints.flatMap(([p, l]) => [u32(p), l]),
    ty, proof,
  ]);
}
function declIndWire({
  id, name, levelParams = 0, effParams = 0, eff = S1, numParams = 0, mutualCount = 1,
  recId, recName, constraints = [], ty, ctors,
}) {
  return Buffer.concat([
    Buffer.from([3]), u32(id), strWire(name), u32(levelParams), u32(effParams), eff,
    u32(numParams), u32(mutualCount), u32(recId), strWire(recName),
    u32(constraints.length), ...constraints.flatMap(([p, l]) => [u32(p), l]),
    ty, u32(ctors.length), ...ctors.flatMap(([cid, cname, cty]) => [u32(cid), strWire(cname), cty]),
  ]);
}
function declOfferWire({ id, name, summary = '', hasLeanAnchors = false }) {
  return Buffer.concat([Buffer.from([4]), u32(id), strWire(name), strWire(summary), Buffer.from([hasLeanAnchors ? 1 : 0])]);
}
function declReadingWire({ id, name, summary = '' }) {
  return Buffer.concat([Buffer.from([5]), u32(id), strWire(name), strWire(summary)]);
}
function sealBundle(rootId, decls) {
  const payload = Buffer.concat([Buffer.from('DCERT\x01', 'ascii'), u32(1), u32(rootId), u32(decls.length), ...decls]);
  return Buffer.concat([payload, createHash('sha256').update(payload).digest()]);
}

let diffCount = 0;

function diffOp(label, op, input, extraCheck = null) {
  diffCount++;
  const rawFrozen = invoke(frozenMod, op, input);
  const rawStage2 = invoke(wenMod, op, input);
  const rawStage0 = invoke(wenFromStage0Mod, op, input);
  const s0Text = utf8.decode(rawStage0);
  const s2Text = utf8.decode(rawStage2);
  if (s0Text === 'E-LIMIT:MEMORY_BUDGET') {
    const w2 = JSON.parse(s2Text);
    assert.equal(w2.ok, false, `${label}: stage0 hit static E-LIMIT:MEMORY_BUDGET, expected stage2 failure`);
    assert.equal(w2.code, 'E-LIMIT:MEMORY_BUDGET', `${label}: stage2 code mismatch`);
  } else {
    assert.deepEqual(rawStage0, rawStage2, `${label}: stage0 vs stage2 wen-kernel mismatch`);
  }

  if (op === 3) {
    assert.equal(utf8.decode(rawStage2), utf8.decode(rawFrozen), `${label}: sha256 mismatch`);
    return;
  }
  const f = JSON.parse(utf8.decode(rawFrozen));
  const w = JSON.parse(utf8.decode(rawStage2));
  if (op === 4) {
    assert.equal(w.ok, f.ok);
    assert.equal(w.kernel, f.kernel);
    assert.equal(w.version, f.version);
    assert.equal(w.zero_wasi, f.zero_wasi);
    assert.equal(w.max_heap_bytes, f.max_heap_bytes);
    assert.deepEqual(w.ceilings, f.ceilings);
    assert.deepEqual(w.defaults, f.defaults);
    return;
  }
  assert.equal(w.ok, f.ok, `${label}: ok mismatch wen=${JSON.stringify(w)} frozen=${JSON.stringify(f)}`);
  if (f.ok) {
    assert.equal(w.root_id, f.root_id, `${label}: root_id`);
    assert.equal(w.sha256, f.sha256, `${label}: sha256`);
    if (op === 1 || op === 5) {
      assert.equal(w.stratum, f.stratum, `${label}: stratum`);
      assert.ok(w.traversals > 0, `${label}: traversals > 0`);
    }
    if (op === 2 || op === 6) {
      assert.equal(w.lean4, f.lean4, `${label}: lean4 export mismatch`);
    }
  } else {
    assert.equal(w.code, f.code, `${label}: error code mismatch wen=${w.code} vs frozen=${f.code}`);
  }
  if (extraCheck) extraCheck(w, f);
}

function diffOp1(label, cert, goal, extraCheck = null) {
  diffOp(label, 1, Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(goal.length), goal]), extraCheck);
}
function diffOp5(label, cert, goal, budget = [0, 0, 0, 0, 0], extraCheck = null) {
  diffOp(label, 5, Buffer.concat([...budget.map(u32), u32(cert.length), cert, u32(goal.length), goal]), extraCheck);
}
function diffOp6(label, cert, budget = [0, 0, 0, 0, 0], extraCheck = null) {
  diffOp(label, 6, Buffer.concat([...budget.map(u32), u32(cert.length), cert]), extraCheck);
}

// --- Stage (a): SHA-256, info, unknown op, DCERT framing & checksum ---
for (const [label, buf] of [
  ['sha256 empty', Buffer.alloc(0)],
  ['sha256 abc', Buffer.from('abc')],
  ['sha256 55B', Buffer.alloc(55, 0x61)],
  ['sha256 56B', Buffer.alloc(56, 0x62)],
  ['sha256 64B', Buffer.alloc(64, 0x63)],
  ['sha256 129B', Buffer.alloc(129, 0x64)],
  ['sha256 0..255', Buffer.from(Array.from({ length: 256 }, (_, i) => i))],
]) {
  diffOp(label, 3, buf);
}
diffOp('op 4 kernel info', 4, Buffer.alloc(0));
diffOp('op 99 unknown', 99, Buffer.alloc(0));

const fix = (name) => readFileSync(new URL(`../tests/fixtures/${name}.dcert`, import.meta.url));
const cert = fix('add_2_3_eq_5');
const goal = fix('goal');

diffOp1('add_2_3_eq_5 valid', cert, goal);
diffOp('add_2_3_eq_5 op 2 Lean4 export', 2, cert);
diffOp1('wrong_goal', cert, fix('wrong_goal'));
diffOp1('different_vocabulary', cert, fix('different_vocabulary'));
diffOp1('partial rejected', fix('partial'), goal);
diffOp1('dead_let FW2 taint drop', fix('dead_let'), goal);
diffOp1('u_leak [U] rejected', fix('u_leak'), goal);
diffOp1('offer [S3] rejected', fix('offer'), goal);

// DCERT framing negative controls
const tampered = Buffer.from(cert); tampered[12] ^= 1;
const badMagic = Buffer.from(cert); badMagic[0] = 65;
const badVer = Buffer.from(cert); badVer.writeUInt32LE(2, 6);
const badVerValidSum = Buffer.concat([badVer.subarray(0, -32), createHash('sha256').update(badVer.subarray(0, -32)).digest()]);
diffOp1('tampered checksum', tampered, goal);
diffOp1('bad magic', badMagic, goal);
diffOp1('bad version (tampered checksum)', badVer, goal);
diffOp1('bad version (valid checksum)', badVerValidSum, goal);
diffOp1('trailing bytes on cert', Buffer.concat([cert, Buffer.from([42])]), goal);
diffOp('trailing bytes on op 1 packet', 1, Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(goal.length), goal, Buffer.from([7])]));
diffOp('empty goal length', 1, Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(0)]));
diffOp('truncated header', 1, Buffer.alloc(8));
diffOp1('truncated cert', cert.subarray(0, 20), goal);
diffOp('op 6 trailing bytes', 6, Buffer.concat([Buffer.alloc(20), u32(cert.length), cert, Buffer.from([1])]));

// Non-strictly-increasing taint sets & bad UTF-8 & invalid tags
const dupOfferCert = sealBundle(1, [declDefWire({ id: 1, name: 'd', eff: taintWire(2, [5, 5]), ty: TSort(L1), val: TSort(L0) })]);
const descEffVarCert = sealBundle(1, [declDefWire({ id: 1, name: 'd', effParams: 3, eff: taintWire(1, [], [2, 1]), ty: TSort(L1), val: TSort(L0) })]);
const badUtf8Cert = sealBundle(1, [declDefWire({ id: 1, name: Buffer.from([0xff, 0xfe]), ty: TSort(L1), val: TSort(L0) })]);
const missingRootCert = sealBundle(99, [declDefWire({ id: 1, name: 'd', ty: TSort(L1), val: TSort(L0) })]);
const badTagCert = (() => {
  const p = Buffer.concat([Buffer.from('DCERT\x01'), u32(1), u32(1), u32(1), Buffer.from([99])]);
  return Buffer.concat([p, createHash('sha256').update(p).digest()]);
})();
diffOp1('duplicate taint offer ID rejected', dupOfferCert, dupOfferCert);
diffOp1('descending taint eff_var ID rejected', descEffVarCert, descEffVarCert);
diffOp1('invalid UTF-8 rejected', badUtf8Cert, badUtf8Cert);
diffOp1('missing root rejected', missingRootCert, missingRootCert);
diffOp1('invalid decl tag rejected', badTagCert, goal);

// --- Step 5B all 15 fixtures ---
for (const fname of readdirSync(new URL('../tests/fixtures/step5b', import.meta.url)).sort()) {
  const d = readFileSync(new URL(`../tests/fixtures/step5b/${fname}`, import.meta.url));
  diffOp1(`step5b/${fname} op 1`, d, d);
  diffOp(`step5b/${fname} op 2`, 2, d);
}

// --- Stage (b): Universe levels & acyclicity (K-ATK-1) ---
const directCycle = sealBundle(1, [declDefWire({ id: 1, name: 'cyc', levelParams: 1, constraints: [[0, LSucc(LParam(0))]], ty: TSort(L1), val: TSort(L0) })]);
const mutualCycle = sealBundle(1, [declDefWire({ id: 1, name: 'mcyc', levelParams: 2, constraints: [[0, LParam(1)], [1, LSucc(LParam(0))]], ty: TSort(L1), val: TSort(L0) })]);
const levelOob = sealBundle(1, [declDefWire({ id: 1, name: 'loob', levelParams: 1, ty: TSort(LSucc(LParam(1))), val: TSort(L0) })]);
const levelArityBad = sealBundle(2, [
  declDefWire({ id: 1, name: 'p', levelParams: 1, ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'bad', ty: TSort(L1), val: TConst(1, [L0, L1]) }),
]);
let imax63 = L0;
for (let i = 0; i < 63; i++) imax63 = LIMax(imax63, LParam(i));
const level63Diff = sealBundle(1, [declDefWire({
  id: 1, name: 'b63', levelParams: 63,
  ty: TSort(LSucc(imax63)),
  val: TSort(LMax(imax63, L0)),
})]);
diffOp1('K-ATK-1 direct level cycle', directCycle, directCycle);
diffOp1('K-ATK-1 mutual level cycle', mutualCycle, mutualCycle);
diffOp1('K-ATK-1 level param out of scope', levelOob, levelOob);
diffOp1('K-ATK-1 level arity mismatch', levelArityBad, levelArityBad);
diffOp1('K-ATK-1 >= 63 imax rhs params hits branch cap', level63Diff, level63Diff);

// --- Stage (c): FW2 Taint Lattice & Isolation (K-ATK-5..8) ---
const s1WithOffer = sealBundle(1, [declDefWire({ id: 1, name: 's1o', eff: taintWire(1, [7]), ty: TSort(L1), val: TSort(L0) })]);
const uInTerm = sealBundle(1, [declDefWire({ id: 1, name: 'ut', ty: TSort(L1), val: TLam(3, TSort(L0), TVar(0), U, S1) })]);
const offerInEnv = sealBundle(1, [declOfferWire({ id: 1, name: 'off', hasLeanAnchors: false })]);
const offerAnchorInEnv = sealBundle(1, [declOfferWire({ id: 1, name: 'offa', hasLeanAnchors: true })]);
const readingInEnv = sealBundle(1, [declReadingWire({ id: 1, name: 'rd' })]);
const captureDrop = sealBundle(1, [declDefWire({
  id: 1, name: 'capdrop', eff: taintWire(2, [7]),
  ty: TPi(3, TSort(L0), TPi(3, TSort(L0), TSort(L0), taintWire(2, [7]), S1)),
  val: TLam(3, TSort(L0), TLam(3, TSort(L0), TVar(1), S1, S1), taintWire(2, [7]), S1),
})]);
const domEffMismatchReal = sealBundle(3, [
  declDefWire({ id: 1, name: 's2val', eff: taintWire(2, [9]), ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'f', ty: TPi(3, TSort(L1), TSort(L1), S1, S1), val: TLam(3, TSort(L1), TVar(0)) }),
  declDefWire({ id: 3, name: 'app', eff: taintWire(2, [9]), ty: TSort(L1), val: TApp(TConst(2), TConst(1)) }),
]);
const effScopeBad = sealBundle(1, [declDefWire({ id: 1, name: 'es', effParams: 1, eff: taintWire(1, [], [1]), ty: TSort(L1), val: TSort(L0) })]);
const effArityBad = sealBundle(2, [
  declDefWire({ id: 1, name: 'p', effParams: 1, ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'ea', ty: TSort(L1), val: TConst(1, [], []) }),
]);
diffOp1('K-ATK-5 S1 with offers rejected', s1WithOffer, s1WithOffer);
diffOp1('K-ATK-7 [U] in Lam domain rejected', uInTerm, uInTerm);
diffOp1('K-ATK-8 bodyless [S3] offer in logical env rejected', offerInEnv, offerInEnv);
diffOp1('K-ATK-8 [S3] offer with lean_anchors rejected', offerAnchorInEnv, offerAnchorInEnv);
diffOp1('K-ATK-7 [U] reading in logical env rejected', readingInEnv, readingInEnv);
diffOp1('K-ATK-5 closure capture taint drop rejected', captureDrop, captureDrop);
diffOp1('K-ATK-5 domain effect mismatch rejected', domEffMismatchReal, domEffMismatchReal);
diffOp1('K-ATK-5 eff var out of scope', effScopeBad, effScopeBad);
diffOp1('K-ATK-5 eff arity mismatch', effArityBad, effArityBad);

// --- Stage (d)/(e): Inductive positivity, subsingleton, core errors & deep iterative stack ---
const nonPosDirect = sealBundle(1, [declIndWire({
  id: 1, name: 'Bad', recId: 3, recName: 'Bad.rec', ty: TSort(L0),
  ctors: [[2, 'mk', TPi(3, TPi(3, TConst(1), TSort(L0)), TConst(1))]],
})]);
const nonPosAlias = sealBundle(10, [
  declDefWire({ id: 1, name: 'Neg', transparent: true, ty: TPi(3, TSort(L1), TSort(L1)), val: TLam(3, TSort(L1), TPi(3, TVar(0), TSort(L0))) }),
  declIndWire({
    id: 10, name: 'BadAlias', recId: 12, recName: 'BadAlias.rec', ty: TSort(L1),
    ctors: [[11, 'mk', TPi(3, TApp(TConst(1), TConst(10)), TConst(10))]],
  }),
]);
const nestedInd = sealBundle(10, [
  declIndWire({ id: 1, name: 'Box', numParams: 1, recId: 3, recName: 'Box.rec', ty: TPi(3, TSort(L1), TSort(L1)), ctors: [[2, 'mk', TPi(3, TSort(L1), TPi(3, TVar(0), TApp(TConst(1), TVar(1))))]] }),
  declIndWire({ id: 10, name: 'Nest', recId: 12, recName: 'Nest.rec', ty: TSort(L1), ctors: [[11, 'mk', TPi(3, TApp(TConst(1), TConst(10)), TConst(10))]] }),
]);
diffOp1('K-ATK-2 direct non-strictly-positive inductive rejected', nonPosDirect, nonPosDirect);
diffOp1('K-ATK-2 alias-hidden negative inductive rejected', nonPosAlias, nonPosAlias);
diffOp1('K-ATK-2 nested inductive rejected', nestedInd, nestedInd);

// Subsingleton: 2-ctor Prop inductive allows_large_elim = false -> rec has 0 level params
const dOrInd = declIndWire({
  id: 10, name: 'DOr', numParams: 2, recId: 13, recName: 'DOr.rec',
  ty: TPi(3, TSort(L0), TPi(3, TSort(L0), TSort(L0))),
  ctors: [
    [11, 'inl', TPi(3, TSort(L0), TPi(3, TSort(L0), TPi(5, TVar(1), TApp(TApp(TConst(10), TVar(2)), TVar(1)))))],
    [12, 'inr', TPi(3, TSort(L0), TPi(3, TSort(L0), TPi(5, TVar(0), TApp(TApp(TConst(10), TVar(2)), TVar(1)))))],
  ],
});
const badSubsingletonElim = sealBundle(20, [
  dOrInd,
  declDefWire({ id: 20, name: 'bad_elim', ty: TSort(L1), val: TConst(13, [L1]) }),
]);
diffOp1('K-ATK-3 2-ctor Prop large elim forbidden', badSubsingletonElim, badSubsingletonElim);

// Core errors
diffOp1('unbound var', sealBundle(1, [declDefWire({ id: 1, name: 'u', ty: TSort(L1), val: TVar(0) })]), goal);
diffOp1('unknown const', sealBundle(2, [declDefWire({ id: 2, name: 'k', ty: TSort(L1), val: TConst(1) })]), goal);
diffOp1('forward const ref', sealBundle(1, [declDefWire({ id: 1, name: 'f', ty: TSort(L1), val: TConst(2) })]), goal);
diffOp1('duplicate const id', sealBundle(1, [
  declDefWire({ id: 1, name: 'a', ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 1, name: 'b', ty: TSort(L1), val: TSort(L0) }),
]), goal);
diffOp1('not a function', sealBundle(1, [declDefWire({ id: 1, name: 'nf', ty: TSort(L1), val: TApp(TSort(L0), TSort(L0)) })]), goal);
diffOp1('not a sort', sealBundle(1, [declDefWire({ id: 1, name: 'ns', ty: TSort(L0), val: TSort(L0) })]), goal);
diffOp1('thm not Prop', sealBundle(1, [declThmWire({ id: 1, name: 'tp', ty: TSort(L1), proof: TSort(L0) })]), goal);
diffOp1('invalid let type', sealBundle(1, [declDefWire({ id: 1, name: 'lt', ty: TSort(L1), val: TLet(TConst(99), TSort(L0), TSort(L0)) })]), goal);

// Deep iterative chain (depth 1200 with max_depth=2048): must pass with O(1) WASM stack!
const dTrueInd = declIndWire({ id: 1, name: 'DTrue', recId: 3, recName: 'DTrue.rec', ty: TSort(L0), ctors: [[2, 'intro', TConst(1)]] });
const idFn = declDefWire({ id: 4, name: 'idP', ty: TPi(3, TSort(L0), TSort(L0)), val: TLam(3, TSort(L0), TVar(0)) });
let deepTerm = TSort(L0);
for (let i = 0; i < 1200; i++) deepTerm = TApp(TConst(4), deepTerm);
const deepCert = sealBundle(5, [dTrueInd, idFn, declDefWire({ id: 5, name: 'deep', ty: TSort(L1), val: deepTerm })]);
diffOp5('deep 1200-App iterative chain (max_depth=2048)', deepCert, deepCert, [0, 0, 0, 2048, 0]);
diffOp5('depth limit enforced (max_depth=100 on 1200-App)', deepCert, deepCert, [0, 0, 0, 100, 0]);

// --- test_kernel_wasm.mjs (a)-(f) differential gates ---
const s2Cert = sealBundle(1, [declDefWire({ id: 1, name: 's2d', eff: taintWire(2, [7]), ty: TSort(L1), val: TSort(L0) })]);
const s3Cert = sealBundle(1, [declDefWire({ id: 1, name: 's3d', eff: taintWire(3, [9]), ty: TSort(L1), val: TSort(L0) })]);
diffOp('gate (a) op 2 S2 rejected', 2, s2Cert);
diffOp('gate (a) op 2 S3 rejected', 2, s3Cert);
diffOp6('gate (a) op 6 S2 rejected', s2Cert);
diffOp6('gate (a) op 6 S3 rejected', s3Cert);
diffOp5('gate (a) op 5 S2 accepted', s2Cert, s2Cert);

const pInl = TApp(TApp(TApp(TConst(11), TConst(1)), TConst(1)), TConst(2));
const pInr = TApp(TApp(TApp(TConst(12), TConst(1)), TConst(1)), TConst(2));
const dEqInd = declIndWire({
  id: 20, name: 'DEq', levelParams: 1, numParams: 2, recId: 22, recName: 'DEq.rec',
  ty: TPi(3, TSort(LParam(0)), TPi(4, TVar(0), TPi(4, TVar(1), TSort(L0)))),
  ctors: [[21, 'refl', TPi(3, TSort(LParam(0)), TPi(4, TVar(0), TApp(TApp(TApp(TConst(20, [LParam(0)]), TVar(1)), TVar(0)), TVar(0))))]],
});
const orTy = TApp(TApp(TConst(10), TConst(1)), TConst(1));
const piCert = sealBundle(30, [
  dTrueInd, dOrInd, dEqInd,
  declDefWire({ id: 30, name: 'or_pi', ty: TApp(TApp(TApp(TConst(20, [L0]), orTy), pInl), pInr), val: TApp(TApp(TConst(21, [L0]), orTy), pInl) }),
]);
diffOp5('gate (b) PI-before-App Or.inl vs Or.inr', piCert, piCert);

const natInd = declIndWire({ id: 1, name: 'DNat', recId: 4, recName: 'DNat.rec', ty: TSort(L1), ctors: [[2, 'zero', TConst(1)], [3, 'succ', TPi(3, TConst(1), TConst(1))]] });
const nTy = TConst(1), n2n = TPi(3, nTy, nTy);
const combDef = declDefWire({ id: 10, name: 'comb', transparent: true, ty: TPi(3, nTy, n2n), val: TLam(3, nTy, TLam(3, nTy, TVar(1))) });
const towerDecls = [natInd, dEqInd, combDef, declDefWire({ id: 30, name: 'd0', transparent: true, ty: n2n, val: TLam(3, nTy, TVar(0)) })];
for (let k = 1; k <= 16; k++) {
  const callPrev = TApp(TConst(30 + k - 1), TVar(0));
  towerDecls.push(declDefWire({ id: 30 + k, name: `d${k}`, transparent: true, ty: n2n, val: TLam(3, nTy, TApp(TApp(TConst(10), callPrev), callPrev)) }));
}
const zero = TConst(2), one = TApp(TConst(3), zero), betaZero = TApp(TLam(3, nTy, TVar(0)), zero);
const towerEqCert = sealBundle(50, [...towerDecls, declDefWire({ id: 50, name: 'tower_eq', ty: TApp(TApp(TApp(TConst(20, [L1]), nTy), TApp(TConst(46), betaZero)), TApp(TConst(46), zero)), val: TApp(TApp(TConst(21, [L1]), nTy), TApp(TConst(46), zero)) })]);
const towerNeqCert = sealBundle(50, [...towerDecls, declDefWire({ id: 50, name: 'tower_neq', ty: TApp(TApp(TApp(TConst(20, [L1]), nTy), TApp(TConst(46), zero)), TApp(TConst(46), one)), val: TApp(TApp(TConst(21, [L1]), nTy), TApp(TConst(46), zero)) })]);
diffOp5('gate (c) lazy same-head delta tower equal', towerEqCert, towerEqCert, [5_000, 64, 100_000, 512, 0]);
diffOp5('gate (c) lazy same-head delta tower unequal', towerNeqCert, towerNeqCert, [10_000, 64, 200_000, 512, 0]);

let tree = Buffer.concat([Buffer.from([1]), u32(0)]);
for (let d = 0; d < 19; d++) tree = Buffer.concat([Buffer.from([5]), tree, tree]);
const hugeMemCert = sealBundle(1, [declDefWire({ id: 1, name: 'huge', ty: TSort(L1), val: tree })]);
diffOp5('gate (d) memory budget E-LIMIT:MEMORY_BUDGET without trap', hugeMemCert, hugeMemCert, [0, 0, 50_000_000, 1024, 32 * 1024 * 1024]);

const u = LParam(0), v = LParam(1);
const lvlA = LMax(u, LIMax(L1, v)), lvlB = LMax(LIMax(L1, v), u), lvlType = TSort(LSucc(lvlA)), lvlEqUniv = LSucc(LSucc(lvlA));
const lvlDiffCert = sealBundle(30, [dEqInd, declDefWire({ id: 30, name: 'lvl_diff', levelParams: 2, ty: TApp(TApp(TApp(TConst(20, [lvlEqUniv]), lvlType), TSort(lvlA)), TSort(lvlB)), val: TApp(TApp(TConst(21, [lvlEqUniv]), lvlType), TSort(lvlA)) })]);
diffOp1('gate (e) different-but-equal levels (level_branches > 0)', lvlDiffCert, lvlDiffCert, (w) => {
  assert.ok(w.level_branches > 0, `expected level_branches > 0, got ${w.level_branches}`);
});

const unrefS3Cert = sealBundle(2, [
  declDefWire({ id: 1, name: 'unused_s3_decl', eff: taintWire(3, [9]), ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'clean_exported_root', eff: S1, ty: TSort(L1), val: TSort(L0) }),
]);
diffOp('gate (f) transitive-cone export omits unreferenced S3', 2, unrefS3Cert);

const tyRefEpCert = sealBundle(2, [
  declDefWire({ id: 1, name: 'used_ep_in_ty', effParams: 1, eff: S1, ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'bad_ty_root', eff: S1, ty: TPi(3, TConst(1, [], [S1]), TSort(L1)), val: TLam(3, TConst(1, [], [S1]), TSort(L0)) }),
]);
diffOp('gate (f) root ty referencing eff_params rejected', 2, tyRefEpCert);

const longHelper = declDefWire({ id: 1, name: 'k'.repeat(512 * 1024), ty: TSort(L1), val: TSort(L0) });
const combineFn = declDefWire({ id: 2, name: 'pair', ty: TPi(3, TSort(L1), TPi(3, TSort(L1), TSort(L1))), val: TLam(3, TSort(L1), TLam(3, TSort(L1), TSort(L0))) });
let bigTree = TConst(1);
for (let d = 0; d < 8; d++) bigTree = TApp(TApp(TConst(2), bigTree), bigTree);
const longExportCert = sealBundle(3, [longHelper, combineFn, declDefWire({ id: 3, name: 'long_export_root', ty: TSort(L1), val: bigTree })]);
diffOp('gate (f) op 2 long-name export returns E-LIMIT:MEMORY_BUDGET', 2, longExportCert);
diffOp6('gate (f) op 6 long-name export returns E-LIMIT:MEMORY_BUDGET', longExportCert, [200_000_000, 16_777_216, 2_000_000_000, 2_048, 1024 * 1024 * 1024]);

console.log(`ALL ${diffCount} DIFFERENTIAL CHECKS PASSED (stage2 + stage0 vs frozen daoli_kernel_wasm.wasm)`);
