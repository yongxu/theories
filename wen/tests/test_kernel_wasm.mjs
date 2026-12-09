import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';

const args = process.argv.slice(2);
assert.ok(args.length === 0 || (args.length === 2 && args[0] === '--dump-lean'),
  'usage: node test_kernel_wasm.mjs [--dump-lean PATH]');
const bytes = readFileSync(new URL('../target/wasm32-unknown-unknown/release/daoli_kernel_wasm.wasm', import.meta.url));
// Release size gate <= 180 KiB (legacy ceiling 512 KiB); 0-dep source & 0 WASI imports.
assert.ok(bytes.length <= 180 * 1024, `module size ${bytes.length} > 180 KiB`);
assert.equal(WebAssembly.validate(bytes), true);
const mod = new WebAssembly.Module(bytes);
assert.deepEqual(WebAssembly.Module.imports(mod), []);
const exports = WebAssembly.Module.exports(mod).map(({ name, kind }) => [name, kind]).sort();
assert.deepEqual(exports, [
  ['daoli_alloc', 'function'], ['daoli_invoke', 'function'], ['daoli_reset', 'function'], ['memory', 'memory'],
]);
console.log(`WASM ${bytes.length} bytes, valid, 0 imports, exports: ${exports.map(([name]) => name).join(', ')}`);

const { memory, daoli_alloc, daoli_invoke, daoli_reset } = new WebAssembly.Instance(mod).exports;
const decoder = new TextDecoder('utf-8', { fatal: true });
function invoke(op, input = Buffer.alloc(0)) {
  daoli_reset();
  const ptr = daoli_alloc(input.length) >>> 0;
  new Uint8Array(memory.buffer, ptr, input.length).set(input);
  const result = BigInt.asUintN(64, daoli_invoke(op, ptr, input.length));
  return decoder.decode(new Uint8Array(memory.buffer, Number(result >> 32n), Number(result & 0xffffffffn)));
}

daoli_reset();
assert.equal(daoli_invoke(1, memory.buffer.byteLength - 1, 2), 0n);
assert.equal(daoli_invoke(1, 0xffffffff, 4), 0n);
const first = daoli_alloc(32);
assert.notEqual(daoli_alloc(32), first);
daoli_reset();
assert.equal(daoli_alloc(32), first);
const info = JSON.parse(invoke(4));
assert.equal(info.ok, true);
assert.equal(info.kernel, 'daoli-ucic');
assert.equal(info.version, 1);
assert.equal(info.zero_wasi, true);
assert.equal(info.tcb, 'independent-non-self-hosted');
assert.equal(info.max_heap_bytes, 128 * 1024 * 1024);
assert.ok(info.ceilings && info.ceilings.max_steps >= 200_000_000 && info.ceilings.max_depth === 2048);
assert.ok(info.defaults && info.defaults.max_steps === 200_000 && info.defaults.max_alloc_bytes === 32 * 1024 * 1024);
assert.equal(invoke(3), 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855');
assert.equal(invoke(3, Buffer.from('abc')), 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
console.log('PASS arena reset, kernel info, SHA-256 empty and abc');

function fixture(name) {
  return readFileSync(new URL(`./fixtures/${name}.dcert`, import.meta.url));
}

const cert = fixture('add_2_3_eq_5');
const goal = fixture('goal');
function u32(n) {
  const bytes = Buffer.alloc(4);
  bytes.writeUInt32LE(n);
  return bytes;
}

function verify(certificate, expected = goal) {
  return JSON.parse(invoke(1, Buffer.concat([
    Buffer.alloc(16), u32(certificate.length), certificate, u32(expected.length), expected,
  ])));
}

const valid = verify(cert);
assert.equal(valid.ok, true, JSON.stringify(valid));
assert.equal(valid.root_id, 25);
assert.equal(valid.stratum, 'S1');
const hash = createHash('sha256').update(cert.subarray(0, -32)).digest('hex');
assert.equal(valid.sha256, hash);
assert.ok(valid.steps > 0 && valid.traversals > 0 && valid.level_branches >= 0 && valid.alloc_bytes > 0);
console.log('PASS add_2_3_eq_5, root 25, stratum S1');

const tampered = Buffer.from(cert);
tampered[12] ^= 1;
for (const [label, input, expected, code] of [
  ['wrong goal', cert, fixture('wrong_goal'), 'E-CERT-ROOT-MISMATCH'],
  ['changed vocabulary', cert, fixture('different_vocabulary'), 'E-CERT-ROOT-MISMATCH'],
  ['tampered byte', tampered, goal, 'E-CERT-BAD-CHECKSUM'],
  ['trailing byte', Buffer.concat([cert, Buffer.from([42])]), goal, 'E-CERT-TRAILING-BYTES'],
  ['partial', fixture('partial'), goal, 'E-KERNEL-PARTIAL-LOGICAL'],
  ['dead let', fixture('dead_let'), goal, 'E-FW2-TAINT-DROP'],
  ['[U] signature', fixture('u_leak'), goal, 'E-READ-IMPORT'],
  ['bodyless [S3]', fixture('offer'), goal, 'E-FW2-OFFER-LOGICAL'],
]) {
  const result = verify(input, expected);
  assert.equal(result.ok, false, label);
  assert.equal(result.code, code, label);
  console.log(`PASS ${label}: ${code}`);
}

const exported = JSON.parse(invoke(2, cert));
assert.equal(exported.ok, true, JSON.stringify(exported));
assert.equal(exported.root_id, 25);
assert.equal(exported.sha256, hash);
assert.match(exported.lean4, /^theorem add_2_3_eq_5\b/m);
assert.match(exported.lean4, /^#print axioms add_2_3_eq_5$/m);
if (args.length) writeFileSync(args[1], exported.lean4);
console.log('PASS OP_EXPORT_LEAN4 add_2_3_eq_5');

// --- v1.1 Security, Algorithmic, Budget & Arena Regression Gates ---
function strWire(s) {
  const b = Buffer.from(s, 'utf8');
  return Buffer.concat([u32(b.length), b]);
}
function taintWire(stratum, offers = [], effVars = []) {
  return Buffer.concat([
    Buffer.from([stratum]),
    u32(offers.length), ...offers.map(u32),
    u32(effVars.length), ...effVars.map(u32),
  ]);
}
const S1 = taintWire(1);
const L0 = Buffer.from([0]);
const L1 = Buffer.from([1, 0]);
const LParam = (p) => Buffer.concat([Buffer.from([4]), u32(p)]);
const LMax = (a, b) => Buffer.concat([Buffer.from([2]), a, b]);
const LIMax = (a, b) => Buffer.concat([Buffer.from([3]), a, b]);
const TSort = (l) => Buffer.concat([Buffer.from([0]), l]);
const TVar = (i) => Buffer.concat([Buffer.from([1]), u32(i)]);
const TConst = (id, lvls = [], effs = []) => Buffer.concat([
  Buffer.from([2]), u32(id), u32(lvls.length), ...lvls, u32(effs.length), ...effs,
]);
const TPi = (role, dom, cod) => Buffer.concat([Buffer.from([3, role]), S1, S1, dom, cod]);
const TLam = (role, dom, body) => Buffer.concat([Buffer.from([4, role]), S1, S1, dom, body]);
const TApp = (f, a) => Buffer.concat([Buffer.from([5]), f, a]);
function declDefWire({ id, name, levelParams = 0, effParams = 0, eff = S1, transparent = false, ty, val }) {
  return Buffer.concat([
    Buffer.from([1]), u32(id), strWire(name), u32(levelParams), u32(effParams), eff,
    Buffer.from([0, transparent ? 1 : 0]), u32(0), ty, val,
  ]);
}
function declIndWire({ id, name, levelParams = 0, numParams = 0, recId, recName, ty, ctors }) {
  return Buffer.concat([
    Buffer.from([3]), u32(id), strWire(name), u32(levelParams), u32(0), S1,
    u32(numParams), u32(1), u32(recId), strWire(recName), u32(0), ty,
    u32(ctors.length), ...ctors.flatMap(([cid, cname, cty]) => [u32(cid), strWire(cname), cty]),
  ]);
}
function sealBundle(rootId, decls) {
  const payload = Buffer.concat([Buffer.from('DCERT\x01', 'ascii'), u32(1), u32(rootId), u32(decls.length), ...decls]);
  return Buffer.concat([payload, createHash('sha256').update(payload).digest()]);
}
function verifyOp5(certificate, expected, budget = [0, 0, 0, 0, 0]) {
  return JSON.parse(invoke(5, Buffer.concat([
    ...budget.map(u32), u32(certificate.length), certificate, u32(expected.length), expected,
  ])));
}
function exportOp6(certificate, budget = [0, 0, 0, 0, 0]) {
  return JSON.parse(invoke(6, Buffer.concat([...budget.map(u32), u32(certificate.length), certificate])));
}

// (a) [S3] and [S2] rejected by op 2 and op 6
const s2Cert = sealBundle(1, [declDefWire({ id: 1, name: 's2d', eff: taintWire(2, [7]), ty: TSort(L1), val: TSort(L0) })]);
const s3Cert = sealBundle(1, [declDefWire({ id: 1, name: 's3d', eff: taintWire(3, [9]), ty: TSort(L1), val: TSort(L0) })]);
assert.equal(JSON.parse(invoke(2, s2Cert)).code, 'E-FW2-TAINT-DROP');
assert.equal(JSON.parse(invoke(2, s3Cert)).code, 'E-FW2-OFFER-LEAN-ANCHOR');
assert.equal(exportOp6(s2Cert).code, 'E-FW2-TAINT-DROP');
assert.equal(exportOp6(s3Cert).code, 'E-FW2-OFFER-LEAN-ANCHOR');
const op5S2 = verifyOp5(s2Cert, s2Cert);
assert.equal(op5S2.ok, true);
assert.equal(op5S2.stratum, 'S2');
console.log('PASS (a) FW2 S2/S3 export gate + op 5 stratum');

// (b) PI-before-App: Or.inl vs Or.inr and Exists.intro with distinct Type witnesses
const dTrueInd = declIndWire({
  id: 1, name: 'DTrue', recId: 3, recName: 'DTrue.rec', ty: TSort(L0), ctors: [[2, 'intro', TConst(1)]],
});
const dOrInd = declIndWire({
  id: 10, name: 'DOr', numParams: 2, recId: 13, recName: 'DOr.rec',
  ty: TPi(3, TSort(L0), TPi(3, TSort(L0), TSort(L0))),
  ctors: [
    [11, 'inl', TPi(3, TSort(L0), TPi(3, TSort(L0), TPi(5, TVar(1), TApp(TApp(TConst(10), TVar(2)), TVar(1)))))],
    [12, 'inr', TPi(3, TSort(L0), TPi(3, TSort(L0), TPi(5, TVar(0), TApp(TApp(TConst(10), TVar(2)), TVar(1)))))],
  ],
});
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
  declDefWire({
    id: 30, name: 'or_pi',
    ty: TApp(TApp(TApp(TConst(20, [L0]), orTy), pInl), pInr),
    val: TApp(TApp(TConst(21, [L0]), orTy), pInl),
  }),
]);
assert.equal(verifyOp5(piCert, piCert).ok, true);
console.log('PASS (b) PI-before-App Or.inl vs Or.inr');

// (c) d_n x := comb (d_{n-1} x) (d_{n-1} x) equal/unequal tower
const natInd = declIndWire({
  id: 1, name: 'DNat', recId: 4, recName: 'DNat.rec', ty: TSort(L1),
  ctors: [[2, 'zero', TConst(1)], [3, 'succ', TPi(3, TConst(1), TConst(1))]],
});
const nTy = TConst(1);
const n2n = TPi(3, nTy, nTy);
const combDef = declDefWire({
  id: 10, name: 'comb', transparent: true, ty: TPi(3, nTy, n2n),
  val: TLam(3, nTy, TLam(3, nTy, TVar(1))),
});
const towerDecls = [
  natInd, dEqInd, combDef,
  declDefWire({ id: 30, name: 'd0', transparent: true, ty: n2n, val: TLam(3, nTy, TVar(0)) }),
];
for (let k = 1; k <= 16; k++) {
  const callPrev = TApp(TConst(30 + k - 1), TVar(0));
  towerDecls.push(declDefWire({
    id: 30 + k, name: `d${k}`, transparent: true, ty: n2n,
    val: TLam(3, nTy, TApp(TApp(TConst(10), callPrev), callPrev)),
  }));
}
const zero = TConst(2);
const one = TApp(TConst(3), zero);
const betaZero = TApp(TLam(3, nTy, TVar(0)), zero);
const towerEqCert = sealBundle(50, [
  ...towerDecls,
  declDefWire({
    id: 50, name: 'tower_eq',
    ty: TApp(TApp(TApp(TConst(20, [L1]), nTy), TApp(TConst(46), betaZero)), TApp(TConst(46), zero)),
    val: TApp(TApp(TConst(21, [L1]), nTy), TApp(TConst(46), zero)),
  }),
]);
const towerEqRes = verifyOp5(towerEqCert, towerEqCert, [5_000, 64, 100_000, 512, 0]);
assert.equal(towerEqRes.ok, true, JSON.stringify(towerEqRes));
const towerNeqCert = sealBundle(50, [
  ...towerDecls,
  declDefWire({
    id: 50, name: 'tower_neq',
    ty: TApp(TApp(TApp(TConst(20, [L1]), nTy), TApp(TConst(46), zero)), TApp(TConst(46), one)),
    val: TApp(TApp(TConst(21, [L1]), nTy), TApp(TConst(46), zero)),
  }),
]);
assert.equal(verifyOp5(towerNeqCert, towerNeqCert, [10_000, 64, 200_000, 512, 0]).code, 'E-KERNEL-TYPE-MISMATCH');
console.log('PASS (c) lazy same-head delta tower equal/unequal');

// (d) Live-memory > 128 MiB arena while work-meter < 32 MiB cap -> clean E-LIMIT:MEMORY_BUDGET (NO trap!)
// Build a balanced depth-19 tree of App nodes (2^19 - 1 = 524,287 App nodes).
// Work meter charges 32 B/App (~16.8 MiB < 32 MiB), while RequestArena allocates 2 * 128 B = 256 B/App (~134 MiB > 128 MiB)!
let tree = Buffer.concat([Buffer.from([1]), u32(0)]);
for (let d = 0; d < 19; d++) {
  tree = Buffer.concat([Buffer.from([5]), tree, tree]);
}
const hugeMemCert = sealBundle(1, [declDefWire({ id: 1, name: 'huge', ty: TSort(L1), val: tree })]);
const memRes = verifyOp5(hugeMemCert, hugeMemCert, [0, 0, 50_000_000, 1024, 32 * 1024 * 1024]);
assert.equal(memRes.ok, false);
assert.equal(memRes.code, 'E-LIMIT:MEMORY_BUDGET');
console.log('PASS (d) arena headroom probe returns clean E-LIMIT:MEMORY_BUDGET without WASM trap');

// (e) Two different-but-equal Levels (exercises compare_branches -> level_branches > 0)
const u = LParam(0);
const v = LParam(1);
const lvlEqCert = sealBundle(1, [declDefWire({
  id: 1, name: 'lvl_eq', levelParams: 2,
  ty: TSort(LMax(L1, LIMax(u, LMax(v, u)))),
  val: TSort(LIMax(u, LMax(u, v))),
})]);
// Compare `Sort (max u (imax (succ 0) v))` vs `Sort (max (imax (succ 0) v) u)` via DEq
const LSucc = (l) => Buffer.concat([Buffer.from([1]), l]);
const lvlA = LMax(u, LIMax(L1, v));
const lvlB = LMax(LIMax(L1, v), u);
const lvlType = TSort(LSucc(lvlA));
const lvlEqUniv = LSucc(LSucc(lvlA));
const lvlDiffCert = sealBundle(30, [
  dEqInd,
  declDefWire({
    id: 30, name: 'lvl_diff', levelParams: 2,
    ty: TApp(TApp(TApp(TConst(20, [lvlEqUniv]), lvlType), TSort(lvlA)), TSort(lvlB)),
    val: TApp(TApp(TConst(21, [lvlEqUniv]), lvlType), TSort(lvlA)),
  }),
]);
const lvlRes = verify(lvlDiffCert, lvlDiffCert);
assert.equal(lvlRes.ok, true, JSON.stringify(lvlRes));
assert.ok(lvlRes.level_branches > 0, `expected level_branches > 0, got ${lvlRes.level_branches}`);
console.log(`PASS (e) two different-but-equal Levels (level_branches=${lvlRes.level_branches})`);

// (f) Transitive-cone FW2 export (unreferenced S3 omitted; S3 in root ty rejected) + P1-1 long-name op 2/op 6 zero-trap
const exportOp2 = (c) => JSON.parse(invoke(2, c));
const unrefS3Cert = sealBundle(2, [
  declDefWire({ id: 1, name: 'unused_s3_decl', eff: taintWire(3, [9]), ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'clean_exported_root', eff: S1, ty: TSort(L1), val: TSort(L0) }),
]);
const op2Unref = exportOp2(unrefS3Cert);
assert.equal(op2Unref.ok, true, JSON.stringify(op2Unref));
assert.ok(!op2Unref.lean4.includes('unused_s3_decl'));

const tyRefEpCert = sealBundle(2, [
  declDefWire({ id: 1, name: 'used_ep_in_ty', effParams: 1, eff: S1, ty: TSort(L1), val: TSort(L0) }),
  declDefWire({ id: 2, name: 'bad_ty_root', eff: S1, ty: TPi(3, TConst(1, [], [S1]), TSort(L1)), val: TLam(3, TConst(1, [], [S1]), TSort(L0)) }),
]);
assert.equal(exportOp2(tyRefEpCert).code, 'E-FW2-TAINT-DROP');

// Long-name balanced tree in Lean export: 512 KiB name referenced 256 times (>128 MiB export) -> clean E-LIMIT:MEMORY_BUDGET
const longHelper = declDefWire({
  id: 1,
  name: 'k'.repeat(512 * 1024),
  ty: TSort(L1),
  val: TSort(L0),
});
const combineFn = declDefWire({
  id: 2,
  name: 'pair',
  ty: TPi(3, TSort(L1), TPi(3, TSort(L1), TSort(L1))),
  val: TLam(3, TSort(L1), TLam(3, TSort(L1), TSort(L0))),
});
let bigTree = TConst(1);
for (let d = 0; d < 8; d++) {
  bigTree = TApp(TApp(TConst(2), bigTree), bigTree);
}
const longExportCert = sealBundle(3, [
  longHelper,
  combineFn,
  declDefWire({ id: 3, name: 'long_export_root', ty: TSort(L1), val: bigTree }),
]);
assert.equal(exportOp2(longExportCert).code, 'E-LIMIT:MEMORY_BUDGET');
const op6Long = exportOp6(longExportCert, [200_000_000, 16_777_216, 2_000_000_000, 2_048, 1024 * 1024 * 1024]);
assert.equal(op6Long.ok, false);
assert.equal(op6Long.code, 'E-LIMIT:MEMORY_BUDGET');
console.log('PASS (f) transitive-cone FW2 export & P1-1 long-name op 2/op 6 return clean E-LIMIT:MEMORY_BUDGET without WASM trap');
