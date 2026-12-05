// Heterogeneous 3-referee differential test:
//   1. daoli_kernel_wasm.wasm (frozen Rust micro-kernel, 155,753 B, 0 imports)
//   2. daoli-wasm/referee-py/dcert_referee.py (independent Python 3.11+ referee)
//   3. Lean 4.30.0-rc2 + KernelSoundness.lean (0-axiom Init-only Lean referee)
//
// Covers: positive DCERTs (add_2_3_eq_5, step5b/*, clean S1, bounded S2, PairP, univ poly),
// G-ATK-1..4 (conclusion ty mismatch, FW2 taint drop/offer mismatch, ctor/binder swap, univ/stub mismatch),
// and K-ATK-* (wire tamper, level cycles, non-positive inductive, subsingleton elim, partial,
// dead_let, [U] leak, bodyless [S3] offer, duplicate/forward const, unsorted/duplicate taint, axiom smuggling).

import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, readdirSync, readFileSync } from 'node:fs';
import { homedir } from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

assert.equal(process.versions.node.split('.')[0], '23', 'Use pinned Node 23 runtime');

const TESTS_DIR = path.dirname(fileURLToPath(import.meta.url));
const DAOLI_WASM_DIR = path.resolve(TESTS_DIR, '..');
const FIXTURES_DIR = path.join(TESTS_DIR, 'fixtures');
const STEP5B_DIR = path.join(FIXTURES_DIR, 'step5b');
const WASM_PATH = path.join(
  DAOLI_WASM_DIR,
  'target',
  'wasm32-unknown-unknown',
  'release',
  'daoli_kernel_wasm.wasm',
);
const REFEREE_PY_PATH = path.join(DAOLI_WASM_DIR, 'referee-py', 'dcert_referee.py');
const KERNEL_SOUNDNESS_LEAN = path.join(DAOLI_WASM_DIR, 'proofs', 'KernelSoundness.lean');
const LEAN_BIN =
  process.env.DAOLI_LEAN ||
  path.join(homedir(), '.elan', 'toolchains', 'leanprover--lean4---v4.30.0-rc2', 'bin', 'lean');

const FROZEN_KERNEL_SIZE = 155753;
const FROZEN_KERNEL_SHA256 =
  'ed668410e1ad01cec9e37883c45215913d46d58f8e87087c58f1d6e3435745aa';
const EXPECTED_LEAN_VERSION_PREFIX = 'Lean (version 4.30.0-rc2,';

// --- 1. Load & authenticate all 3 referees ---
assert.ok(existsSync(WASM_PATH), `Missing daoli_kernel_wasm.wasm at ${WASM_PATH}`);
const kernelBytes = readFileSync(WASM_PATH);
assert.equal(kernelBytes.length, FROZEN_KERNEL_SIZE, 'Frozen daoli_kernel_wasm.wasm byte length drift');
assert.equal(
  createHash('sha256').update(kernelBytes).digest('hex'),
  FROZEN_KERNEL_SHA256,
  'Frozen daoli_kernel_wasm.wasm SHA-256 drift',
);
assert.equal(WebAssembly.validate(kernelBytes), true, 'Invalid kernel WASM binary');
const kernelMod = new WebAssembly.Module(kernelBytes);
assert.deepEqual(WebAssembly.Module.imports(kernelMod), [], 'Kernel WASM must have 0 imports');
assert.deepEqual(
  WebAssembly.Module.exports(kernelMod)
    .map(({ name, kind }) => [name, kind])
    .sort(),
  [
    ['daoli_alloc', 'function'],
    ['daoli_invoke', 'function'],
    ['daoli_reset', 'function'],
    ['memory', 'memory'],
  ],
);
const kernelExports = new WebAssembly.Instance(kernelMod).exports;
const utf8Decoder = new TextDecoder('utf-8', { fatal: true });

function invokeWasmRaw(op, inputBytes) {
  kernelExports.daoli_reset();
  const ptr = kernelExports.daoli_alloc(inputBytes.length) >>> 0;
  new Uint8Array(kernelExports.memory.buffer, ptr, inputBytes.length).set(inputBytes);
  const packed = BigInt.asUintN(64, kernelExports.daoli_invoke(op, ptr, inputBytes.length));
  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  assert.ok(outPtr !== 0 && outLen > 0, `kernel op ${op} returned null pointer`);
  return JSON.parse(utf8Decoder.decode(new Uint8Array(kernelExports.memory.buffer, outPtr, outLen)));
}

function wasmOp1(cert, goal) {
  const payload = Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(goal.length), goal]);
  return invokeWasmRaw(1, payload);
}

function wasmOp2(cert) {
  return invokeWasmRaw(2, cert);
}

assert.ok(existsSync(REFEREE_PY_PATH), `Missing Python referee: ${REFEREE_PY_PATH}`);
assert.ok(existsSync(KERNEL_SOUNDNESS_LEAN), `Missing KernelSoundness.lean: ${KERNEL_SOUNDNESS_LEAN}`);
assert.ok(existsSync(LEAN_BIN), `Missing pinned Lean 4.30.0-rc2: ${LEAN_BIN}`);

const leanVersionOut = execFileSync(LEAN_BIN, ['--version'], { encoding: 'utf8' }).trim();
assert.ok(
  leanVersionOut.startsWith(EXPECTED_LEAN_VERSION_PREFIX),
  `Unexpected Lean version: ${leanVersionOut}`,
);

function runLeanStdin(source) {
  try {
    const stdout = execFileSync(LEAN_BIN, ['-DwarningAsError=true', '--stdin'], {
      input: source,
      encoding: 'utf8',
      maxBuffer: 16 * 1024 * 1024,
    });
    return { rc: 0, stdout, stderr: '' };
  } catch (err) {
    return {
      rc: err.status ?? 1,
      stdout: err.stdout ? String(err.stdout) : '',
      stderr: err.stderr ? String(err.stderr) : String(err.message),
    };
  }
}

// --- 2. Pure-JS DCERT\x01 Wire Builder (mirrors dcert.rs & KernelSoundness.lean) ---
function u32(n) {
  const b = Buffer.alloc(4);
  b.writeUInt32LE(n >>> 0);
  return b;
}

function strBytes(s) {
  const raw = Buffer.from(s, 'utf8');
  return Buffer.concat([u32(raw.length), raw]);
}

function sha256(bytes) {
  return createHash('sha256').update(bytes).digest();
}

const Stratum = { S1: 1, S2: 2, S3: 3, U: 4 };
const Role = { Any: 0, Premise: 1, Witness: 2, Domain: 3, Value: 4, Proof: 5, Motive: 6, Elim: 7 };

function taint(stratum, offers = [], effVars = []) {
  return Buffer.concat([
    Buffer.from([stratum]),
    u32(offers.length),
    ...offers.map(u32),
    u32(effVars.length),
    ...effVars.map(u32),
  ]);
}

const CLEAN_S1 = taint(Stratum.S1);

const L = {
  zero: () => Buffer.from([0]),
  succ: (inner) => Buffer.concat([Buffer.from([1]), inner]),
  param: (p) => Buffer.concat([Buffer.from([4]), u32(p)]),
};

const T = {
  sort: (lvl) => Buffer.concat([Buffer.from([0]), lvl]),
  prop: () => Buffer.concat([Buffer.from([0]), L.zero()]),
  type0: () => Buffer.concat([Buffer.from([0]), L.succ(L.zero())]),
  type1: () => Buffer.concat([Buffer.from([0]), L.succ(L.succ(L.zero()))]),
  var: (i) => Buffer.concat([Buffer.from([1]), u32(i)]),
  const: (cid, lvls = [], effs = []) =>
    Buffer.concat([
      Buffer.from([2]),
      u32(cid),
      u32(lvls.length),
      ...lvls,
      u32(effs.length),
      ...effs,
    ]),
  pi: (role, de, le, dom, cod) =>
    Buffer.concat([Buffer.from([3, role]), de, le, dom, cod]),
  piClean: (role, dom, cod) =>
    Buffer.concat([Buffer.from([3, role]), CLEAN_S1, CLEAN_S1, dom, cod]),
  lamClean: (role, dom, body) =>
    Buffer.concat([Buffer.from([4, role]), CLEAN_S1, CLEAN_S1, dom, body]),
  app: (f, a) => Buffer.concat([Buffer.from([5]), f, a]),
};

function encodeConstraints(cs = []) {
  return Buffer.concat([
    u32(cs.length),
    ...cs.flatMap(([p, lvl]) => [u32(p), lvl]),
  ]);
}

function declDef({
  id,
  name,
  levelParams = 0,
  effParams = 0,
  eff = CLEAN_S1,
  partial = false,
  transparent = true,
  constraints = [],
  ty,
  val,
}) {
  return Buffer.concat([
    Buffer.from([1]),
    u32(id),
    strBytes(name),
    u32(levelParams),
    u32(effParams),
    eff,
    Buffer.from([partial ? 1 : 0, transparent ? 1 : 0]),
    encodeConstraints(constraints),
    ty,
    val,
  ]);
}

function declThm({
  id,
  name,
  levelParams = 0,
  effParams = 0,
  eff = CLEAN_S1,
  partial = false,
  constraints = [],
  ty,
  proof,
}) {
  return Buffer.concat([
    Buffer.from([2]),
    u32(id),
    strBytes(name),
    u32(levelParams),
    u32(effParams),
    eff,
    Buffer.from([partial ? 1 : 0]),
    encodeConstraints(constraints),
    ty,
    proof,
  ]);
}

function declInductive({
  id,
  name,
  levelParams = 0,
  effParams = 0,
  eff = CLEAN_S1,
  numParams = 0,
  mutualCount = 1,
  recId,
  recName,
  constraints = [],
  ty,
  ctors = [],
}) {
  return Buffer.concat([
    Buffer.from([3]),
    u32(id),
    strBytes(name),
    u32(levelParams),
    u32(effParams),
    eff,
    u32(numParams),
    u32(mutualCount),
    u32(recId),
    strBytes(recName),
    encodeConstraints(constraints),
    ty,
    u32(ctors.length),
    ...ctors.flatMap(([cid, cname, cty]) => [u32(cid), strBytes(cname), cty]),
  ]);
}

function bundle(rootId, decls) {
  const payload = Buffer.concat([
    Buffer.from('DCERT\x01', 'ascii'),
    u32(1),
    u32(rootId),
    u32(decls.length),
    ...decls,
  ]);
  return Buffer.concat([payload, sha256(payload)]);
}

// --- 3. Construct Positive, G-ATK-1..4, and K-ATK-* Test Corpus ---
const fixGoal = readFileSync(path.join(FIXTURES_DIR, 'goal.dcert'));
const fixAdd23 = readFileSync(path.join(FIXTURES_DIR, 'add_2_3_eq_5.dcert'));
const fixWrongGoal = readFileSync(path.join(FIXTURES_DIR, 'wrong_goal.dcert'));
const fixDiffVocab = readFileSync(path.join(FIXTURES_DIR, 'different_vocabulary.dcert'));
const fixPartial = readFileSync(path.join(FIXTURES_DIR, 'partial.dcert'));
const fixDeadLet = readFileSync(path.join(FIXTURES_DIR, 'dead_let.dcert'));
const fixULeak = readFileSync(path.join(FIXTURES_DIR, 'u_leak.dcert'));
const fixOffer = readFileSync(path.join(FIXTURES_DIR, 'offer.dcert'));
const step5bFiles = readdirSync(STEP5B_DIR).filter((f) => f.endsWith('.dcert')).sort();
assert.equal(step5bFiles.length, 15, 'Expected 15 step5b fixtures');

// Positive 1: Clean S1 identity theorem `g1_id : (P : Prop) -> P -> P`
const idPropTy = T.piClean(
  Role.Domain,
  T.prop(),
  T.piClean(Role.Proof, T.var(0), T.var(1)),
);
const idPropProof = T.lamClean(
  Role.Domain,
  T.prop(),
  T.lamClean(Role.Proof, T.var(0), T.var(0)),
);
const idPropCert = bundle(40, [
  declThm({ id: 40, name: 'g1_id', ty: idPropTy, proof: idPropProof }),
]);
const idPropGoal = bundle(40, [
  declThm({ id: 40, name: 'g1_id', ty: idPropTy, proof: T.prop() }),
]);

// Positive 2: Bounded S2 definition with offer [7]
const s2Eff7 = taint(Stratum.S2, [7], []);
const s2Eff9 = taint(Stratum.S2, [9], []);
const s2DefCert = bundle(40, [
  declDef({ id: 40, name: 'g2_s2', eff: s2Eff7, ty: T.type0(), val: T.prop() }),
]);
const s2DefGoal = bundle(40, [
  declDef({ id: 40, name: 'g2_s2', eff: s2Eff7, ty: T.type0(), val: T.prop() }),
]);

// Positive 3: Dependent S2 proof referencing S2 helper
const s2DepProof = bundle(41, [
  declDef({ id: 40, name: 'dep_s2', eff: s2Eff7, ty: T.type0(), val: T.prop() }),
  declThm({ id: 41, name: 'g2_thm', eff: s2Eff7, ty: idPropTy, proof: idPropProof }),
]);
const s2DepGoalSame = bundle(41, [
  declDef({ id: 40, name: 'dep_s2', eff: s2Eff7, ty: T.type0(), val: T.prop() }),
  declThm({ id: 41, name: 'g2_thm', eff: s2Eff7, ty: idPropTy, proof: T.prop() }),
]);

// Positive 4: Inductive `PairP (P Q : Prop) : Prop | mk : P -> PairP P Q` + `g3_pair`
const pairPTy = T.piClean(Role.Domain, T.prop(), T.piClean(Role.Domain, T.prop(), T.prop()));
const pairPMkTy = T.piClean(
  Role.Domain,
  T.prop(),
  T.piClean(
    Role.Domain,
    T.prop(),
    T.piClean(
      Role.Proof,
      T.var(1),
      T.app(T.app(T.const(40), T.var(2)), T.var(1)),
    ),
  ),
);
const pairPCert = bundle(43, [
  declInductive({
    id: 40,
    name: 'PairP',
    numParams: 2,
    recId: 42,
    recName: 'PairP.rec',
    ty: pairPTy,
    ctors: [[41, 'mk', pairPMkTy]],
  }),
  declThm({ id: 43, name: 'g3_pair', ty: pairPMkTy, proof: T.const(41) }),
]);
const pairPGoal = bundle(43, [
  declInductive({
    id: 40,
    name: 'PairP',
    numParams: 2,
    recId: 42,
    recName: 'PairP.rec',
    ty: pairPTy,
    ctors: [[41, 'mk', pairPMkTy]],
  }),
  declThm({ id: 43, name: 'g3_pair', ty: pairPMkTy, proof: T.prop() }),
]);

// Positive 5: Universe-polymorphic definition `g4.{u0} : Sort (u0 + 1) := Sort u0`
const univDefCert = bundle(40, [
  declDef({
    id: 40,
    name: 'g4_univ',
    levelParams: 1,
    ty: T.sort(L.succ(L.param(0))),
    val: T.sort(L.param(0)),
  }),
]);

// G-ATK-1: Altered conclusion ty `(P Q : Prop) -> P -> Q`
const gAtk1Goal = bundle(40, [
  declThm({
    id: 40,
    name: 'g1_id',
    ty: T.piClean(
      Role.Domain,
      T.prop(),
      T.piClean(
        Role.Domain,
        T.prop(),
        T.piClean(Role.Proof, T.var(1), T.var(1)),
      ),
    ),
    proof: T.prop(),
  }),
]);

// G-ATK-2a: Taint drop (`S2@[7]` proof vs `S1` goal -> E-FW2-TAINT-DROP)
const gAtk2aGoal = bundle(40, [
  declDef({ id: 40, name: 'g2_s2', eff: CLEAN_S1, ty: T.type0(), val: T.prop() }),
]);

// G-ATK-2b: Dependency offer mismatch (`S2@[7]` vs `S2@[9]`, and eff_params mismatch -> E-CERT-ROOT-MISMATCH)
const gAtk2bGoalOfferSwap = bundle(41, [
  declDef({ id: 40, name: 'dep_s2', eff: s2Eff9, ty: T.type0(), val: T.prop() }),
  declThm({ id: 41, name: 'g2_thm', eff: s2Eff9, ty: idPropTy, proof: T.prop() }),
]);
const gAtk2bGoalEffParam = bundle(40, [
  declDef({ id: 40, name: 'g2_s2', effParams: 1, eff: s2Eff7, ty: T.type0(), val: T.prop() }),
]);

// G-ATK-3: Constructor argument swap (`Q -> PairP P Q` instead of `P -> PairP P Q` -> E-CERT-ROOT-MISMATCH)
const pairPMkSwappedTy = T.piClean(
  Role.Domain,
  T.prop(),
  T.piClean(
    Role.Domain,
    T.prop(),
    T.piClean(
      Role.Proof,
      T.var(0),
      T.app(T.app(T.const(40), T.var(2)), T.var(1)),
    ),
  ),
);
const gAtk3Goal = bundle(43, [
  declInductive({
    id: 40,
    name: 'PairP',
    numParams: 2,
    recId: 42,
    recName: 'PairP.rec',
    ty: pairPTy,
    ctors: [[41, 'mk', pairPMkSwappedTy]],
  }),
  declThm({ id: 43, name: 'g3_pair', ty: pairPMkSwappedTy, proof: T.prop() }),
]);

// G-ATK-4: Universe level_params / constraint mismatch -> E-CERT-ROOT-MISMATCH
const gAtk4GoalUniv = bundle(40, [
  declDef({
    id: 40,
    name: 'g4_univ',
    levelParams: 0,
    ty: T.type0(),
    val: T.prop(),
  }),
]);
const gAtk4GoalConstraint = bundle(40, [
  declDef({
    id: 40,
    name: 'g4_univ',
    levelParams: 2,
    constraints: [[0, L.succ(L.param(1))]],
    ty: T.sort(L.succ(L.param(0))),
    val: T.sort(L.param(0)),
  }),
]);

// K-ATK bundles
// K-ATK-1: Universe constraint cycle `u0 = succ u0`
const kAtk1LevelCycle = bundle(40, [
  declDef({
    id: 40,
    name: 'cyc',
    levelParams: 1,
    constraints: [[0, L.succ(L.param(0))]],
    ty: T.type0(),
    val: T.prop(),
  }),
]);

// K-ATK-2: Non-strictly-positive inductive `(BadNeg -> Prop) -> BadNeg`
const kAtk2NonPositive = bundle(40, [
  declInductive({
    id: 40,
    name: 'BadNeg',
    recId: 42,
    recName: 'BadNeg.rec',
    ty: T.type0(),
    ctors: [
      [
        41,
        'mk',
        T.piClean(
          Role.Domain,
          T.piClean(Role.Domain, T.const(40), T.prop()),
          T.const(40),
        ),
      ],
    ],
  }),
]);

// K-ATK-3: Subsingleton elimination attempt (`DOr.rec.{1}` on `DOr : Prop -> Prop -> Prop`)
const dOrTy = T.piClean(Role.Domain, T.prop(), T.piClean(Role.Domain, T.prop(), T.prop()));
const dOrInlTy = T.piClean(
  Role.Domain,
  T.prop(),
  T.piClean(
    Role.Domain,
    T.prop(),
    T.piClean(Role.Proof, T.var(1), T.app(T.app(T.const(30), T.var(2)), T.var(1))),
  ),
);
const dOrInrTy = T.piClean(
  Role.Domain,
  T.prop(),
  T.piClean(
    Role.Domain,
    T.prop(),
    T.piClean(Role.Proof, T.var(0), T.app(T.app(T.const(30), T.var(2)), T.var(1))),
  ),
);
const kAtk3Subsingleton = bundle(34, [
  declInductive({
    id: 30,
    name: 'DOr',
    numParams: 2,
    recId: 33,
    recName: 'DOr.rec',
    ty: dOrTy,
    ctors: [
      [31, 'inl', dOrInlTy],
      [32, 'inr', dOrInrTy],
    ],
  }),
  declDef({
    id: 34,
    name: 'bad_elim',
    ty: T.type0(),
    val: T.const(33, [L.succ(L.zero())], []),
  }),
]);

// K-ATK-8: Duplicate ConstId
const kAtk8DuplicateConst = bundle(40, [
  declDef({ id: 40, name: 'd1', ty: T.type0(), val: T.prop() }),
  declDef({ id: 40, name: 'd2', ty: T.type0(), val: T.prop() }),
]);

// K-ATK-9: Unknown / forward ConstId reference
const kAtk9UnknownConst = bundle(40, [
  declDef({ id: 40, name: 'fwd', ty: T.type0(), val: T.const(999) }),
]);

// K-ATK-10: Wire tampering variants
const kAtk10BadMagic = (() => {
  const b = Buffer.from(idPropCert);
  b[5] = 2; // DCERT\x02
  return b;
})();
const kAtk10TamperedChecksum = (() => {
  const b = Buffer.from(fixAdd23);
  b[12] ^= 1;
  return b;
})();
const kAtk10TrailingRaw = Buffer.concat([fixAdd23, Buffer.from([42])]);
const kAtk10TrailingRehashed = (() => {
  const p = Buffer.concat([fixAdd23.subarray(0, -32), Buffer.from([7])]);
  return Buffer.concat([p, sha256(p)]);
})();
const kAtk10Truncated = fixAdd23.subarray(0, 32);
const kAtk10InvalidTag = (() => {
  const payload = Buffer.concat([
    Buffer.from('DCERT\x01', 'ascii'),
    u32(1),
    u32(40),
    u32(1),
    Buffer.from([99]), // invalid decl tag
  ]);
  return Buffer.concat([payload, sha256(payload)]);
})();
const kAtk10UnsortedTaint = bundle(40, [
  declDef({ id: 40, name: 'unsorted', eff: taint(Stratum.S2, [11, 7], []), ty: T.type0(), val: T.prop() }),
]);
const kAtk10DupTaint = bundle(40, [
  declDef({ id: 40, name: 'dup_taint', eff: taint(Stratum.S2, [7, 7], []), ty: T.type0(), val: T.prop() }),
]);

// --- 4. Run WASM vs Python dcert_referee.py Differential Matrix ---
const op1Cases = [
  ['pos/add_2_3_eq_5', fixAdd23, fixGoal, true, null],
  ['pos/clean_s1_id', idPropCert, idPropGoal, true, null],
  ['pos/tainted_s2_def', s2DefCert, s2DefGoal, true, null],
  ['pos/dep_s2_pair', s2DepProof, s2DepGoalSame, true, null],
  ['pos/pair_prop_ind', pairPCert, pairPGoal, true, null],
  ['pos/univ_poly_def', univDefCert, univDefCert, true, null],
  ...step5bFiles.map((f) => {
    const bytes = readFileSync(path.join(STEP5B_DIR, f));
    const expectOk = !f.includes('_bad');
    return [`${expectOk ? 'pos' : 'neg'}/step5b/${f}`, bytes, bytes, expectOk, null];
  }),
  // G-ATK-1..4
  ['G-ATK-1/wrong_goal_fixture', fixAdd23, fixWrongGoal, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-1/id_conclusion_swap', idPropCert, gAtk1Goal, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-2a/taint_drop_s2_to_s1', s2DefCert, gAtk2aGoal, false, 'E-FW2-TAINT-DROP'],
  ['G-ATK-2b/dep_offer_id_swap', s2DepProof, gAtk2bGoalOfferSwap, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-2b/eff_param_mismatch', s2DefCert, gAtk2bGoalEffParam, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-3/ctor_arg_swap', pairPCert, gAtk3Goal, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-3/different_vocabulary', fixAdd23, fixDiffVocab, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-4/univ_arity_mismatch', univDefCert, gAtk4GoalUniv, false, 'E-CERT-ROOT-MISMATCH'],
  ['G-ATK-4/univ_constraint_mismatch', univDefCert, gAtk4GoalConstraint, false, 'E-CERT-ROOT-MISMATCH'],
  // K-ATK-*
  ['K-ATK-1/level_cycle', kAtk1LevelCycle, kAtk1LevelCycle, false, 'E-KERNEL-LEVEL-CYCLE'],
  ['K-ATK-2/non_positive', kAtk2NonPositive, kAtk2NonPositive, false, 'E-KERNEL-NON-POSITIVE'],
  ['K-ATK-3/subsingleton_elim', kAtk3Subsingleton, kAtk3Subsingleton, false, 'E-KERNEL-LEVEL-ARITY'],
  ['K-ATK-4/partial_logical', fixPartial, fixGoal, false, 'E-KERNEL-PARTIAL-LOGICAL'],
  ['K-ATK-5/dead_let_taint_drop', fixDeadLet, fixGoal, false, 'E-FW2-TAINT-DROP'],
  ['K-ATK-6/u_signature_leak', fixULeak, fixGoal, false, 'E-READ-IMPORT'],
  ['K-ATK-7/offer_in_logical', fixOffer, fixGoal, false, 'E-FW2-OFFER-LOGICAL'],
  ['K-ATK-8/duplicate_const', kAtk8DuplicateConst, kAtk8DuplicateConst, false, 'E-KERNEL-DUPLICATE-CONST'],
  ['K-ATK-9/unknown_forward_const', kAtk9UnknownConst, kAtk9UnknownConst, false, 'E-KERNEL-FORWARD-REF'],
  ['K-ATK-10/bad_magic', kAtk10BadMagic, idPropGoal, false, 'E-CERT-BAD-MAGIC'],
  ['K-ATK-10/tampered_checksum', kAtk10TamperedChecksum, fixGoal, false, 'E-CERT-BAD-CHECKSUM'],
  ['K-ATK-10/trailing_raw', kAtk10TrailingRaw, fixGoal, false, 'E-CERT-TRAILING-BYTES'],
  ['K-ATK-10/trailing_rehashed', kAtk10TrailingRehashed, fixGoal, false, 'E-CERT-TRAILING-BYTES'],
  ['K-ATK-10/truncated', kAtk10Truncated, fixGoal, false, 'E-CERT-TRUNCATED'],
  ['K-ATK-10/invalid_tag', kAtk10InvalidTag, idPropGoal, false, 'E-CERT-INVALID-TAG'],
  ['K-ATK-10/unsorted_taint', kAtk10UnsortedTaint, s2DefGoal, false, null],
  ['K-ATK-10/dup_taint', kAtk10DupTaint, s2DefGoal, false, null],
];

const op2Cases = [
  ['pos/add_2_3_eq_5', fixAdd23, true],
  ['pos/clean_s1_id', idPropCert, true],
  ['pos/tainted_s2_def', s2DefCert, true],
  ['pos/pair_prop_ind', pairPCert, true],
  ['pos/univ_poly_def', univDefCert, true],
  ...step5bFiles.map((f) => {
    const expectOk = !f.includes('_bad');
    return [`${expectOk ? 'pos' : 'neg'}/step5b/${f}`, readFileSync(path.join(STEP5B_DIR, f)), expectOk];
  }),
  ['K-ATK-1/level_cycle', kAtk1LevelCycle, false],
  ['K-ATK-2/non_positive', kAtk2NonPositive, false],
  ['K-ATK-4/partial', fixPartial, false],
  ['K-ATK-5/dead_let', fixDeadLet, false],
  ['K-ATK-6/u_leak', fixULeak, false],
  ['K-ATK-7/offer', fixOffer, false],
  ['K-ATK-10/bad_magic', kAtk10BadMagic, false],
  ['K-ATK-10/unsorted_taint', kAtk10UnsortedTaint, false],
  ['K-ATK-10/dup_taint', kAtk10DupTaint, false],
];

const pyBatch = [
  ...op1Cases.map(([, c, g]) => ({ op: 1, cert: c.toString('base64'), goal: g.toString('base64') })),
  ...op2Cases.map(([, c]) => ({ op: 2, cert: c.toString('base64') })),
];

const pyEnv = { ...process.env, PYTHONDONTWRITEBYTECODE: '1' };
const pyResults = JSON.parse(
  execFileSync('python3', ['-B', '-O', REFEREE_PY_PATH, '--batch-json'], {
    input: JSON.stringify(pyBatch),
    encoding: 'utf8',
    env: pyEnv,
    maxBuffer: 32 * 1024 * 1024,
  }),
);
assert.equal(pyResults.length, op1Cases.length + op2Cases.length);

let idx = 0;
const exportedPositiveLean = {};
for (const [label, c, g, expectOk, expectCode] of op1Cases) {
  const w = wasmOp1(c, g);
  const py = pyResults[idx++];
  assert.equal(w.ok, expectOk, `${label} WASM ok mismatch: ${JSON.stringify(w)}`);
  assert.equal(py.ok, w.ok, `${label} Python vs WASM ok mismatch: py=${JSON.stringify(py)} wasm=${JSON.stringify(w)}`);
  if (w.ok) {
    assert.equal(py.root_id, w.root_id, `${label} root_id mismatch`);
    assert.equal(py.sha256, w.sha256, `${label} sha256 mismatch`);
  } else {
    assert.equal(py.code, w.code, `${label} error code mismatch: py=${py.code} wasm=${w.code}`);
    if (expectCode !== null) {
      assert.equal(w.code, expectCode, `${label} expected code ${expectCode}, got ${w.code}`);
    }
  }
}

for (const [label, c, expectOk] of op2Cases) {
  const w = wasmOp2(c);
  const py = pyResults[idx++];
  assert.equal(w.ok, expectOk, `${label} op2 WASM ok mismatch: ${JSON.stringify(w)}`);
  assert.equal(py.ok, w.ok, `${label} op2 Python vs WASM mismatch`);
  if (w.ok) {
    assert.equal(py.root_id, w.root_id, `${label} op2 root_id mismatch`);
    assert.equal(py.sha256, w.sha256, `${label} op2 sha256 mismatch`);
    assert.ok(typeof w.lean4 === 'string' && w.lean4.includes('#print axioms'), `${label} missing lean4 export`);
    exportedPositiveLean[label] = w.lean4;
  } else {
    assert.equal(py.code, w.code, `${label} op2 code mismatch: py=${py.code} wasm=${w.code}`);
  }
}
console.log(
  `PASS WASM vs Python referee parity: ${op1Cases.length} op1 + ${op2Cases.length} op2 = ${pyResults.length} cases 100% matched`,
);

// --- 5. Referee 3: Lean 4.30.0-rc2 + KernelSoundness.lean Cross Verification ---
function verifyExportedLeanPositive(label, leanSrc, oracleSuffix, expectedRoot) {
  const res = runLeanStdin(`${leanSrc}\n${oracleSuffix}\n`);
  assert.equal(res.rc, 0, `${label} Lean 4 compile failed (rc=${res.rc}):\n${res.stdout}\n${res.stderr}`);
  assert.equal(res.stderr.trim(), '', `${label} unexpected Lean stderr:\n${res.stderr}`);
  const lines = res.stdout.trim().split('\n').map((s) => s.trim()).filter(Boolean);
  assert.equal(lines.length, 2, `${label} expected 2 axiom lines, got ${JSON.stringify(lines)}`);
  assert.equal(
    lines[0],
    `'${expectedRoot}' does not depend on any axioms`,
    `${label} exported proof used non-empty axioms: ${lines[0]}`,
  );
  assert.equal(lines[1], lines[0], `${label} oracle axiom line mismatch`);
}

function verifyExportedLeanRejected(label, leanSrc, badOracleSuffix) {
  const res = runLeanStdin(`${leanSrc}\n${badOracleSuffix}\n`);
  assert.notEqual(res.rc, 0, `${label} Lean 4 referee MUST reject attacked goal!`);
}

// 5a. Positive Lean 4.30 replay + independent type oracle + axioms == []
verifyExportedLeanPositive(
  'pos/add_2_3_eq_5',
  exportedPositiveLean['pos/add_2_3_eq_5'],
  `open DaoliKernelExport in
example : DEq DNat
    (dadd (DNat.succ (DNat.succ DNat.zero))
          (DNat.succ (DNat.succ (DNat.succ DNat.zero))))
    (DNat.succ (DNat.succ (DNat.succ (DNat.succ (DNat.succ DNat.zero))))) :=
  @DaoliKernelExport.add_2_3_eq_5
#print axioms DaoliKernelExport.add_2_3_eq_5`,
  'DaoliKernelExport.add_2_3_eq_5',
);

verifyExportedLeanPositive(
  'pos/clean_s1_id',
  exportedPositiveLean['pos/clean_s1_id'],
  `example : ∀ (P : Prop), P → P := @DaoliKernelExport.g1_id
#print axioms DaoliKernelExport.g1_id`,
  'DaoliKernelExport.g1_id',
);

verifyExportedLeanPositive(
  'pos/tainted_s2_def',
  exportedPositiveLean['pos/tainted_s2_def'],
  `example : Type := @DaoliKernelExport.g2_s2
#print axioms DaoliKernelExport.g2_s2`,
  'DaoliKernelExport.g2_s2',
);

verifyExportedLeanPositive(
  'pos/pair_prop_ind',
  exportedPositiveLean['pos/pair_prop_ind'],
  `example : ∀ (P Q : Prop), P → DaoliKernelExport.PairP P Q := @DaoliKernelExport.g3_pair
#print axioms DaoliKernelExport.g3_pair`,
  'DaoliKernelExport.g3_pair',
);

verifyExportedLeanPositive(
  'pos/univ_poly_def',
  exportedPositiveLean['pos/univ_poly_def'],
  `example : Sort (1 + 1) := @DaoliKernelExport.g4_univ.{1}
#print axioms DaoliKernelExport.g4_univ`,
  'DaoliKernelExport.g4_univ',
);

// 5b. G-ATK-1..4 Lean 4.30 Goal-Bypass Rejections
verifyExportedLeanRejected(
  'G-ATK-1/add_2_3_eq_4',
  exportedPositiveLean['pos/add_2_3_eq_5'],
  `open DaoliKernelExport in
example : DEq DNat
    (dadd (DNat.succ (DNat.succ DNat.zero))
          (DNat.succ (DNat.succ (DNat.succ DNat.zero))))
    (DNat.succ (DNat.succ (DNat.succ (DNat.succ DNat.zero)))) :=
  @DaoliKernelExport.add_2_3_eq_5`,
);

verifyExportedLeanRejected(
  'G-ATK-1/id_conclusion_swap',
  exportedPositiveLean['pos/clean_s1_id'],
  `example : ∀ (P Q : Prop), P → Q := @DaoliKernelExport.g1_id`,
);

verifyExportedLeanRejected(
  'G-ATK-3/ctor_arg_swap',
  exportedPositiveLean['pos/pair_prop_ind'],
  `example : ∀ (P Q : Prop), Q → DaoliKernelExport.PairP P Q := @DaoliKernelExport.g3_pair`,
);

verifyExportedLeanRejected(
  'G-ATK-4/univ_level_mismatch',
  exportedPositiveLean['pos/univ_poly_def'],
  `example : Type := @DaoliKernelExport.g4_univ.{1}`,
);

// 5c. K-ATK-2, K-ATK-3, K-ATK-12 Lean 4.30 Semantic & Axiom-Smuggling Rejections
const kAtk2Lean = runLeanStdin(
  `set_option autoImplicit false
inductive BadNeg : Type where
  | mk : (BadNeg → Prop) → BadNeg`,
);
assert.notEqual(kAtk2Lean.rc, 0, 'K-ATK-2 non-positive inductive must be rejected by Lean 4');

const kAtk3Lean = runLeanStdin(
  `set_option autoImplicit false
inductive DOr (P Q : Prop) : Prop where
  | inl : P → DOr P Q
  | inr : Q → DOr P Q
example (P Q : Prop) (h : DOr P Q) : Bool := DOr.rec (fun _ => true) (fun _ => false) h`,
);
assert.notEqual(kAtk3Lean.rc, 0, 'K-ATK-3 subsingleton elim must be rejected by Lean 4');

// K-ATK-12: axiom smuggling check on exported add_2_3_eq_5
const smuggledBase = exportedPositiveLean['pos/add_2_3_eq_5'].replace(
  'theorem add_2_3_eq_5 :',
  'private theorem add_2_3_eq_5_smuggled :',
);
assert.notEqual(smuggledBase, exportedPositiveLean['pos/add_2_3_eq_5'], 'expected add_2_3_eq_5 decl');
const axiomMarker = '#print axioms add_2_3_eq_5';
assert.ok(smuggledBase.includes(axiomMarker), 'expected #print axioms add_2_3_eq_5');
const kAtk12Res = runLeanStdin(
  smuggledBase.replace(
    axiomMarker,
    `private theorem smuggle_keep {P Q : Prop} (p : P) (_h : Q) : P := p
theorem add_2_3_eq_5 :
    DEq DNat
      (dadd (DNat.succ (DNat.succ DNat.zero))
        (DNat.succ (DNat.succ (DNat.succ DNat.zero))))
      (DNat.succ (DNat.succ (DNat.succ (DNat.succ (DNat.succ DNat.zero))))) :=
  smuggle_keep add_2_3_eq_5_smuggled (propext (Iff.rfl : True ↔ True))
${axiomMarker}`,
  ),
);
assert.equal(kAtk12Res.rc, 0, `Smuggled theorem failed to elaborate:\n${kAtk12Res.stdout}\n${kAtk12Res.stderr}`);
assert.ok(
  kAtk12Res.stdout.includes('propext') && !kAtk12Res.stdout.includes("'DaoliKernelExport.add_2_3_eq_5' does not depend on any axioms"),
  `K-ATK-12 propext smuggling was not caught: ${kAtk12Res.stdout}`,
);

// 5d. KernelSoundness.lean Wire & Taint Cross Checks (O(1) kernel checks via decodePayload / leTaint)
function toLeanBytes(buf) {
  return '[' + Array.from(buf).join(', ') + ']';
}

const kernelSoundnessSrc = readFileSync(KERNEL_SOUNDNESS_LEAN, 'utf8');
const wireBatchChecks = runLeanStdin(`${kernelSoundnessSrc}

-- Positive decodePayload / WFBundle check matching JS wire builder
example :
    (match KernelSoundness.decodePayload (KernelSoundness.encodePayload
        ⟨40, [.defDecl 40 [103, 50] 0 0 ⟨.S2, [7], []⟩ false true [] (.sort (.succ .zero)) (.sort .zero)]⟩) with
      | some (b, []) => decide (b.rootId = 40)
      | _ => false) = true := rfl

-- G-ATK-2 / FW2 taint isolation checks
example : ¬ KernelSoundness.leTaint ⟨.S2, [7], []⟩ KernelSoundness.cleanS1 := by
  intro h
  cases h.2.1 7 (.head _)

example : ¬ KernelSoundness.leTaint ⟨.S2, [7], []⟩ ⟨.S2, [9], []⟩ := by
  intro h
  have hm := h.2.1 7 (.head _)
  cases hm with
  | tail _ hm2 => cases hm2

-- K-ATK-10 wire tamper checks matching WASM & Python decoders
example : KernelSoundness.decodeDcert ${toLeanBytes(kAtk10Truncated)} = none := rfl
example : KernelSoundness.decodePayload ${toLeanBytes(kAtk10BadMagic.subarray(0, -32))} = none := rfl
example : KernelSoundness.decodePayload ${toLeanBytes(kAtk10InvalidTag.subarray(0, -32))} = none := rfl
example : KernelSoundness.decodePayload ${toLeanBytes(kAtk10UnsortedTaint.subarray(0, -32))} = none := rfl
example : KernelSoundness.decodePayload ${toLeanBytes(kAtk10DupTaint.subarray(0, -32))} = none := rfl
set_option maxRecDepth 4096 in
example :
    (match KernelSoundness.decodePayload ${toLeanBytes(Buffer.concat([idPropCert.subarray(0, -32), Buffer.from([42])]))} with
      | some (_, _ :: _) => true
      | _ => false) = true := rfl
`);
assert.equal(
  wireBatchChecks.rc,
  0,
  `KernelSoundness wire/taint cross-checks failed:\n${wireBatchChecks.stdout}\n${wireBatchChecks.stderr}`,
);
assert.equal(wireBatchChecks.stderr.trim(), '', `Unexpected Lean stderr:\n${wireBatchChecks.stderr}`);

// Negative Lean checks on KernelSoundness: [U] typing & dropped taint MUST fail
const negUCheck = runLeanStdin(`${kernelSoundnessSrc}
example : KernelSoundness.HasType [] [] (.sort .zero) (.sort (.succ .zero)) KernelSoundness.readingU :=
  .sort [] .zero
`);
assert.notEqual(negUCheck.rc, 0, 'KernelSoundness must forbid readingU in HasType');

const negTaintDropCheck = runLeanStdin(`${kernelSoundnessSrc}
example : KernelSoundness.leTaint ⟨.S2, [7], []⟩ KernelSoundness.cleanS1 := by decide
`);
assert.notEqual(negTaintDropCheck.rc, 0, 'KernelSoundness must reject S2@[7] <= cleanS1');

console.log(
  `PASS 3-referee cross-verification (WASM + Python dcert_referee.py + Lean 4.30.0-rc2): ` +
    `${op1Cases.length} op1 + ${op2Cases.length} op2 + 5 positive Lean oracles + G-ATK-1..4 + K-ATK-1..12 verified`,
);
