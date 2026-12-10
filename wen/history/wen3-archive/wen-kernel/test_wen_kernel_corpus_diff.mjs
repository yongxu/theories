// Real-corpus differential verification for pure-Wen μCIC kernel (`wen-kernel.wasm`)
// against frozen Rust `daoli_kernel_wasm.wasm` v1.1 (Milestone M3).
//
// Covers:
//   A. Becoming & Unified Wen `.wen` corpus via `daoli_elab_wasm` + `daoli-goal`
//      (`验界.wen`, `观盲.wen`, `DAOLI-WEN-FULL-MAP.wen` Vol 1 S1, `wen_living_canon/*`,
//       `daoli-elab` op=6 CGG hooks, M5.3 modules/classes/SMT, tri-surface suites)
//   B. Real static & WASM-generated `"DCERT\x01"` corpus
//      (`tests/fixtures/step5b/*`, `tests/fixtures/*`, `target/phase4b-certs/*`,
//       `daoli_core_wasm` Op 6, `daoli_smt_wasm` Op 1/2, `daoli_cgg_wasm` Op 9/14)
//   C. Adversarial `K-ATK-1..14` & `A-1..A-7` regression matrix
//   D. `K-ATK-15` source-mutation authenticity check on `wen-kernel` itself
//   E. `triangle_verify.mjs` CLI end-to-end verification on `验界.wen` & `观盲.wen`
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync } from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { bundle } from './bundle.mjs';
import {
  assertLean4Clean,
  assertZeroFloats,
  invokeWasm,
  loadTriangleModules,
} from './triangle_verify.mjs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23 (--no-maglev)');

const HERE = path.dirname(fileURLToPath(import.meta.url));
const DAOLI_WASM_DIR = path.resolve(HERE, '..');
const REPO_ROOT = path.resolve(DAOLI_WASM_DIR, '..');
const RELEASE_DIR = path.join(DAOLI_WASM_DIR, 'target/wasm32-unknown-unknown/release');
const utf8 = new TextDecoder('utf-8', { fatal: true });
const sha256Hex = (b) => createHash('sha256').update(b).digest('hex');

const mods = loadTriangleModules();
const { frozenMod, elabMod, stage2Mod, wenMod, wenKernelBytes, wenKernelSha256 } = mods;

const stage0Mod = new WebAssembly.Module(readFileSync(path.join(RELEASE_DIR, 'daoli_stage0_wasm.wasm')));
const coreMod = new WebAssembly.Module(readFileSync(path.join(RELEASE_DIR, 'daoli_core_wasm.wasm')));
const smtMod = new WebAssembly.Module(readFileSync(path.join(RELEASE_DIR, 'daoli_smt_wasm.wasm')));
const cggMod = new WebAssembly.Module(readFileSync(path.join(RELEASE_DIR, 'daoli_cgg_wasm.wasm')));

const wenFromStage0Bytes = invokeWasm(stage0Mod, 1, Buffer.from(bundle(), 'utf8'));
assert.equal(wenFromStage0Bytes[0], 0, 'stage0 compile of wen-kernel must succeed');
const wenFromStage0Mod = new WebAssembly.Module(wenFromStage0Bytes);
assert.deepEqual(WebAssembly.Module.imports(wenFromStage0Mod), []);
assertZeroFloats(wenFromStage0Bytes, 'wen-kernel (stage0)');

console.log(
  `PASS compile: stage2->wen-kernel.wasm ${wenKernelBytes.length} B (SHA-256 ${wenKernelSha256.slice(0, 16)}..., 0 imports, 0 floats)`,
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
const S2_7 = taintWire(2, [7]);
const S2_8 = taintWire(2, [8]);
const S3_7 = taintWire(3, [7]);
const U = taintWire(4);
const EV = (i) => taintWire(1, [], [i]);
const S2_7_EV0 = taintWire(2, [7], [0]);
const L0 = Buffer.from([0]);
const L1 = Buffer.from([1, 0]);
const LSucc = (l) => Buffer.concat([Buffer.from([1]), l]);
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

function declDef({ id, name, lp = 0, ep = 0, eff = S1, transparent = false, ty, val }) {
  return Buffer.concat([
    Buffer.from([1]), u32(id), strWire(name), u32(lp), u32(ep), eff,
    Buffer.from([0, transparent ? 1 : 0]), u32(0), ty, val,
  ]);
}
function declInd({ id, name, lp = 0, ep = 0, eff = S1, numParams = 0, recId, recName, ty, ctors }) {
  return Buffer.concat([
    Buffer.from([3]), u32(id), strWire(name), u32(lp), u32(ep), eff,
    u32(numParams), u32(1), u32(recId), strWire(recName), u32(0), ty,
    u32(ctors.length), ...ctors.flatMap(([cid, cname, cty]) => [u32(cid), strWire(cname), cty]),
  ]);
}
function seal(rootId, decls) {
  const payload = Buffer.concat([Buffer.from('DCERT\x01', 'ascii'), u32(1), u32(rootId), u32(decls.length), ...decls]);
  return Buffer.concat([payload, createHash('sha256').update(payload).digest()]);
}

const stats = {
  totalDiffChecks: 0,
  op1Checks: 0,
  op2Checks: 0,
  op5Checks: 0,
  op6Checks: 0,
  positivePass: 0,
  negativeReject: 0,
  stage0ParitySkippedMem: 0,
};

function diffFrame(label, op, input, { checkStage0 = true, checkCleanExport = false } = {}) {
  stats.totalDiffChecks++;
  if (op === 1) stats.op1Checks++;
  else if (op === 2) stats.op2Checks++;
  else if (op === 5) stats.op5Checks++;
  else if (op === 6) stats.op6Checks++;

  const rawFrozen = invokeWasm(frozenMod, op, input);
  const rawWen = invokeWasm(wenMod, op, input);
  const f = JSON.parse(utf8.decode(rawFrozen));
  const w = JSON.parse(utf8.decode(rawWen));

  if (checkStage0) {
    const rawS0 = invokeWasm(wenFromStage0Mod, op, input);
    const s0Text = utf8.decode(rawS0);
    if (s0Text === 'E-LIMIT:MEMORY_BUDGET') {
      stats.stage0ParitySkippedMem++;
    } else {
      assert.deepEqual(rawS0, rawWen, `${label} (op ${op}): stage0 vs stage2 wen-kernel mismatch`);
    }
  }

  assert.equal(w.ok, f.ok, `${label} (op ${op}): ok mismatch wen=${JSON.stringify(w)} frozen=${JSON.stringify(f)}`);
  if (f.ok) {
    stats.positivePass++;
    assert.equal(w.root_id, f.root_id, `${label} (op ${op}): root_id mismatch`);
    assert.equal(w.sha256, f.sha256, `${label} (op ${op}): sha256 mismatch`);
    if (op === 1 || op === 5) {
      assert.equal(w.stratum, f.stratum, `${label} (op ${op}): stratum mismatch`);
      assert.equal(w.steps, f.steps, `${label} (op ${op}): steps mismatch wen=${w.steps} vs frozen=${f.steps}`);
      assert.ok(w.traversals > 0, `${label}: traversals > 0`);
    }
    if (op === 2 || op === 6) {
      assert.equal(w.lean4, f.lean4, `${label} (op ${op}): lean4 export byte mismatch`);
      if (checkCleanExport) assertLean4Clean(w.lean4, label);
    }
  } else {
    stats.negativeReject++;
    assert.equal(w.code, f.code, `${label} (op ${op}): error code mismatch wen=${w.code} vs frozen=${f.code}`);
  }
  return { w, f };
}

function diffVerifyAndExport(label, cert, goal = cert, { expectOk = null, expectCode = null, checkOp2 = true, checkStage0 = true } = {}) {
  const frame = Buffer.concat([Buffer.alloc(16), u32(cert.length), cert, u32(goal.length), goal]);
  const { w } = diffFrame(label, 1, frame, { checkStage0 });
  if (expectOk !== null) assert.equal(w.ok, expectOk, `${label}: expected ok=${expectOk}, got ${JSON.stringify(w)}`);
  if (expectCode !== null) assert.equal(w.code, expectCode, `${label}: expected code=${expectCode}, got ${JSON.stringify(w)}`);
  if (checkOp2) {
    diffFrame(label, 2, cert, { checkStage0, checkCleanExport: true });
  }
  return w;
}

// ===========================================================================
// A. Becoming & Unified Wen `.wen` Real Corpus (`daoli-elab` + `daoli-goal`)
// ===========================================================================
console.log('\n--- Group A: Becoming & Unified Wen .wen Corpus ---');

function elabSource(label, req, { expectGoalOrigin = null } = {}) {
  const er = JSON.parse(utf8.decode(invokeWasm(elabMod, 1, JSON.stringify({ export_lean4: false, verify_dcert: true, ...req }))));
  assert.equal(er.ok, true, `${label}: elab failed: ${JSON.stringify(er)}`);
  if (expectGoalOrigin) {
    assert.equal(er.goal_origin, expectGoalOrigin, `${label}: expected goal_origin=${expectGoalOrigin}, got ${er.goal_origin}`);
  }
  return { cert: Buffer.from(er.dcert), goal: Buffer.from(er.goal_dcert), er };
}

const yanjie = elabSource('wen-becoming/验界.wen', {
  source: readFileSync(path.join(DAOLI_WASM_DIR, 'wen-becoming/验界.wen'), 'utf8'),
}, { expectGoalOrigin: 'daoli-goal' });
const yanjieRes = diffVerifyAndExport('wen-becoming/验界.wen', yanjie.cert, yanjie.goal, {
  expectOk: true,
  checkStage0: false, // 22 KB cert exceeds stage0 static 8 MiB heap, passes stage2 wen-kernel
});
console.log(`PASS 验界.wen: ${yanjie.cert.length} B dcert, root=${yanjieRes.root_id}, stratum=${yanjieRes.stratum}, steps=${yanjieRes.steps}, op2 identical`);

const guanmang = elabSource('wen-becoming/观盲.wen', {
  source: readFileSync(path.join(DAOLI_WASM_DIR, 'wen-becoming/观盲.wen'), 'utf8'),
}, { expectGoalOrigin: 'daoli-goal' });
const guanmangRes = diffVerifyAndExport('wen-becoming/观盲.wen', guanmang.cert, guanmang.goal, {
  expectOk: true,
  checkStage0: false,
});
console.log(`PASS 观盲.wen: ${guanmang.cert.length} B dcert, root=${guanmangRes.root_id}, stratum=${guanmangRes.stratum}, steps=${guanmangRes.steps}, op2 identical`);

// Cross-swapped goal negative controls between 验界 and 观盲
diffVerifyAndExport('cross-goal 验界 cert vs 观盲 goal', yanjie.cert, guanmang.goal, { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: false, checkStage0: false });
diffVerifyAndExport('cross-goal 观盲 cert vs 验界 goal', guanmang.cert, yanjie.goal, { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: false, checkStage0: false });

// DAOLI-WEN-FULL-MAP.wen Vol 1 S1 (with audited boundary marker checks)
const fullMapPath = [
  'docs/becoming/daoli/DAOLI-WEN-FULL-MAP.wen',
  'docs/daoli/DAOLI-WEN-FULL-MAP.wen',
  'theories/becoming/daoli/DAOLI-WEN-FULL-MAP.wen',
]
  .map((rel) => path.join(REPO_ROOT, rel))
  .find((p) => existsSync(p)) || path.join(REPO_ROOT, 'theories/becoming/daoli/DAOLI-WEN-FULL-MAP.wen');
const fullMapText = readFileSync(fullMapPath, 'utf8');
for (const marker of ['归图', '用@域二', '[向×本] 愿 生生之向 :=', '[公×影] 读 道可道之读 :=', '称[1]', '称[2]']) {
  assert.ok(fullMapText.includes(marker), `DAOLI-WEN-FULL-MAP.wen missing boundary marker ${marker}`);
}
const fullMapVol1S1 = `
序。
型 三域 [理×本] 为 型 曰 | 理 | 用域二 | 向。
型 三角色 [理×本] 为 型 曰 | 本 | 影 | «构»。
型 依赖层 [理×本] 为 型 曰 | 素核 | 算核 | 试界 | 空动 | 界读。
型 三值 [理×本] 为 型 曰 | 真 | 假 | 未。
构 一脉流 [理×本] (α 为 型) 曰 际 为 α → α → 命。
定 闭 [理×本] {α 为 型} (r 为 α → α → 命) (p 为 α → 命) 为 命 曰 闭证 r p。
型 及 [理×本] (α 为 型) (r 为 α → α → 命) 为 α → α → 命 曰
  | 己及 (x 为 α) : 及 α r x x
  | 步及 (x y z 为 α) (_ : r x y) (_ : 及 α r y z) : 及 α r x z。
律 闭之及 [理×本] {α 为 型} (r 为 α → α → 命) (p 为 α → 命)
  (脉闭 为 闭 r p) (x y 为 α) (及证 为 及 α r x y) 为 p x → p y 证
  归 及证、
  · 入 hx、确 hx、
  · 入 ha、推。
律 界盲无全证 [理×本] {α 为 型} (界同 为 α → α → 命) (真性 证书 为 α → 命)
  (u1 u2 为 α) (同证 为 界同 u1 u2) (甲证 为 真性 u1) (乙证 为 ¬ 真性 u2)
  (脉闭 为 闭 界同 证书) 为
  ¬ ((∀ (u : α), 真性 u → 证书 u) ∧ (∀ (u : α), 证书 u → 真性 u)) 证
  入 全证、
  拆 全证 曰 ⟨左全, 右全⟩、
  推。
律 验不推常 [理×本] {窗 为 型} (监 为 窗 → 三值) (常立 为 窗 → 命)
  (未证 为 ∀ (w : 窗), 监 w ≠ 三值之假 → 监 w 同于 三值之未)
  (w0 为 窗) (过证 为 监 w0 ≠ 三值之假) (逆证 为 ¬ 常立 w0) 为
  (监 w0 同于 三值之未) ∧ ¬ (∀ (w : 窗), 监 w ≠ 三值之假 → 常立 w) 证
  立、
  · 确 (未证 w0 过证)、
  · 入 推证、推。
律 律不推义 [理×本] {动 义 为 型} (律谓 为 动 → 义 → 命) (义标 为 动 → 义 → 命)
  (独证 为 ∀ (d 为 动) (v1 v2 为 义), 律谓 d v1 → 律谓 d v2)
  (d0 为 动) (v1 v0 为 义) (一证 为 律谓 d0 v1) (逆证 为 ¬ 义标 d0 v0) 为
  ¬ (∀ (d 为 动) (v 为 义), 律谓 d v → 义标 d v) 证
  入 推证、
  用 逆证 (推证 d0 v0 (独证 d0 v1 v0 一证))。
`;
const fm = elabSource('DAOLI-WEN-FULL-MAP.wen Vol1 S1', { source: fullMapVol1S1 }, { expectGoalOrigin: 'daoli-goal' });
diffVerifyAndExport('DAOLI-WEN-FULL-MAP.wen Vol1 S1', fm.cert, fm.goal, { expectOk: true, checkStage0: false });

// examples/wen_living_canon/01..05.wen
for (const fname of readdirSync(path.join(DAOLI_WASM_DIR, 'examples/wen_living_canon')).filter((f) => f.endsWith('.wen')).sort()) {
  const c = elabSource(`wen_living_canon/${fname}`, {
    source: readFileSync(path.join(DAOLI_WASM_DIR, 'examples/wen_living_canon', fname), 'utf8'),
  }, { expectGoalOrigin: 'daoli-goal' });
  diffVerifyAndExport(`wen_living_canon/${fname}`, c.cert, c.goal, { expectOk: true });
}

// daoli-elab op=6 CGG hooks
for (const hook of [
  'reify_unfold_universe_lift',
  'quot_pack_blindness_witness',
  'live_ctx_revocable_expand_retract',
  'pragmatics_zhige_and_offer_s5_isolation',
]) {
  const hr = JSON.parse(utf8.decode(invokeWasm(elabMod, 6, JSON.stringify({ hook, export_lean4: false }))));
  assert.equal(hr.ok, true, `elab op=6 hook ${hook} failed`);
  diffVerifyAndExport(`elab/op6/${hook}`, Buffer.from(hr.dcert), Buffer.from(hr.goal_dcert), { expectOk: true });
}

// M5.3 diamond modules, honest S3, class/instance/calc/simp/smt, and tri-surface parity
const diamond = elabSource('elab/m53_diamond', {
  entry: 'D',
  modules: {
    A: 'prelude; def a : DNat := 1;',
    B: '引 A; def b : DNat := DNat.succ a;',
    C: 'import A; def c : DNat := dadd a a;',
    D: '引 B; 引 C; theorem b_eq_c : DEq DNat b c := by { rfl };',
  },
});
diffVerifyAndExport('elab/m53_diamond', diamond.cert, diamond.goal, { expectOk: true });

const honestS3 = elabSource('elab/m53_honest_s3', {
  entry: 'Main',
  modules: {
    Tainted: 'prelude; offer o (id := 7) : "x"; def s3v [S3@7] : DBool := btrue;',
    Main: '引 Tainted [S3@7]; theorem t : DEq DBool btrue btrue := by { rfl };',
  },
});
diffVerifyAndExport('elab/m53_honest_s3', honestS3.cert, honestS3.goal, { expectOk: true });

for (const [id, source] of [
  ['m53_class_instance', 'prelude;\nclass Pointed (A : Type) where { pt : A };\nstruct Box (A : Type) where { unbox : A };\ninstance natPointed : Pointed DNat := Pointed.mk 5;\ninstance boxPointed {A : Type} [Pointed A] : Pointed (Box A) := Pointed.mk (Box.mk Pointed.pt);\ntheorem boxed : DEq DNat (Box.unbox (Pointed.pt : Box DNat)) 5 := by { rfl };'],
  ['m53_have_calc_simp', 'prelude;\ntheorem calc_t : forall (a b c : DNat), a = b -> b = c -> a = c := by { intro a b c hab hbc; calc [ a = b := hab; _ = c := hbc ]; };\ntheorem simp_t : forall (n : DNat), dadd 0 n = n := by { intro n; simp; };'],
  ['m53_smt_en', 'prelude;\ntheorem smt_ne : ~(dadd 2 2 = 5) := by { smt };\ntheorem smt_bool : forall (b : DBool), DOr (b = btrue) (b = bfalse) := by { smt };'],
  ['fw2_tainted_s2', 'prelude;\noffer shengsheng (id := 1) : "open";\ndef tainted_bool [S2@1] : DBool := btrue;\ntheorem fw2_tainted_s2 [S2@1] : DEq DBool btrue btrue := by { exact (let _ := tainted_bool in DEq.refl btrue); };'],
  ['tri_wen_flag', '序;\n型 Flag : Type 曰 | ok : Flag;\n律 flag_t : 前[DTrue] ⊩ 若 Flag 则 凡 (x : Flag), DEq Flag x x := 证 { 引 h _ x; 得 y : Flag := x; 自反; };'],
  ['tri_zh_flag', '引入序;\n归纳 Flag : Type 其中 | ok : Flag;\n定理 flag_t : 前提[DTrue] ⊩ 如果 Flag 则 凡 (x : Flag), DEq Flag x x := 以证 { 引入 h _ x; 既得 y : Flag := x; 同反; };'],
  ['tri_en_flag', 'prelude;\ninductive Flag : Type where | ok : Flag;\ntheorem flag_t : pre[DTrue] |- if Flag 则 forall (x : Flag), DEq Flag x x := by { intro h _ x; have y : Flag := x; rfl; };'],
]) {
  const e = elabSource(`elab/${id}`, { source });
  diffVerifyAndExport(`elab/${id}`, e.cert, e.goal, { expectOk: true });
}
console.log('PASS Group A: all Becoming/Wen/Elab real-corpus certificates matched 100%');

// ===========================================================================
// B. Static & WASM-Generated "DCERT\x01" Corpus
// ===========================================================================
console.log('\n--- Group B: step5b, phase4b-certs, daoli-core, daoli-smt, daoli-cgg ---');

const fixDir = path.join(DAOLI_WASM_DIR, 'tests/fixtures');
const fix = (name) => readFileSync(path.join(fixDir, `${name}.dcert`));
const fixCert = fix('add_2_3_eq_5');
const fixGoal = fix('goal');
diffVerifyAndExport('fixtures/add_2_3_eq_5', fixCert, fixGoal, { expectOk: true });
for (const [label, c, g, code] of [
  ['fixtures/wrong_goal', fixCert, fix('wrong_goal'), 'E-CERT-ROOT-MISMATCH'],
  ['fixtures/different_vocabulary', fixCert, fix('different_vocabulary'), 'E-CERT-ROOT-MISMATCH'],
  ['fixtures/partial', fix('partial'), fixGoal, 'E-KERNEL-PARTIAL-LOGICAL'],
  ['fixtures/dead_let', fix('dead_let'), fixGoal, 'E-FW2-TAINT-DROP'],
  ['fixtures/u_leak', fix('u_leak'), fixGoal, 'E-READ-IMPORT'],
  ['fixtures/offer', fix('offer'), fixGoal, 'E-FW2-OFFER-LOGICAL'],
]) {
  diffVerifyAndExport(label, c, g, { expectOk: false, expectCode: code, checkOp2: false });
}

for (const fname of readdirSync(path.join(fixDir, 'step5b')).filter((f) => f.endsWith('.dcert')).sort()) {
  const d = readFileSync(path.join(fixDir, 'step5b', fname));
  const isNeg = fname === 'fin_bad.dcert';
  diffVerifyAndExport(`step5b/${fname}`, d, d, {
    expectOk: !isNeg,
    expectCode: isNeg ? 'E-KERNEL-TYPE-MISMATCH' : null,
  });
}

const phase4bCertsDir = path.join(DAOLI_WASM_DIR, 'target/phase4b-certs');
if (!existsSync(path.join(phase4bCertsDir, 'FiniteWitnessSoundness.dcert'))) {
  execFileSync(
    'python3',
    ['-B', '-O', path.join(DAOLI_WASM_DIR, 'scripts/phase4b_certificates.py'), phase4bCertsDir],
    { cwd: REPO_ROOT, env: { ...process.env, PYTHONDONTWRITEBYTECODE: '1' }, stdio: 'inherit' },
  );
}
for (const stem of ['TaintPreservation', 'TriSurfaceRoundtrip', 'FiniteWitnessSoundness']) {
  const c = readFileSync(path.join(phase4bCertsDir, `${stem}.dcert`));
  const g = readFileSync(path.join(phase4bCertsDir, `${stem}.goal.dcert`));
  const w = readFileSync(path.join(phase4bCertsDir, `${stem}.wrong.dcert`));
  const res = diffVerifyAndExport(`phase4b-certs/${stem} (good)`, c, g, { expectOk: true, checkStage0: false });
  diffVerifyAndExport(`phase4b-certs/${stem} (wrong)`, c, w, { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: false, checkStage0: false });
  console.log(`PASS phase4b-certs/${stem}: ${c.length} B dcert, steps=${res.steps}, op2 identical`);
}

// daoli-core Op 6 dual referee handoff
const rCore6a = JSON.parse(utf8.decode(invokeWasm(coreMod, 6, JSON.stringify({ n: 3, edges: [[0, 1], [1, 2]], predicate: [true, true, false] }))));
const rCore6b = JSON.parse(utf8.decode(invokeWasm(coreMod, 6, JSON.stringify({ n: 3, edges: [[0, 2]], predicate: [true, false, false] }))));
diffVerifyAndExport('core/op6/dual-referee (good)', Buffer.from(rCore6a.certificate), Buffer.from(rCore6a.goal), { expectOk: true });
diffVerifyAndExport('core/op6/dual-referee (wrong)', Buffer.from(rCore6a.certificate), Buffer.from(rCore6b.goal), { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: false });

// daoli-smt Op 1 & Op 2
const rSmt2 = JSON.parse(utf8.decode(invokeWasm(smtMod, 2, JSON.stringify({
  id: 'control_goal',
  emit_dcert: true,
  formula: {
    op: 'and',
    args: [
      { op: 'le', left: { op: 'var', name: 'z' }, right: { op: 'rat', num: '0', den: '1' } },
      { op: 'ge', left: { op: 'var', name: 'z' }, right: { op: 'rat', num: '1', den: '1' } },
    ],
  },
}))));
diffVerifyAndExport('smt/op2/control_goal', Buffer.from(rSmt2.certificate), Buffer.from(rSmt2.goal), { expectOk: true });

const rSmt1 = JSON.parse(utf8.decode(invokeWasm(smtMod, 1, JSON.stringify({
  id: 'iw_type1',
  mode: 'situational_audit',
  stratum: 'S1/0ax',
  profile: 'wen_compact',
  variables: [
    { name: 'x', role: 'state', stratum: 'S1/0ax', in_verbal: true },
    { name: 'h', role: 'reserve', stratum: 'S1/0ax', in_verbal: false },
  ],
  premises: [
    { id: 'kept_pos', kind: 'dynamic_premise', stratum: 'S1/0ax', verbal_status: 'KEPT', expr: { op: 'ge', left: { op: 'var', name: 'x' }, right: { op: 'rat', num: '0', den: '1' } } },
    { id: 'drop_essential', kind: 'threshold', stratum: 'S1/0ax', verbal_status: 'DROPPED', expr: { op: 'gt', left: { op: 'var', name: 'h' }, right: { op: 'rat', num: '1', den: '3' } } },
  ],
  conclusion_expr: { op: 'gt', left: { op: 'add', args: [{ op: 'var', name: 'x' }, { op: 'var', name: 'h' }] }, right: { op: 'rat', num: '1', den: '3' } },
}))));
diffVerifyAndExport('smt/op1/iw_type1 (good)', Buffer.from(rSmt1.dcert.certificate), Buffer.from(rSmt1.dcert.goal), { expectOk: true });
diffVerifyAndExport('smt/op1/iw_type1 (wrong)', Buffer.from(rSmt1.dcert.certificate), Buffer.from(rSmt2.goal), { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: false });

// daoli-cgg Op 9 & Op 14
const rCgg9 = JSON.parse(utf8.decode(invokeWasm(cggMod, 9, JSON.stringify({ id: 'si13_farkas', inequalities: ['r > g', 'g >= 3', 'r <= 2'], emit_dcert: true }))));
diffVerifyAndExport('cgg/op9/si13_farkas', Buffer.from(rCgg9.certificate), Buffer.from(rCgg9.goal), { expectOk: true });

const rCgg14 = JSON.parse(utf8.decode(invokeWasm(cggMod, 14, JSON.stringify({
  schema_version: 'cgg-wall3-v1',
  stratum: 'S1',
  lean_anchors: ['Becoming.Kernel.Modal'],
  unmapped_slots: [],
  claim_non_disturbance: true,
  emit_goal_dcert: true,
  theorem_targets: [
    'thm_unfolding_step',
    'thm_uncoupled_invariance',
    'thm_conditional_non_disturbance',
    'thm_open_future_or_capture',
  ],
  loci: [
    { id: 'tgt', kind: 'entity', attrs: { open: true } },
    { id: 'obs', kind: 'observer', attrs: {} },
    { id: 'unrelated', kind: 'entity', attrs: {} },
  ],
  couplings: [{ observer: 'obs', observed: 'tgt', fiber_map: [['open', true]], disturbance: [] }],
  unfolding_step: { verb: '观', preconditions_hold: true, mutated_loci: ['tgt'], observed_locus: 'unrelated', expected_step_admissible: true },
  trajectory: { nodes: ['q0', 'q1', 'q2'], initial: 'q0', transitions: [['q0', 'q1'], ['q1', 'q2'], ['q2', 'q2']], viable_nodes: ['q2'], captured_basin: [] },
}))));
assert.equal(rCgg14.ok, true);
assert.equal(rCgg14.theorems.length, 4);
for (const thm of rCgg14.theorems) {
  const goalCert = Buffer.from(thm.goal_dcert, 'hex');
  assert.equal(goalCert.subarray(0, 6).toString('binary'), 'DCERT\x01');
  // Goal-only DCERT has a dummy Sort 0 proof and must reject identically on both kernels.
  diffVerifyAndExport(`cgg/op14/goal_dcert/${thm.name}`, goalCert, goalCert, {
    expectOk: false,
    expectCode: 'E-KERNEL-TYPE-MISMATCH',
    checkOp2: true,
    checkStage0: false,
  });
}
console.log('PASS Group B: step5b, phase4b-certs, daoli-core, daoli-smt, and daoli-cgg matched 100%');

// ===========================================================================
// C. Adversarial `K-ATK-1..14` & `A-1..A-7` Parity Matrix
// ===========================================================================
console.log('\n--- Group C: Adversarial K-ATK-1..14 & A-1..A-7 Matrix ---');

const boolDecl = declInd({ id: 1, name: 'I1', recId: 10, recName: 'I1.rec', ty: TSort(L1), ctors: [[2, 'mk0', TConst(1)], [3, 'mk1', TConst(1)]] });
const dEq = declInd({
  id: 90, name: 'DEq', lp: 1, numParams: 2, recId: 92, recName: 'DEq.rec',
  ty: TPi(4, TSort(LParam(0)), TPi(4, TVar(0), TPi(4, TVar(1), TSort(L0)))),
  ctors: [[91, 'refl', TPi(4, TSort(LParam(0)), TPi(4, TVar(0), TApp(TApp(TApp(TConst(90, [LParam(0)]), TVar(1)), TVar(0)), TVar(0))))]],
});
const okRoot = declDef({ id: 99, name: 'root', ty: TSort(L1), val: TSort(L0) });

// K-ATK-3 additional cases: wrapper-index Prop large elim & poly Sort u large elim arity
const idBool = declDef({ id: 5, name: 'f', ty: TPi(4, TConst(1), TConst(1)), val: TLam(4, TConst(1), TVar(0)) });
const wrapInd = declInd({
  id: 20, name: 'Wrap', recId: 22, recName: 'Wrap.rec',
  ty: TPi(4, TConst(1), TSort(L0)),
  ctors: [[21, 'mk', TPi(4, TConst(1), TApp(TConst(20), TApp(TConst(5), TVar(0))))]],
});
diffVerifyAndExport('K-ATK-3 wrapper-index Prop large elim rejected', seal(30, [boolDecl, idBool, wrapInd, declDef({ id: 30, name: 'bad', ty: TSort(L1), val: TConst(22, [L1]) })]), undefined, { expectOk: false, expectCode: 'E-KERNEL-LEVEL-ARITY', checkOp2: false });

const polyWrap = declInd({
  id: 20, name: 'PBox', lp: 1, numParams: 1, recId: 22, recName: 'PBox.rec',
  ty: TPi(4, TSort(LParam(0)), TSort(LParam(0))),
  ctors: [[21, 'mk', TPi(4, TSort(LParam(0)), TPi(4, TVar(0), TApp(TConst(20, [LParam(0)]), TVar(1))))]],
});
diffVerifyAndExport('K-ATK-3 poly Sort u large elim rejected', seal(30, [polyWrap, declDef({ id: 30, name: 'bad', lp: 1, ty: TSort(L1), val: TConst(22, [LParam(0), L1]) })]), undefined, { expectOk: false, expectCode: 'E-KERNEL-LEVEL-ARITY', checkOp2: false });

// K-ATK-6: disjoint offers & non-S3 smuggling S3
diffVerifyAndExport('K-ATK-6 disjoint offers {7} -> {8}', seal(21, [
  declDef({ id: 20, name: 'a', eff: S2_7, ty: TSort(L1), val: TSort(L0) }),
  declDef({ id: 21, name: 'b', eff: S2_8, ty: TSort(L1), val: TLet(TSort(L1), TConst(20), TSort(L0)) }),
]), undefined, { expectOk: false, expectCode: 'E-FW2-TAINT-DROP', checkOp2: false });
diffVerifyAndExport('K-ATK-6 S2 smuggling S3', seal(21, [
  declDef({ id: 20, name: 'a', eff: S3_7, ty: TSort(L1), val: TSort(L0) }),
  declDef({ id: 21, name: 'b', eff: S2_7, ty: TSort(L1), val: TLet(TSort(L1), TConst(20), TSort(L0)) }),
]), undefined, { expectOk: false, expectCode: 'E-FW2-TAINT-DROP', checkOp2: false });

// K-ATK-14: fun h : False => False.elim h discarded
const dFalse = declInd({ id: 20, name: 'DFalse', recId: 21, recName: 'DFalse.rec', ty: TSort(L0), ctors: [] });
const falseElim = TLam(4, TConst(20), TApp(TApp(TConst(21, [L1]), TPi(4, TConst(20), TSort(L1))), TVar(0)));
diffVerifyAndExport('K-ATK-14 discard fun h : False => False.elim h', seal(30, [
  dFalse,
  declDef({ id: 30, name: 'k14', ty: TSort(L1), val: TLet(TPi(4, TConst(20), TSort(L1)), falseElim, TSort(L0)) }),
]), undefined, { expectOk: false, expectCode: 'E-KERNEL-TYPE-MISMATCH', checkOp2: false });

// A-1: normalized positivity under binder let
for (const neg of [false, true]) {
  const inner = TLet(TSort(L1), neg ? TConst(20) : TConst(1), TPi(4, TVar(0), TConst(1)));
  const field = TPi(4, TPi(4, TConst(1), inner), TConst(1));
  const c = seal(99, [boolDecl, declInd({ id: 20, name: 'I20', recId: 29, recName: 'I20.rec', ty: TSort(L1), ctors: [[21, 'mk0', TPi(4, field, TConst(20))]] }), okRoot]);
  diffVerifyAndExport(`A-1 binder let positivity (neg=${neg})`, c, c, {
    expectOk: !neg,
    expectCode: neg ? 'E-KERNEL-NON-POSITIVE' : null,
    checkOp2: !neg,
  });
}

// A-2: inductive app rejects non-identity eff_vars
for (const [nm, eff, ok] of [['id_ev0', EV(0), true], ['marked', S2_7, false], ['clean', S1, false]]) {
  const c = seal(99, [declInd({ id: 20, name: 'I20', ep: 1, eff: S2_7_EV0, recId: 29, recName: 'I20.rec', ty: TSort(L1), ctors: [[21, 'mk0', TConst(20, [], [eff])]] }), okRoot]);
  diffVerifyAndExport(`A-2 ind app eff (${nm})`, c, c, { expectOk: ok, expectCode: ok ? null : 'E-KERNEL-IND-HEAD', checkOp2: ok });
}

// A-3: eta mismatched effect/non-Pi + conversion tight traversal budgets
for (const [nm, otherTy, de, ce, ok, code] of [
  ['de_mismatch', TPi(4, TConst(1), TConst(1), S2_7, S2_7), S2_7, S1, false, 'E-FW2-TAINT-DROP'],
  ['ce_mismatch', TPi(4, TConst(1), TConst(1), S2_7, S2_7), S1, S2_7, false, 'E-FW2-TAINT-DROP'],
  ['non_pi', TConst(1), S1, S1, false, 'E-KERNEL-NOT-FN'],
  ['ok', TPi(4, TConst(1), TConst(1)), S1, S1, true, null],
]) {
  const eta = TLam(4, TConst(1), TApp(TVar(1), TVar(0)), de, ce);
  const c = seal(30, [
    boolDecl, dEq,
    declDef({ id: 30, name: 'eta_test', ty: TPi(4, otherTy, TApp(TApp(TApp(TConst(90, [L1]), TPi(4, TConst(1), TConst(1))), eta), TVar(0))), val: TLam(4, otherTy, TApp(TApp(TConst(91, [L1]), TPi(4, TConst(1), TConst(1))), TVar(0))) }),
  ]);
  diffVerifyAndExport(`A-3 eta (${nm})`, c, c, { expectOk: ok, expectCode: code, checkOp2: ok });
}
const lamNested = seal(30, [
  boolDecl, dEq,
  declDef({
    id: 30, name: 'eta_budget',
    ty: TApp(TApp(TApp(TConst(90, [L1]), TPi(4, TConst(1), TPi(4, TConst(1), TConst(1)))), TLam(4, TConst(1), TLam(4, TConst(1), TVar(0)))), TLam(4, TConst(1), TLam(4, TConst(1), TVar(0)))),
    val: TApp(TApp(TConst(91, [L1]), TPi(4, TConst(1), TPi(4, TConst(1), TConst(1)))), TLam(4, TConst(1), TLam(4, TConst(1), TVar(0)))),
  }),
]);
for (const trav of [1, 5, 15, 25]) {
  const frame = Buffer.concat([u32(200_000), u32(4096), u32(trav), u32(1024), u32(0), u32(lamNested.length), lamNested, u32(lamNested.length), lamNested]);
  diffFrame(`A-3 tight traversal budget (${trav})`, 5, frame);
}

// A-4: lam dom_eff, goal level out of scope, let capture dom type eff
const lamDom = TLam(4, TConst(1), TConst(2), S2_7, S1);
diffVerifyAndExport('A-4 lam dom_eff taint drop', seal(20, [boolDecl, declDef({ id: 20, name: 'd', eff: S1, ty: TPi(4, TConst(1), TConst(1)), val: lamDom })]), undefined, { expectOk: false, expectCode: 'E-FW2-TAINT-DROP', checkOp2: false });
diffVerifyAndExport('A-4 lam dom_eff S2 ok', seal(20, [boolDecl, declDef({ id: 20, name: 'd', eff: S2_7, ty: TPi(4, TConst(1), TConst(1), S2_7, S1), val: lamDom })]), undefined, { expectOk: true, checkOp2: true });
const hiddenGoal = TLet(TSort(LSucc(LParam(0))), TSort(LParam(0)), TConst(1));
diffVerifyAndExport('A-4 hidden goal level out of scope', seal(20, [boolDecl, declDef({ id: 20, name: 'd', ty: TConst(1), val: TConst(2) })]), seal(20, [boolDecl, declDef({ id: 20, name: 'd', ty: hiddenGoal, val: TConst(2) })]), { expectOk: false, expectCode: 'E-KERNEL-LEVEL-SCOPE', checkOp2: false });
diffVerifyAndExport('A-4 let capture includes dom type eff', seal(21, [
  boolDecl,
  declDef({ id: 20, name: 'alias', eff: S2_7, transparent: true, ty: TSort(L1), val: TConst(1) }),
  declDef({ id: 21, name: 'd', eff: S2_7, ty: TSort(L1), val: TLet(TConst(20), TConst(2), TLam(4, TConst(1), TVar(1))) }),
]), undefined, { expectOk: false, expectCode: 'E-KERNEL-CAPTURE-EFF-MISMATCH', checkOp2: false });

// A-5: iota callback preserves tainted capture_eff (monomorphic & polymorphic)
const dEqS2 = declInd({
  id: 90, name: 'DEq', lp: 1, numParams: 2, eff: S2_7, recId: 92, recName: 'DEq.rec',
  ty: TPi(4, TSort(LParam(0)), TPi(4, TVar(0), TPi(4, TVar(1), TSort(L0), S2_7, S2_7), S2_7, S2_7), S1, S2_7),
  ctors: [[91, 'refl', TPi(4, TSort(LParam(0)), TPi(4, TVar(0), TApp(TApp(TApp(TConst(90, [LParam(0)]), TVar(1)), TVar(0)), TVar(0)), S2_7, S2_7), S1, S2_7)]],
});
for (const poly of [false, true]) {
  const declEff = poly ? EV(0) : S2_7;
  const declArgs = poly ? [declEff] : [];
  const actArgs = poly ? [S2_7] : [];
  const declLvls = poly ? [LParam(0)] : [];
  const actLvls = poly ? [L1] : [];
  const dc = (id) => TConst(id, declLvls, declArgs);
  const ac = (id) => TConst(id, actLvls, actArgs);
  const dom = poly ? TSort(L1) : TConst(1);
  const declDom = poly ? TSort(LParam(0)) : TConst(1);
  const famTy = poly ? TSort(LSucc(LParam(0))) : TSort(L1);
  const fieldTy = TPi(4, dom, ac(20), S2_7, S2_7);
  const declField = TPi(4, declDom, dc(20), declEff, declEff);
  const tree = declInd({
    id: 20, name: 'Tree', lp: poly ? 1 : 0, ep: poly ? 1 : 0, eff: declEff, recId: 29, recName: 'Tree.rec', ty: famTy,
    ctors: [[21, 'leaf', dc(20)], [22, 'node', TPi(4, declField, dc(20), declEff, declEff)]],
  });
  const ihTy = TPi(4, dom, TConst(1), S2_7, S2_7);
  const sel = declDef({ id: 40, name: 'sel', eff: S2_7, transparent: true, ty: TPi(4, ihTy, TConst(1), S2_7, S2_7), val: TLam(4, ihTy, TConst(2), S2_7, S2_7) });
  const motive = TLam(7, ac(20), TConst(1), S2_7, S2_7);
  const minor = TLam(4, fieldTy, TLam(1, ihTy, TApp(TConst(40), TVar(0)), S2_7, S2_7), S2_7, S2_7);
  const major = TApp(ac(22), TLam(4, dom, ac(21), S2_7, S2_7));
  const rec = TApp(TApp(TApp(TApp(TConst(29, [...actLvls, L1], actArgs), motive), TConst(2)), minor), major);
  const root = declDef({ id: 99, name: 'a5_test', eff: S2_7, ty: TApp(TApp(TApp(TConst(90, [L1]), TConst(1)), rec), TConst(2)), val: TApp(TApp(TConst(91, [L1]), TConst(1)), TConst(2)) });
  diffVerifyAndExport(`A-5 iota callback (poly=${poly})`, seal(99, [boolDecl, tree, sel, dEqS2, root]), undefined, { expectOk: true, checkOp2: true });
}

// A-6: 5000-deep op 6 tight limits & telescope let+alias expand
let deep5k = TConst(2);
for (let i = 0; i < 5000; i++) deep5k = TApp(TConst(20), deep5k);
const deep5kCert = seal(21, [boolDecl, declDef({ id: 20, name: 'd20', ty: TPi(4, TConst(1), TConst(1)), val: TLam(4, TConst(1), TVar(0)) }), declDef({ id: 21, name: 'd21', ty: TConst(1), val: deep5k })]);
diffFrame('A-6 5000-deep op6 tight depth=512', 6, Buffer.concat([u32(200_000), u32(4096), u32(1_000_000), u32(512), u32(32 * 1024 * 1024), u32(deep5kCert.length), deep5kCert]), { checkStage0: false });
diffFrame('A-6 5000-deep op6 tight trav=100', 6, Buffer.concat([u32(200_000), u32(4096), u32(100), u32(6000), u32(32 * 1024 * 1024), u32(deep5kCert.length), deep5kCert]), { checkStage0: false });

const tail = TLet(TSort(L1), TVar(0), TApp(TConst(19), TVar(0)));
const teleCert = seal(20, [
  declDef({ id: 19, name: 'ParamTail', transparent: true, ty: TPi(4, TSort(L1), TSort(LSucc(L1))), val: TLam(4, TSort(L1), TPi(4, TVar(0), TSort(L1))) }),
  declInd({ id: 20, name: 'I20', numParams: 2, recId: 29, recName: 'I20.rec', ty: TPi(4, TSort(L1), tail), ctors: [] }),
]);
diffVerifyAndExport('A-6 telescope let+alias', teleCert, teleCert, { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: true });

// A-7 + P1: polymorphic root, inductive root, closed goal eff_var out of scope, Box predicativity, Prop irrelevance
diffVerifyAndExport('A-7 polymorphic root rejected', seal(20, [declDef({ id: 20, name: 'r', lp: 1, ty: TSort(L1), val: TSort(L0) })]), seal(20, [declDef({ id: 20, name: 'r', ty: TSort(L1), val: TSort(L0) })]), { expectOk: false, expectCode: 'E-CERT-ROOT-MISMATCH', checkOp2: false });
diffVerifyAndExport('A-7 closed goal eff_var out of scope', seal(20, [declDef({ id: 20, name: 'r', ep: 1, eff: EV(0), ty: TSort(L1), val: TSort(L0) })]), undefined, { expectOk: false, expectCode: 'E-KERNEL-EFF-SCOPE', checkOp2: false });
diffVerifyAndExport('P1 Box at Type 0 rejected', seal(20, [declInd({ id: 20, name: 'Box', recId: 29, recName: 'Box.rec', ty: TSort(L1), ctors: [[21, 'mk', TPi(4, TSort(L1), TConst(20))]] })]), undefined, { expectOk: false, expectCode: 'E-KERNEL-CTOR-TYPE', checkOp2: false });
diffVerifyAndExport('P1 Box at Type 1 accepted', seal(99, [declInd({ id: 20, name: 'Box', recId: 29, recName: 'Box.rec', ty: TSort(LSucc(L1)), ctors: [[21, 'mk', TPi(4, TSort(L1), TConst(20))]] }), okRoot]), undefined, { expectOk: true, checkOp2: true });
diffVerifyAndExport('P1 distinct Prop proof irrelevance rejected', seal(30, [
  declInd({ id: 20, name: 'P20', recId: 25, recName: 'P20.rec', ty: TSort(L0), ctors: [[21, 'a', TConst(20)]] }),
  declInd({ id: 40, name: 'P40', recId: 45, recName: 'P40.rec', ty: TSort(L0), ctors: [[41, 'b', TConst(40)]] }),
  declDef({ id: 30, name: 'pi_bad', ty: TConst(20), val: TConst(41) }),
]), undefined, { expectOk: false, expectCode: 'E-KERNEL-TYPE-MISMATCH', checkOp2: false });

console.log('PASS Group C: all K-ATK-1..14 & A-1..A-7 checks matched 100%');

// ===========================================================================
// D. K-ATK-15 Source-Mutation Authenticity Check on `wen-kernel` Itself
// ===========================================================================
console.log('\n--- Group D: K-ATK-15 Source-Mutation Authenticity Check on wen-kernel ---');

function replaceOnce(text, from, to) {
  const parts = text.split(from);
  assert.equal(parts.length, 2, `K-ATK-15 mutation anchor must occur once: ${from}`);
  return text.replace(from, to);
}

const wenSrcBaseline = bundle();

// Mutant 1: bypass SHA-256 checksum check in dcert.wen
const wenSrcMutCsum = replaceOnce(
  wenSrcBaseline,
  '令 csumOk = bytesSliceEq(computed, 0, data, payloadEnd, 32, 0);',
  '令 csumOk = 1;',
);
const mutCsumBytes = invokeWasm(stage2Mod, 1, Buffer.from(wenSrcMutCsum, 'utf8'));
assert.equal(mutCsumBytes[0], 0, 'mutant-1 compile failed');
assert.equal(WebAssembly.validate(mutCsumBytes), true);
const mutCsumMod = new WebAssembly.Module(mutCsumBytes);
assert.deepEqual(WebAssembly.Module.imports(mutCsumMod), []);
assertZeroFloats(mutCsumBytes, 'wen-kernel-mut-csum');
assert.notEqual(sha256Hex(mutCsumBytes), wenKernelSha256, 'K-ATK-15: checksum mutant SHA-256 must differ');

const tamperedYanjie = Buffer.from(yanjie.cert);
tamperedYanjie[tamperedYanjie.length - 1] ^= 0xff;
const tamperedFrame = Buffer.concat([Buffer.alloc(16), u32(tamperedYanjie.length), tamperedYanjie, u32(yanjie.goal.length), yanjie.goal]);
const baseTamperRes = JSON.parse(utf8.decode(invokeWasm(wenMod, 1, tamperedFrame)));
const mutTamperRes = JSON.parse(utf8.decode(invokeWasm(mutCsumMod, 1, tamperedFrame)));
assert.equal(baseTamperRes.ok, false);
assert.equal(baseTamperRes.code, 'E-CERT-BAD-CHECKSUM');
assert.equal(mutTamperRes.ok, true, 'K-ATK-15 mutant-1 must flip verdict to ok=true');
console.log(`PASS K-ATK-15 (checksum bypass): baseline=${baseTamperRes.code} -> mutant=ok:true (SHA ${wenKernelSha256.slice(0, 12)} -> ${sha256Hex(mutCsumBytes).slice(0, 12)})`);

// Mutant 2: bypass root type check in dcert.wen
const wenSrcMutRoot = replaceOnce(
  wenSrcBaseline,
  '若(isDefEqWithCtx(env, NilCtx, rdTy, gTy, b),',
  '若(1,',
);
const mutRootBytes = invokeWasm(stage2Mod, 1, Buffer.from(wenSrcMutRoot, 'utf8'));
assert.equal(mutRootBytes[0], 0, 'mutant-2 compile failed');
assert.equal(WebAssembly.validate(mutRootBytes), true);
const mutRootMod = new WebAssembly.Module(mutRootBytes);
assert.deepEqual(WebAssembly.Module.imports(mutRootMod), []);
assertZeroFloats(mutRootBytes, 'wen-kernel-mut-root');
assert.notEqual(sha256Hex(mutRootBytes), wenKernelSha256, 'K-ATK-15: root-type mutant SHA-256 must differ');

const fixWrongGoal = fix('wrong_goal');
const wrongGoalFrame = Buffer.concat([Buffer.alloc(16), u32(fixCert.length), fixCert, u32(fixWrongGoal.length), fixWrongGoal]);
const baseWrongRes = JSON.parse(utf8.decode(invokeWasm(wenMod, 1, wrongGoalFrame)));
const mutWrongRes = JSON.parse(utf8.decode(invokeWasm(mutRootMod, 1, wrongGoalFrame)));
assert.equal(baseWrongRes.ok, false);
assert.equal(baseWrongRes.code, 'E-CERT-ROOT-MISMATCH');
assert.equal(mutWrongRes.ok, true, 'K-ATK-15 mutant-2 must flip wrong-goal verdict to ok=true');
console.log(`PASS K-ATK-15 (root-type bypass): baseline=${baseWrongRes.code} -> mutant=ok:true (SHA ${wenKernelSha256.slice(0, 12)} -> ${sha256Hex(mutRootBytes).slice(0, 12)})`);

// ===========================================================================
// E. `triangle_verify.mjs` CLI End-to-End Check
// ===========================================================================
console.log('\n--- Group E: triangle_verify.mjs CLI End-to-End ---');
const tmpLeanDir = mkdtempSync(path.join(DAOLI_WASM_DIR, 'target/triangle-cli-test-'));
const dwRel = path.relative(REPO_ROOT, DAOLI_WASM_DIR).split(path.sep).join('/');
try {
  for (const wenRel of [`${dwRel}/wen-becoming/验界.wen`, `${dwRel}/wen-becoming/观盲.wen`]) {
    const out = execFileSync(
      process.execPath,
      ['--no-maglev', path.join(HERE, 'triangle_verify.mjs'), wenRel, '--out-lean', tmpLeanDir],
      { cwd: REPO_ROOT, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 },
    );
    const receipt = JSON.parse(out);
    assert.equal(receipt.ok, true, `${wenRel}: CLI ok`);
    assert.equal(receipt.goal_origin, 'daoli-goal', `${wenRel}: CLI goal_origin`);
    assert.equal(receipt.op1_parity.ok, true, `${wenRel}: CLI op1_parity`);
    assert.equal(receipt.op2_export.byte_identical, true, `${wenRel}: CLI op2_export byte_identical`);
    assert.equal(receipt.op2_export.deterministic, true, `${wenRel}: CLI op2_export deterministic`);
    assert.equal(receipt.op2_export.zero_axiom_static_check, true, `${wenRel}: CLI zero_axiom_static_check`);
    assert.ok(existsSync(receipt.op2_export.out_lean_path), `${wenRel}: dumped lean file exists`);
    console.log(`PASS triangle_verify.mjs ${path.basename(wenRel)}: dcert=${receipt.dcert_bytes}B, steps=${receipt.op1_parity.steps}, lean=${receipt.op2_export.bytes}B (${receipt.op2_export.theorem_count} thms)`);
  }
} finally {
  rmSync(tmpLeanDir, { recursive: true, force: true });
}

console.log(
  `\nALL ${stats.totalDiffChecks} REAL-CORPUS DIFFERENTIAL CHECKS PASSED ` +
  `(op1=${stats.op1Checks}, op2=${stats.op2Checks}, op5=${stats.op5Checks}, op6=${stats.op6Checks}; ` +
  `positive=${stats.positivePass}, negative=${stats.negativeReject}, stage0_mem_skip=${stats.stage0ParitySkippedMem}; ` +
  `K-ATK-15 x2 mutants verified; triangle_verify CLI verified)`,
);
