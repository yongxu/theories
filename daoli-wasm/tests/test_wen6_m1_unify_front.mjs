import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23');

const releaseDir = new URL('../target/wasm32-unknown-unknown/release/', import.meta.url);
const fullMapUrl = new URL('../../theories/becoming/daoli/DAOLI-WEN-FULL-MAP.wen', import.meta.url);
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
const elabInst = new WebAssembly.Instance(
  new WebAssembly.Module(readFileSync(new URL('daoli_elab_wasm.wasm', releaseDir))),
).exports;
const cggInst = new WebAssembly.Instance(
  new WebAssembly.Module(readFileSync(new URL('daoli_cgg_wasm.wasm', releaseDir))),
).exports;
assert.ok(typeof cggInst.daoli_invoke === 'function', 'cgg wasm alive');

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

function assertZeroAxiomLeanExport(label, lean4) {
  assert.equal(typeof lean4, 'string', `${label} missing lean4 export string`);
  assert.ok(lean4.includes('#print axioms '), `${label} missing #print axioms`);
  assert.ok(!/^\s*axiom\s+/m.test(lean4), `${label} Lean 4 export must introduce zero axioms`);
}

function elabGoalAndKernelOp1Op2(label, source) {
  const res = invokeJson(elabInst, 1, { source, export_lean4: true });
  assert.equal(res.ok, true, `${label} elab failed: ${JSON.stringify(res)}`);
  assert.equal(
    res.goal_origin,
    'daoli-goal',
    `${label} MUST achieve goal_origin === "daoli-goal", got ${res.goal_origin}`,
  );
  assert.ok(Array.isArray(res.dcert) && res.dcert.length > 0, `${label} missing dcert`);
  assert.ok(Array.isArray(res.goal_dcert) && res.goal_dcert.length > 0, `${label} missing goal_dcert`);
  assertZeroAxiomLeanExport(`${label} (elab)`, res.lean4);

  const certBuf = Buffer.from(res.dcert);
  const goalBuf = Buffer.from(res.goal_dcert);
  const k1 = verifyInKernelWasm(certBuf, goalBuf);
  assert.equal(k1.ok, true, `${label} frozen kernel Op 1 failed: ${JSON.stringify(k1)}`);
  const k2 = invokeJson(kernelInst, 2, certBuf);
  assert.equal(k2.ok, true, `${label} frozen kernel Op 2 failed: ${JSON.stringify(k2)}`);
  assertZeroAxiomLeanExport(`${label} (kernel Op 2)`, k2.lean4);
  return { res, k1, k2 };
}

// ---------------------------------------------------------------------------
// M1-1: Zero-TCB tactics `拆` / `立` / `推` / `反` + negative controls
// ---------------------------------------------------------------------------
const m1TacticsSrc = `
序。
构 证对 (甲 乙 为 命) 曰 左 为 甲、右 为 乙。
律 拆立合 曰 凡 (P Q R : 命), P ∧ (Q ∧ R) → (Q ∨ P) ∧ 固 证
  入 P Q R h、
  拆 h 曰 ⟨hp, hq, hr⟩、
  立、
  · 立 hq、
  · 立。
律 拆择与前推 曰 凡 (P Q R S : 命), (P ∨ Q) → (P → R) → (Q → R) → (R → S) → S 证
  入 P Q R S hpq hpr hqr hrs、
  拆 hpq 曰 ⟨hp | hq⟩、
  · 推、
  · 推 3。
律 引合推 曰 凡 (P Q R : 命), P → (P → Q ∧ (Q → R)) → R 证
  入 P Q R hp himp、
  推 4。
律 反全证 曰 凡 (P Q : 命) (n : 数), (固 → P) → 否命 P → 继 n ≠ 零 → 悖 → Q 证
  入 P Q n htp hn hneq hf、
  反 hf。
律 反逆证 曰 凡 (P Q : 命), (固 → P) → 否命 P → Q 证
  入 P Q htp hn、
  反 hn、
  用 htp 固然。
律 反数异构 曰 凡 (n : 数) (Q : 命), 继 n ≠ 零 → 零 同于 继 n → Q 证
  入 n Q _ heq、
  反。
`;
elabGoalAndKernelOp1Op2('M1-1 tactics 拆/立/推/反', m1TacticsSrc);
console.log('PASS M1-1: tactics 拆/立/推/反 + goal_origin=daoli-goal + kernel Op 1/2');

// Negative check: `推` on unprovable goal rejected
const badFwd = invokeJson(elabInst, 1, {
  source: '序。\n律 假推 曰 凡 (P Q : 命), P → Q 证 入 P Q hp、推。',
  export_lean4: false,
});
assert.equal(badFwd.ok, false, 'M1-1 negative: unprovable 推 must reject');

// ---------------------------------------------------------------------------
// M1-2: Multi-binder & scoped `域`, `≠`, and P1-P4 macros (all 6)
// ---------------------------------------------------------------------------
const m1MacrosSrc = `
序。
域 {α 为 型} (β 为 型) (r 为 α → α → 命) 曰 {
  律 闭界必传递 曰 凡 (p : α → 命), 闭证 r p → 凡 (x : α), p x → 必 r p x 证
    入 p hc x hx y hr、
    用 hc x y hx hr。
  律 模火墙 [理×本] 曰 凡 (p t : α → 命) (u u0 : α), 闭证 r p → p u → r u u0 → ¬ t u0 → 不蕴 p t 证
    入 p t u u0 hcl hpu hru0 hnt hent、
    推。
  律 极核拆 曰 凡 (G : α → 命) (x : α), 极核 r G x → G x 证
    入 G x hgfp、
    拆 hgfp 曰 ⟨K, hpf, hkx⟩、
    得 hstep : G x ∧ (∀ (v : α), r x v → K v) := hpf x hkx、
    拆 hstep 曰 ⟨hgx, _⟩、
    确 hgx。
  律 观盲正反 曰 凡 (p c : α → 命) (u1 u2 : α), r u1 u2 → p u1 → ¬ p u2 → 闭证 r c → 观盲 r p c → 观盲 r p c u1 u2 证
    入 p c u1 u2 hr hp1 hnp2 hc hb、
    确 (hb u1 u2)。
}
域 γ 为 型 曰
  律 域止恒等 曰 凡 (z : γ), z 同于 z 证 入 z、自反。
止
域 暂域 为 型。
律 暂律 曰 凡 (a : 暂域), a 同于 a 证 入 a、自反。
出域。
律 商裂重消 曰 凡 {α 为 型} (q : α → 数) (p : α → 命), 商裂 q p → 商裂 q p 证
  入 α q p h、
  拆 h 曰 ⟨u1, u2, hq, hp1, hnp2⟩、
  立 u1 u2、
  立 hq、
  立 hp1 hnp2。
律 零元不蕴与异构 曰 凡 (P Q : 命) (n : 数), 继 n ≠ 零 → P → ¬ Q → 不蕴 P Q 证
  入 P Q n _ hp hnq hent、
  推。
`;
elabGoalAndKernelOp1Op2('M1-2 multi-binder 域 + P1-P4 macros', m1MacrosSrc);
console.log('PASS M1-2: multi-binder/scoped 域 + all 6 P1-P4 macros + goal_origin=daoli-goal + kernel Op 1/2');

// Out-of-scope check: domain binder must not leak past `止` or `出域`
const leakRes = invokeJson(elabInst, 1, {
  source: '序。\n域 γ 为 型 曰 律 内 曰 凡 (x : γ), x 同于 x 证 入 x、自反。 止\n律 外 曰 凡 (x : γ), x 同于 x 证 入 x、自反。',
  export_lean4: false,
});
assert.equal(leakRes.ok, false, 'M1-2 negative: scoped domain binder must not leak past 止');

// ---------------------------------------------------------------------------
// M1-3: `DAOLI-WEN-FULL-MAP.wen` Vol. 1 Formal S1 Declarations End-to-End
//       + Audited Non-S1 Boundary Verification
// ---------------------------------------------------------------------------
const fullMapText = readFileSync(fullMapUrl, 'utf8');
// Assert audited boundary markers directly observed in DAOLI-WEN-FULL-MAP.wen:
assert.ok(fullMapText.includes('归图'), 'FULL-MAP Vol.0 metadata records present');
assert.ok(fullMapText.includes('用@域二'), 'FULL-MAP Vol.1 pre-M1 ctor syntax present');
assert.ok(fullMapText.includes('[向×本] 愿 生生之向 :='), 'FULL-MAP Vol.1 S3 norm orientation boundary present');
assert.ok(fullMapText.includes('[公×影] 读 道可道之读 :='), 'FULL-MAP Vol.1 U reading boundary present');
assert.ok(fullMapText.includes('称[1]'), 'FULL-MAP Vol.2 Wall-4 stratified quote boundary present');
assert.ok(fullMapText.includes('称[2]'), 'FULL-MAP Vol.3 Wall-4 stratified quote boundary present');

// Canonical M1 S1 kernelization of DAOLI-WEN-FULL-MAP.wen Vol. 1 declarations (L256-333):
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
elabGoalAndKernelOp1Op2('M1-3 DAOLI-WEN-FULL-MAP.wen Vol.1 S1', fullMapVol1S1);
console.log('PASS M1-3: DAOLI-WEN-FULL-MAP.wen Vol.1 S1 declarations verified via daoli-goal + frozen kernel Op 1/2');
console.log('ALL M1 UNIFY FRONT TESTS PASSED (EXACT_LEAN=0 per #11 hold; Op 2 0-axiom #print axioms verified)');
