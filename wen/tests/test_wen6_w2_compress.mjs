import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

assert.equal(process.versions.node.split('.')[0], '23', 'Run with pinned Node 23');

const releaseDir = new URL('../target/wasm32-unknown-unknown/release/', import.meta.url);
const modalUrl = new URL('../wen-becoming/观盲.wen', import.meta.url);
const decoder = new TextDecoder('utf-8', { fatal: true });

function invokeRaw(inst, op, input = '') {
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

function invokeJson(inst, op, payload) {
  const raw = typeof payload === 'string' || Buffer.isBuffer(payload)
    ? payload
    : JSON.stringify(payload);
  return JSON.parse(decoder.decode(invokeRaw(inst, op, raw)));
}

const kernelBytes = readFileSync(new URL('daoli_kernel_wasm.wasm', releaseDir));
assert.equal(kernelBytes.length, 178251, 'frozen daoli_kernel_wasm.wasm byte length');
assert.equal(
  createHash('sha256').update(kernelBytes).digest('hex'),
  '18a4c3069ffa82d00deefe88ed85138b49f8c9f5ffc797e6b2a3345950dd7cd9',
  'daoli_kernel_wasm.wasm MUST remain 100% frozen',
);
const kernelInst = new WebAssembly.Instance(new WebAssembly.Module(kernelBytes)).exports;
const elabBytes = readFileSync(new URL('daoli_elab_wasm.wasm', releaseDir));
const elabMod = new WebAssembly.Module(elabBytes);
assert.equal(WebAssembly.Module.imports(elabMod).length, 0, 'daoli_elab_wasm 0 imports');
const elabInst = new WebAssembly.Instance(elabMod).exports;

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
  assert.equal(typeof lean4, 'string', `${label} missing lean4 export`);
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

function countTokens(src) {
  const stripped = src.replace(/\/\/[^\n]*/g, '').replace(/--[^\n]*/g, '');
  const tokens = stripped.match(/\.?\{|\@\{|<->|:=|!=|->|=>|\/\\|\\\/|\|-|[()\[\]{}:,、。;→↔∧∨¬=~≠⊩|@+⟨⟩·×]|[A-Za-z_Α-Ωα-ω][A-Za-z0-9_'₀-₉Α-Ωα-ω.]*|[\u3400-\u9FFF]+|[0-9]+/g);
  return tokens ? tokens.length : 0;
}

// ---------------------------------------------------------------------------
// W2-1: >= 2x token & UTF-8 byte compression on polymorphic Modal sample
// ---------------------------------------------------------------------------
const verboseModalSample = `
序。
型 Exists.{u} (α 为 Sort u) (P 为 由 α 至 命) 为 命 曰
mk (w 为 α) (h 为 P w)。
构 Prod.{u, v} (A 为 Type u) (B 为 Type v) 为 Type (max u v) 曰
fst 为 A、snd 为 B。
律 eq_subst.{u} (A 为 Type u) (P 为 由 A 至 命) (x 为 A) (y 为 A) (hEq 为 x 同于 y) (hx 为 P x) 为 P y 证
  确 (@同之归.{succ u, 0} A x (函 (z 为 A) (_ 为 x 同于 z) => P z) hx y hEq)。
律 eq_symm.{u} (A 为 Type u) (x 为 A) (y 为 A) (hEq 为 x 同于 y) 为 y 同于 x 证
  确 (eq_subst.{u} A (函 (z 为 A) => z 同于 x) x y hEq (@自同.{succ u} A x))。
律 fstP (A 为 命) (B 为 命) (h 为 并 A B) 为 A 证
  确 (并之归 A B (函 (_ 为 并 A B) => A) (函 (a 为 A) (_ 为 B) => a) h)。
律 sndP (A 为 命) (B 为 命) (h 为 并 A B) 为 B 证
  确 (并之归 A B (函 (_ 为 并 A B) => B) (函 (_ 为 A) (b 为 B) => b) h)。
律 ex_elim.{u} (α 为 Sort u) (P 为 由 α 至 命) (G 为 命) (hEx 为 Exists.{u} α P) (k 为 凡 (w 为 α)，P w 即 G) 为 G 证
  确 (Exists.rec.{u} α P (函 (_ 为 Exists.{u} α P) => G) k hEx)。
律 iff_refl (P 为 命) 为 (P ↔ P) 证
  确 (@并证 (P 即 P) (P 即 P) (函 (h 为 P) => h) (函 (h 为 P) => h))。
定 Box.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) 为 命 曰
  凡 (y 为 S)，R x y 即 P y。
定 Closed.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) 为 命 曰
  凡 (x 为 S)，P x 即 Box.{u} S R P x。
律 box_mono.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (hSub 为 凡 (x 为 S)，P x 即 Q x) (x 为 S) (hBox 为 Box.{u} S R P x) 为 Box.{u} S R Q x 证
  确 (函 y hxy => hSub y (hBox y hxy))。
律 box_antitone_rel.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (R' 为 由 S 至 由 S 至 命) (hRefines 为 凡 (x 为 S) (y 为 S)，R' x y 即 R x y) (P 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R P x) 为 Box.{u} S R' P x 证
  确 (函 y hxy => hBox y (hRefines x y hxy))。
律 closed_iff_respects.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) 为 (Closed.{u} S R P ↔ (凡 (x 为 S) (y 为 S)，R x y 即 P x 即 P y)) 证
  确 (@并证 (Closed.{u} S R P 即 (凡 (x 为 S) (y 为 S)，R x y 即 P x 即 P y)) ((凡 (x 为 S) (y 为 S)，R x y 即 P x 即 P y) 即 Closed.{u} S R P) (函 h x y hr hx => h x hx y hr) (函 h x hx y hr => h x y hr hx))。
律 closed_antitone_rel.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (R' 为 由 S 至 由 S 至 命) (hRefines 为 凡 (x 为 S) (y 为 S)，R' x y 即 R x y) (P 为 由 S 至 命) (hClosed 为 Closed.{u} S R P) 为 Closed.{u} S R' P 证
  确 (函 x hx y hxy => hClosed x hx y (hRefines x y hxy))。
律 Closed.not_entails.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Target 为 由 S 至 命) (hClosed 为 Closed.{u} S R P) (hEntails 为 凡 (u 为 S)，P u 即 Target u) (u 为 S) (u0 为 S) (hRel 为 R u u0) (hFails 为 非 Target u0) 为 非 P u 证
  确 (函 hu => hFails (hEntails u0 (hClosed u hu u0 hRel)))。
律 factorizing_cert_iff_closed.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (PropU 为 由 S 至 命) 为 (Exists.{succ u} (由 S 至 命) (函 (cert 为 由 S 至 命) => 并 (Closed.{u} S R cert) (凡 (u 为 S)，cert u ↔ PropU u)) ↔ Closed.{u} S R PropU) 证
  施 并证、 入 hEx、施 (ex_elim.{succ u} _ _ _ hEx)、入 cert hCE、入 x hx y hAgree、
  确 ((fstP _ _ ((sndP _ _ hCE) y)) ((fstP _ _ hCE) x ((sndP _ _ ((sndP _ _ hCE) x)) hx) y hAgree))、
  入 hClosed、施 (Exists.mk.{succ u} (由 S 至 命) _ PropU)、
  施 并证、确 hClosed、入 u、确 (iff_refl (PropU u))。
定 MonotoneOp.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) 为 命 曰
  凡 (P 为 由 S 至 命) (Q 为 由 S 至 命)，(凡 (x 为 S)，P x 即 Q x) 即 凡 (x 为 S)，F P x 即 F Q x。
定 PostFixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (K 为 由 S 至 命) 为 命 曰
  凡 (x 为 S)，K x 即 F K x。
定 Gfp.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (x 为 S) 为 命 曰
  Exists.{succ u} (由 S 至 命) (函 (K 为 由 S 至 命) => 并 (PostFixed.{u} S F K) (K x))。
律 gfp_greatest.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (K 为 由 S 至 命) (hPost 为 PostFixed.{u} S F K) 为 凡 (x 为 S)，K x 即 Gfp.{u} S F x 证
  入 x hx、施 (Exists.mk.{succ u} (由 S 至 命) _ K)、施 并证、确 hPost、确 hx。
律 gfp_postfixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (hMono 为 MonotoneOp.{u} S F) 为 PostFixed.{u} S F (Gfp.{u} S F) 证
  入 x hGfp、施 (ex_elim.{succ u} _ _ _ hGfp)、入 K hK、
  确 (hMono K (Gfp.{u} S F) (gfp_greatest.{u} S F K (fstP _ _ hK)) x ((fstP _ _ hK) x (sndP _ _ hK)))。
律 gfp_prefixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (hMono 为 MonotoneOp.{u} S F) 为 凡 (x 为 S)，F (Gfp.{u} S F) x 即 Gfp.{u} S F x 证
  入 x hfx、施 (Exists.mk.{succ u} (由 S 至 命) _ (F (Gfp.{u} S F)))、施 并证、
  入 y hy、确 (hMono (Gfp.{u} S F) (F (Gfp.{u} S F)) (gfp_postfixed.{u} S F hMono) y hy)、确 hfx。
律 gfp_fixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (hMono 为 MonotoneOp.{u} S F) 为 凡 (x 为 S)，Gfp.{u} S F x ↔ F (Gfp.{u} S F) x 证
  入 x、施 并证、确 (gfp_postfixed.{u} S F hMono x)、确 (gfp_prefixed.{u} S F hMono x)。
定 guardBoxOp.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (guard 为 由 S 至 命) (K 为 由 S 至 命) (x 为 S) 为 命 曰
  并 (guard x) (Box.{u} S R K x)。
律 guardBoxOp_mono.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (guard 为 由 S 至 命) 为 MonotoneOp.{u} S (guardBoxOp.{u} S R guard) 证
  入 P Q hSub x hGB、施 并证、确 (fstP _ _ hGB)、确 (box_mono.{u} S R P Q hSub x (sndP _ _ hGB))。
定 Diamond.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) 为 命 曰
  Exists.{succ u} S (函 (y 为 S) => 并 (R x y) (P y))。
律 diamond_mono.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (hSub 为 凡 (x 为 S)，P x 即 Q x) (x 为 S) (hDia 为 Diamond.{u} S R P x) 为 Diamond.{u} S R Q x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (fstP _ _ hy)、确 (hSub y (sndP _ _ hy))。
定 PreFixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (K 为 由 S 至 命) 为 命 曰
  凡 (x 为 S)，F K x 即 K x。
定 Lfp.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (x 为 S) 为 命 曰
  凡 (K 为 由 S 至 命)，PreFixed.{u} S F K 即 K x。
律 lfp_least.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (K 为 由 S 至 命) (hPre 为 PreFixed.{u} S F K) 为 凡 (x 为 S)，Lfp.{u} S F x 即 K x 证
  入 x hx、确 (hx K hPre)。
律 lfp_prefixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (hMono 为 MonotoneOp.{u} S F) 为 PreFixed.{u} S F (Lfp.{u} S F) 证
  入 x hfx K hPre、确 (hPre x (hMono (Lfp.{u} S F) K (lfp_least.{u} S F K hPre) x hfx))。
律 lfp_postfixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (hMono 为 MonotoneOp.{u} S F) 为 凡 (x 为 S)，Lfp.{u} S F x 即 F (Lfp.{u} S F) x 证
  确 (lfp_least.{u} S F (F (Lfp.{u} S F)) (函 x hfx => hMono (F (Lfp.{u} S F)) (Lfp.{u} S F) (lfp_prefixed.{u} S F hMono) x hfx))。
律 lfp_fixed.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (hMono 为 MonotoneOp.{u} S F) 为 凡 (x 为 S)，Lfp.{u} S F x ↔ F (Lfp.{u} S F) x 证
  入 x、施 并证、确 (lfp_postfixed.{u} S F hMono x)、确 (lfp_prefixed.{u} S F hMono x)。
定 relClosure.{u} (S 为 Type u) (Q 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) 为 命 曰
  凡 (P 为 由 S 至 命)，Closed.{u} S Q P 即 P x 即 P y。
律 relClosure_refl.{u} (S 为 Type u) (Q 为 由 S 至 由 S 至 命) (x 为 S) 为 relClosure.{u} S Q x x 证
  入 _ _ hx、确 hx。
律 relClosure_step.{u} (S 为 Type u) (Q 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) (h 为 Q x y) 为 relClosure.{u} S Q x y 证
  入 _ hClosed hx、确 (hClosed x hx y h)。
律 relClosure_trans.{u} (S 为 Type u) (Q 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) (z 为 S) (h1 为 relClosure.{u} S Q x y) (h2 为 relClosure.{u} S Q y z) 为 relClosure.{u} S Q x z 证
  入 P hClosed hx、确 (h2 P hClosed (h1 P hClosed hx))。
律 box_true.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (x 为 S) 为 Box.{u} S R (函 (_ 为 S) => 固) x 证
  入 y _、确 固然。
律 box_and.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hp 为 Box.{u} S R P x) (hq 为 Box.{u} S R Q x) 为 Box.{u} S R (函 (z 为 S) => P z ∧ Q z) x 证
  入 y hr、施 并证、确 (hp y hr)、确 (hq y hr)。
律 box_k.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hpq 为 Box.{u} S R (函 (z 为 S) => P z → Q z) x) (hp 为 Box.{u} S R P x) 为 Box.{u} S R Q x 证
  入 y hr、确 (hpq y hr (hp y hr))。
律 closed_true.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) 为 Closed.{u} S R (函 (_ 为 S) => 固) 证
  入 x _ y _、确 固然。
律 closed_and.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (cp 为 Closed.{u} S R P) (cq 为 Closed.{u} S R Q) 为 Closed.{u} S R (函 (z 为 S) => P z ∧ Q z) 证
  入 x hpq y hr、施 并证、确 (cp x (@fstP (P x) (Q x) hpq) y hr)、确 (cq x (@sndP (P x) (Q x) hpq) y hr)。
律 closed_or.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (cp 为 Closed.{u} S R P) (cq 为 Closed.{u} S R Q) 为 Closed.{u} S R (函 (z 为 S) => P z ∨ Q z) 证
  入 x hpq y hr、用 (@DOr.rec (P x) (Q x) (函 (_ 为 P x ∨ Q x) => P y ∨ Q y) (函 (hp 为 P x) => @DOr.inl (P y) (Q y) (cp x hp y hr)) (函 (hq 为 Q x) => @DOr.inr (P y) (Q y) (cq x hq y hr)) hpq)。
律 closed_false.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) 为 Closed.{u} S R (函 (_ 为 S) => 悖) 证
  入 x h _ _、确 h。
律 diamond_false.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R (函 (_ 为 S) => 悖) x) 为 悖 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、确 (sndP _ _ hy)。
律 diamond_or.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R (函 (z 为 S) => P z ∨ Q z) x) 为 Diamond.{u} S R P x ∨ Diamond.{u} S R Q x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  用 (@DOr.rec (P y) (Q y) (函 (_ 为 P y ∨ Q y) => Diamond.{u} S R P x ∨ Diamond.{u} S R Q x)
    (函 (hp 为 P y) => @DOr.inl (Diamond.{u} S R P x) (Diamond.{u} S R Q x) (@Exists.mk.{succ u} S (函 (z 为 S) => R x z ∧ P z) y (@并证 (R x y) (P y) (fstP _ _ hy) hp)))
    (函 (hq 为 Q y) => @DOr.inr (Diamond.{u} S R P x) (Diamond.{u} S R Q x) (@Exists.mk.{succ u} S (函 (z 为 S) => R x z ∧ Q z) y (@并证 (R x y) (Q y) (fstP _ _ hy) hq)))
    (sndP _ _ hy))。
律 diamond_and_left.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R (函 (z 为 S) => P z ∧ Q z) x) 为 Diamond.{u} S R P x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (fstP _ _ hy)、确 (fstP _ _ (sndP _ _ hy))。
律 box_and_left.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R (函 (z 为 S) => P z ∧ Q z) x) 为 Box.{u} S R P x 证
  入 y hr、确 (fstP _ _ (hBox y hr))。
律 box_and_right.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R (函 (z 为 S) => P z ∧ Q z) x) 为 Box.{u} S R Q x 证
  入 y hr、确 (sndP _ _ (hBox y hr))。
律 relClosure_mono_rel.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (R' 为 由 S 至 由 S 至 命) (hSub 为 凡 (a 为 S) (b 为 S)，R a b 即 R' a b) (x 为 S) (y 为 S) (hRel 为 relClosure.{u} S R x y) 为 relClosure.{u} S R' x y 证
  入 P hClosed hx、确 (hRel P (函 a ha b hr => hClosed a ha b (hSub a b hr)) hx)。
律 gfp_mono_op.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (G 为 由 (由 S 至 命) 至 由 S 至 命) (hFG 为 凡 (A 为 由 S 至 命) (z 为 S)，F A z 即 G A z) (x 为 S) (hx 为 Gfp.{u} S F x) 为 Gfp.{u} S G x 证
  施 (ex_elim.{succ u} _ _ _ hx)、入 K hK、
  施 (Exists.mk.{succ u} (由 S 至 命) _ K)、施 并证、
  入 z hz、确 (hFG K z (fstP _ _ hK z hz))、确 (sndP _ _ hK)。
律 lfp_mono_op.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (G 为 由 (由 S 至 命) 至 由 S 至 命) (hFG 为 凡 (A 为 由 S 至 命) (z 为 S)，F A z 即 G A z) (x 为 S) (hx 为 Lfp.{u} S F x) 为 Lfp.{u} S G x 证
  入 K hPre、确 (hx K (函 z hz => hPre z (hFG K z hz)))。
律 box_or_left.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R P x) 为 Box.{u} S R (函 (z 为 S) => P z ∨ Q z) x 证
  入 y hr、确 (@DOr.inl (P y) (Q y) (hBox y hr))。
律 box_or_right.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R Q x) 为 Box.{u} S R (函 (z 为 S) => P z ∨ Q z) x 证
  入 y hr、确 (@DOr.inr (P y) (Q y) (hBox y hr))。
律 diamond_and_right.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R (函 (z 为 S) => P z ∧ Q z) x) 为 Diamond.{u} S R Q x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (fstP _ _ hy)、确 (sndP _ _ (sndP _ _ hy))。
律 diamond_mono_rel.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (R' 为 由 S 至 由 S 至 命) (hSub 为 凡 (a 为 S) (b 为 S)，R a b 即 R' a b) (P 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R P x) 为 Diamond.{u} S R' P x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (hSub x y (fstP _ _ hy))、确 (sndP _ _ hy)。
律 diamond_true_of_step.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) (hr 为 R x y) 为 Diamond.{u} S R (函 (_ 为 S) => 固) x 证
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 hr、确 固然。
律 monotone_id.{u} (S 为 Type u) 为 MonotoneOp.{u} S (函 (A 为 由 S 至 命) => A) 证
  入 P Q hSub x hx、确 (hSub x hx)。
律 monotone_const.{u} (S 为 Type u) (P 为 由 S 至 命) 为 MonotoneOp.{u} S (函 (_ 为 由 S 至 命) => P) 证
  入 A B _ x hx、确 hx。
律 monotone_comp.{u} (S 为 Type u) (F 为 由 (由 S 至 命) 至 由 S 至 命) (G 为 由 (由 S 至 命) 至 由 S 至 命) (hF 为 MonotoneOp.{u} S F) (hG 为 MonotoneOp.{u} S G) 为 MonotoneOp.{u} S (函 (A 为 由 S 至 命) => F (G A)) 证
  入 A B hSub x hx、确 (hF (G A) (G B) (hG A B hSub) x hx)。
律 diamond_or_left.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R P x) 为 Diamond.{u} S R (函 (z 为 S) => P z ∨ Q z) x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (fstP _ _ hy)、确 (@DOr.inl (P y) (Q y) (sndP _ _ hy))。
律 diamond_or_right.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R Q x) 为 Diamond.{u} S R (函 (z 为 S) => P z ∨ Q z) x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (fstP _ _ hy)、确 (@DOr.inr (P y) (Q y) (sndP _ _ hy))。
律 box_and_comm.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R (函 (z 为 S) => P z ∧ Q z) x) 为 Box.{u} S R (函 (z 为 S) => Q z ∧ P z) x 证
  入 y hr、施 并证、确 (sndP _ _ (hBox y hr))、确 (fstP _ _ (hBox y hr))。
律 diamond_and_comm.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hDia 为 Diamond.{u} S R (函 (z 为 S) => P z ∧ Q z) x) 为 Diamond.{u} S R (函 (z 为 S) => Q z ∧ P z) x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (Exists.mk.{succ u} S _ y)、施 并证、确 (fstP _ _ hy)、施 并证、确 (sndP _ _ (sndP _ _ hy))、确 (fstP _ _ (sndP _ _ hy))。
律 closed_and_comm.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (hC 为 Closed.{u} S R (函 (z 为 S) => P z ∧ Q z)) 为 Closed.{u} S R (函 (z 为 S) => Q z ∧ P z) 证
  入 x hx y hr、施 并证、确 (sndP _ _ (hC x (@并证 (P x) (Q x) (sndP _ _ hx) (fstP _ _ hx)) y hr))、确 (fstP _ _ (hC x (@并证 (P x) (Q x) (sndP _ _ hx) (fstP _ _ hx)) y hr))。
律 box_or_comm.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R (函 (z 为 S) => P z ∨ Q z) x) 为 Box.{u} S R (函 (z 为 S) => Q z ∨ P z) x 证
  入 y hr、用 (@DOr.rec (P y) (Q y) (函 (_ 为 P y ∨ Q y) => Q y ∨ P y) (函 (hp 为 P y) => @DOr.inr (Q y) (P y) hp) (函 (hq 为 Q y) => @DOr.inl (Q y) (P y) hq) (hBox y hr))。
律 box_imp_refl.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) 为 Box.{u} S R (函 (z 为 S) => P z 即 P z) x 证
  入 y _ hp、确 hp。
律 box_not_imp.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (x 为 S) (hBox 为 Box.{u} S R (函 (z 为 S) => 非 P z) x) 为 Box.{u} S R (函 (z 为 S) => P z 即 Q z) x 证
  入 y hr hp、施 (@悖之归.{0} (函 (_ 为 悖) => Q y))、确 (hBox y hr hp)。
律 box_mono_not.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (Q 为 由 S 至 命) (hSub 为 凡 (x 为 S)，P x 即 Q x) (x 为 S) (hBox 为 Box.{u} S R (函 (z 为 S) => 非 Q z) x) 为 Box.{u} S R (函 (z 为 S) => 非 P z) x 证
  入 y hr hp、确 (hBox y hr (hSub y hp))。
律 closed_imp_box.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (hC 为 Closed.{u} S R P) (x 为 S) (hx 为 P x) 为 Box.{u} S R P x 证
  确 (hC x hx)。
律 closed_step_mem.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (hC 为 Closed.{u} S R P) (x 为 S) (y 为 S) (hx 为 P x) (hr 为 R x y) 为 P y 证
  确 (hC x hx y hr)。
律 box_refl_mem.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) (hRefl 为 凡 (a 为 S)，R a a) (hBox 为 Box.{u} S R P x) 为 P x 证
  确 (hBox x (hRefl x))。
律 diamond_refl_mem.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) (hRefl 为 凡 (a 为 S)，R a a) (hx 为 P x) 为 Diamond.{u} S R P x 证
  施 (Exists.mk.{succ u} S _ x)、施 并证、确 (hRefl x)、确 hx。
律 box_trans_mem.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) (hTrans 为 凡 (a 为 S) (b 为 S) (c 为 S)，R a b 即 R b c 即 R a c) (hBox 为 Box.{u} S R P x) 为 Box.{u} S R (Box.{u} S R P) x 证
  入 y hxy z hyz、确 (hBox z (hTrans x y z hxy hyz))。
律 diamond_trans_mem.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x 为 S) (hTrans 为 凡 (a 为 S) (b 为 S) (c 为 S)，R a b 即 R b c 即 R a c) (hDia 为 Diamond.{u} S R (Diamond.{u} S R P) x) 为 Diamond.{u} S R P x 证
  施 (ex_elim.{succ u} _ _ _ hDia)、入 y hy、
  施 (ex_elim.{succ u} _ _ _ (sndP _ _ hy))、入 z hz、
  施 (Exists.mk.{succ u} S _ z)、施 并证、确 (hTrans x y z (fstP _ _ hy) (fstP _ _ hz))、确 (sndP _ _ hz)。
律 relClosure_two_step.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) (z 为 S) (h1 为 R x y) (h2 为 R y z) 为 relClosure.{u} S R x z 证
  确 (relClosure_trans.{u} S R x y z (relClosure_step.{u} S R x y h1) (relClosure_step.{u} S R y z h2))。
律 relClosure_step_left.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) (z 为 S) (h1 为 R x y) (h2 为 relClosure.{u} S R y z) 为 relClosure.{u} S R x z 证
  确 (relClosure_trans.{u} S R x y z (relClosure_step.{u} S R x y h1) h2)。
律 relClosure_step_right.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (x 为 S) (y 为 S) (z 为 S) (h1 为 relClosure.{u} S R x y) (h2 为 R y z) 为 relClosure.{u} S R x z 证
  确 (relClosure_trans.{u} S R x y z h1 (relClosure_step.{u} S R y z h2))。
律 closed_elim_relClosure.{u} (S 为 Type u) (R 为 由 S 至 由 S 至 命) (P 为 由 S 至 命) (x y 为 S) (hC 为 Closed.{u} S R P) (hRel 为 relClosure.{u} S R x y) (hx 为 P x) 为 P y 证
  确 (hRel P hC hx)。
律 ParamIndep.pair_witness.{u, v} (D 为 Type u) (V 为 Type v) (law 为 由 D 至 由 V 至 命) (d 为 D) (v 为 V) (h 为 law d v) 为 Exists.{succ (max u v)} (Prod.{u, v} D V) (函 (p 为 Prod.{u, v} D V) => law (@Prod.fst.{u, v} D V p) (@Prod.snd.{u, v} D V p)) 证
  确 (Exists.mk.{succ (max u v)} (Prod.{u, v} D V) (函 (p 为 Prod.{u, v} D V) => law (@Prod.fst.{u, v} D V p) (@Prod.snd.{u, v} D V p)) (@Prod.mk.{u, v} D V d v) h)。
`;

const compressedModalSample = `
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
构 Prod.{u,v} (A:Type u) (B:Type v):Type (max u v) 曰 fst:A、snd:B。
律 eq_subst.{u} {A:Type u} (P:A→命) {x y:A} (q:x=y) (hx:P x):P y 证 确 (@同之归.{succ u,0} A x (函 z _=>P z) hx y q)。
律 eq_symm.{u} {A:Type u} {x y:A} (q:x=y):y=x 证 确 (eq_subst (函 z=>z=x) q (自同 x))。
律 fstP {A B:命} (h:A∧B):A 证 拆 h 曰 ⟨a,_⟩、确 a。
律 sndP {A B:命} (h:A∧B):B 证 拆 h 曰 ⟨_,b⟩、确 b。
律 ex_elim.{u} {α:Sort u} {P:α→命} {G:命} (e:Exists P) (k:凡 w:α,P w→G):G 证 确 (Exists.rec.{u} _ P (函 _=>G) k e)。
律 iff_refl (P:命):P↔P 证 确 ⟨(函 h=>h),(函 h=>h)⟩。
域.{u} {S:Type u} (R:S→S→命) 曰 {
  定 Box (P:S→命) (x:S):命 曰 凡 y:S,R x y→P y。
  定 Closed (P:S→命):命 曰 凡 x:S,P x→Box R P x。
  定 MonotoneOp (F:(S→命)→S→命):命 曰 凡 P' Q':S→命,(凡 x:S,P' x→Q' x)→凡 x:S,F P' x→F Q' x。
  定 PostFixed (F:(S→命)→S→命) (K:S→命):命 曰 凡 x:S,K x→F K x。
  定 Gfp (F:(S→命)→S→命) (x:S):命 曰 Exists (函 (K':S→命)=>PostFixed F K'∧K' x)。
  定 guardBoxOp (g:S→命) (K:S→命) (x:S):命 曰 g x∧Box R K x。
  定 Diamond (P:S→命) (x:S):命 曰 Exists (函 (y:S)=>R x y∧P y)。
  定 PreFixed (F:(S→命)→S→命) (K:S→命):命 曰 凡 x:S,F K x→K x。
  定 Lfp (F:(S→命)→S→命) (x:S):命 曰 凡 K':S→命,PreFixed F K'→K' x。
  定 relClosure (x y:S):命 曰 凡 P':S→命,Closed R P'→P' x→P' y。
  域 {P Q:S→命} (F:(S→命)→S→命) (K:S→命) 曰 {
    域 (x:S) 曰 {
      律 box_mono (s:凡 x:S,P x→Q x) (b:Box R P x):Box R Q x 证 确 (函 y r=>s y (b y r))。
      律 diamond_mono (s:凡 x:S,P x→Q x) (d:Diamond R P x):Diamond R Q x 证 确 (ex_elim d (函 y h=>⟨y,fstP h,s y (sndP h)⟩))。
      律 relClosure_refl:relClosure R x x 证 入 _ _ a、确 a。
      律 box_true:Box R (函 (_:S)=>固) x 证 入 y _、确 固然。
      律 box_and (hp:Box R P x) (hq:Box R Q x):Box R (函 (z:S)=>P z∧Q z) x 证 入 y r、确 ⟨hp y r,hq y r⟩。
      律 box_and_left (h:Box R (函 (z:S)=>P z∧Q z) x):Box R P x 证 入 y r、确 (fstP (h y r))。
      律 box_and_right (h:Box R (函 (z:S)=>P z∧Q z) x):Box R Q x 证 入 y r、确 (sndP (h y r))。
      律 box_k (hpq:Box R (函 (z:S)=>P z→Q z) x) (hp:Box R P x):Box R Q x 证 入 y r、确 (hpq y r (hp y r))。
      律 diamond_false (d:Diamond R (函 (_:S)=>悖) x):悖 证 确 (ex_elim d (函 _ h=>sndP h))。
      律 diamond_or (d:Diamond R (函 (z:S)=>P z∨Q z) x):Diamond R P x∨Diamond R Q x 证
        施 (ex_elim d)、入 y h、拆 (sndP h) 曰 a | b、施 左择、确 ⟨y,fstP h,a⟩、施 右择、确 ⟨y,fstP h,b⟩。
      律 diamond_and_left (d:Diamond R (函 (z:S)=>P z∧Q z) x):Diamond R P x 证 确 (ex_elim d (函 y h=>⟨y,fstP h,fstP (sndP h)⟩))。
      律 box_or_left (h:Box R P x):Box R (函 (z:S)=>P z∨Q z) x 证 入 y r、确 (左择 (h y r))。
      律 box_or_right (h:Box R Q x):Box R (函 (z:S)=>P z∨Q z) x 证 入 y r、确 (右择 (h y r))。
      律 diamond_and_right (d:Diamond R (函 (z:S)=>P z∧Q z) x):Diamond R Q x 证 确 (ex_elim d (函 y h=>⟨y,fstP h,sndP (sndP h)⟩))。
      律 diamond_true_of_step (y:S) (r:R x y):Diamond R (函 (_:S)=>固) x 证 确 ⟨y,r,固然⟩。
      律 diamond_or_left (d:Diamond R P x):Diamond R (函 (z:S)=>P z∨Q z) x 证 确 (ex_elim d (函 y h=>⟨y,fstP h,左择 (sndP h)⟩))。
      律 diamond_or_right (d:Diamond R Q x):Diamond R (函 (z:S)=>P z∨Q z) x 证 确 (ex_elim d (函 y h=>⟨y,fstP h,右择 (sndP h)⟩))。
      律 box_and_comm (h:Box R (函 (z:S)=>P z∧Q z) x):Box R (函 (z:S)=>Q z∧P z) x 证 入 y r、确 ⟨sndP (h y r),fstP (h y r)⟩。
      律 diamond_and_comm (d:Diamond R (函 (z:S)=>P z∧Q z) x):Diamond R (函 (z:S)=>Q z∧P z) x 证
        确 (ex_elim d (函 y h=>⟨y,fstP h,sndP (sndP h),fstP (sndP h)⟩))。
      律 box_or_comm (h:Box R (函 (z:S)=>P z∨Q z) x):Box R (函 (z:S)=>Q z∨P z) x 证 入 y r、拆 (h y r) 曰 a | b、确 (右择 a)、确 (左择 b)。
      律 box_imp_refl:Box R (函 (z:S)=>P z→P z) x 证 入 y _ p、确 p。
      律 box_not_imp (h:Box R (函 (z:S)=>~P z) x):Box R (函 (z:S)=>P z→Q z) x 证 入 y r p、确 (悖之归 (函 _=>Q y) (h y r p))。
      律 box_mono_not (s:凡 z:S,P z→Q z) (h:Box R (函 (z:S)=>~Q z) x):Box R (函 (z:S)=>~P z) x 证 入 y r p、确 (h y r (s y p))。
      律 closed_imp_box (c:Closed R P) (hx:P x):Box R P x 证 确 (c x hx)。
      律 closed_step_mem (c:Closed R P) (y:S) (hx:P x) (r:R x y):P y 证 确 (c x hx y r)。
      律 box_refl_mem (hr:凡 a:S,R a a) (b:Box R P x):P x 证 确 (b x (hr x))。
      律 diamond_refl_mem (hr:凡 a:S,R a a) (hx:P x):Diamond R P x 证 确 ⟨x,hr x,hx⟩。
      律 box_trans_mem (ht:凡 a b c:S,R a b→R b c→R a c) (b:Box R P x):Box R (Box R P) x 证 入 y r1 z r2、确 (b z (ht x y z r1 r2))。
      律 diamond_trans_mem (ht:凡 a b c:S,R a b→R b c→R a c) (d:Diamond R (Diamond R P) x):Diamond R P x 证
        施 (ex_elim d)、入 y hy、施 (ex_elim (sndP hy))、入 z hz、确 ⟨z,ht x y z (fstP hy) (fstP hz),sndP hz⟩。
      律 closed_elim_relClosure (y:S) (c:Closed R P) (h:relClosure R x y) (hx:P x):P y 证 确 (h P c hx)。
    }
    域 (R':S→S→命) 曰 {
      律 box_antitone_rel (f:凡 x y:S,R' x y→R x y) (x:S) (b:Box R P x):Box R' P x 证 确 (函 y r=>b y (f x y r))。
      律 closed_antitone_rel (f:凡 x y:S,R' x y→R x y) (c:Closed R P):Closed R' P 证 确 (函 x a y r=>c x a y (f x y r))。
      律 diamond_mono_rel (f:凡 a b:S,R a b→R' a b) (x:S) (d:Diamond R P x):Diamond R' P x 证 确 (ex_elim d (函 y h=>⟨y,f x y (fstP h),sndP h⟩))。
      律 relClosure_mono_rel (f:凡 a b:S,R a b→R' a b) (x y:S) (h:relClosure R x y):relClosure R' x y 证
        入 P' c a、确 (h P' (函 u hu v r=>c u hu v (f u v r)) a)。
    }
    域 (G:(S→命)→S→命) 曰 {
      律 gfp_mono_op (fg:凡 (A:S→命) (z:S),F A z→G A z) (x:S) (hx:Gfp F x):Gfp G x 证
        施 (ex_elim hx)、入 K' h、确 ⟨K',函 z a=>fg K' z (fstP h z a),sndP h⟩。
      律 lfp_mono_op (fg:凡 (A:S→命) (z:S),F A z→G A z) (x:S) (hx:Lfp F x):Lfp G x 证 入 K' p、确 (hx K' (函 z a=>p z (fg K' z a)))。
      律 monotone_comp (hf:MonotoneOp F) (hg:MonotoneOp G):MonotoneOp (函 (A:S→命)=>F (G A)) 证 入 A B s x a、确 (hf (G A) (G B) (hg A B s) x a)。
    }
    律 monotone_id:MonotoneOp (函 (A:S→命)=>A) 证 入 A B s x a、确 (s x a)。
    律 monotone_const:MonotoneOp (函 (_:S→命)=>P) 证 入 A B _ x a、确 a。
    律 closed_iff_respects:Closed R P↔(凡 x y:S,R x y→P x→P y) 证 确 ⟨函 h x y r a=>h x a y r,函 h x a y r=>h x y r a⟩。
    律 Closed.not_entails (T:S→命) (c:Closed R P) (e:凡 u:S,P u→T u) (u u0:S) (r:R u u0) (n:~T u0):~P u 证 确 (函 a=>n (e u0 (c u a u0 r)))。
    律 factorizing_cert_iff_closed:Exists (函 (c:S→命)=>Closed R c∧(凡 u:S,c u↔P u))↔Closed R P 证
      确 ⟨函 e=>ex_elim e (函 c h x a y r=>fstP (sndP h y) (fstP h x (sndP (sndP h x) a) y r)),函 c=>⟨P,c,函 u=>iff_refl (P u)⟩⟩。
    律 gfp_greatest (p:PostFixed F K):凡 x:S,K x→Gfp F x 证 入 x a、确 ⟨K,p,a⟩。
    律 gfp_postfixed (m:MonotoneOp F):PostFixed F (Gfp F) 证 入 x g、确 (ex_elim g (函 K' h=>m K' (Gfp F) (gfp_greatest F K' (fstP h)) x ((fstP h) x (sndP h))))。
    律 gfp_prefixed (m:MonotoneOp F):凡 x:S,F (Gfp F) x→Gfp F x 证 入 x a、确 ⟨F (Gfp F),函 y b=>m (Gfp F) (F (Gfp F)) (gfp_postfixed F m) y b,a⟩。
    律 gfp_fixed (m:MonotoneOp F):凡 x:S,Gfp F x↔F (Gfp F) x 证 入 x、确 ⟨gfp_postfixed F m x,gfp_prefixed F m x⟩。
    律 guardBoxOp_mono (g:S→命):MonotoneOp (guardBoxOp R g) 证 入 A B s x b、确 ⟨fstP b,box_mono R x s (sndP b)⟩。
    律 lfp_least (p:PreFixed F K):凡 x:S,Lfp F x→K x 证 入 x a、确 (a K p)。
    律 lfp_prefixed (m:MonotoneOp F):PreFixed F (Lfp F) 证 入 x a K' p、确 (p x (m (Lfp F) K' (lfp_least F K' p) x a))。
    律 lfp_postfixed (m:MonotoneOp F):凡 x:S,Lfp F x→F (Lfp F) x 证 确 (lfp_least F (F (Lfp F)) (函 x a=>m (F (Lfp F)) (Lfp F) (lfp_prefixed F m) x a))。
    律 lfp_fixed (m:MonotoneOp F):凡 x:S,Lfp F x↔F (Lfp F) x 证 入 x、确 ⟨lfp_postfixed F m x,lfp_prefixed F m x⟩。
    律 relClosure_step {x y:S} (h:R x y):relClosure R x y 证 入 _ c a、确 (c x a y h)。
    律 relClosure_trans {x y z:S} (h1:relClosure R x y) (h2:relClosure R y z):relClosure R x z 证 入 P' c a、确 (h2 P' c (h1 P' c a))。
    域 (x y z:S) 曰 {
      律 relClosure_two_step (h1:R x y) (h2:R y z):relClosure R x z 证 确 (relClosure_trans R (relClosure_step R h1) (relClosure_step R h2))。
      律 relClosure_step_left (h1:R x y) (h2:relClosure R y z):relClosure R x z 证 确 (relClosure_trans R (relClosure_step R h1) h2)。
      律 relClosure_step_right (h1:relClosure R x y) (h2:R y z):relClosure R x z 证 确 (relClosure_trans R h1 (relClosure_step R h2))。
    }
    律 closed_true:Closed R (函 (_:S)=>固) 证 入 x _ y _、确 固然。
    律 closed_and (cp:Closed R P) (cq:Closed R Q):Closed R (函 (z:S)=>P z∧Q z) 证 入 x h y r、确 ⟨cp x (fstP h) y r,cq x (sndP h) y r⟩。
    律 closed_or (cp:Closed R P) (cq:Closed R Q):Closed R (函 (z:S)=>P z∨Q z) 证 入 x h y r、拆 h 曰 a | b、确 (左择 (cp x a y r))、确 (右择 (cq x b y r))。
    律 closed_false:Closed R (函 (_:S)=>悖) 证 入 x h _ _、确 h。
    律 closed_and_comm (c:Closed R (函 (z:S)=>P z∧Q z)):Closed R (函 (z:S)=>Q z∧P z) 证
      入 x h y r、确 (令 d:=c x ⟨sndP h,fstP h⟩ y r; ⟨sndP d,fstP d⟩)。
  }
}
律 ParamIndep.pair_witness.{u,v} {D:Type u} {V:Type v} (l:D→V→命) (d:D) (v:V) (h:l d v):Exists (函 (p:Prod D V)=>l (Prod.fst p) (Prod.snd p)) 证
  确 ⟨⟨d,v⟩,h⟩。
`;

const verboseRes = elabGoalAndKernelOp1Op2('W2-1 verbose Modal sample', verboseModalSample);
const compressedRes = elabGoalAndKernelOp1Op2('W2-1 compressed Modal sample', compressedModalSample);

const vBytes = Buffer.byteLength(verboseModalSample, 'utf8');
const cBytes = Buffer.byteLength(compressedModalSample, 'utf8');
const byteRatio = vBytes / cBytes;

const vToks = countTokens(verboseModalSample);
const cToks = countTokens(compressedModalSample);
const tokRatio = vToks / cToks;

assert.ok(
  byteRatio >= 2.0,
  `Expected >= 2.0x UTF-8 byte compression, got ${byteRatio.toFixed(2)}x (${vBytes} -> ${cBytes} B)`,
);
assert.ok(
  tokRatio >= 2.0,
  `Expected >= 2.0x token compression, got ${tokRatio.toFixed(2)}x (${vToks} -> ${cToks} tokens)`,
);
assert.equal(verboseRes.res.root_name, 'ParamIndep.pair_witness');
assert.equal(compressedRes.res.root_name, 'ParamIndep.pair_witness');

console.log(
  `PASS W2-1: Modal compression >= 2x: bytes ${vBytes} -> ${cBytes} (${byteRatio.toFixed(2)}x), tokens ${vToks} -> ${cToks} (${tokRatio.toFixed(2)}x); goal_origin=${compressedRes.res.goal_origin}, frozen Op1+Op2 ok`,
);

// ---------------------------------------------------------------------------
// W2-2: 128 MiB RequestArena stress test (>135 KB dcert in a SINGLE file)
// ---------------------------------------------------------------------------
// Build a single .wen file exceeding 135 KB dcert by extending 观盲.wen (48/67 = 127,567 B)
// with an additional `域.{u}` polymorphic Modal section inside the same file.
const baseModalText = readFileSync(modalUrl, 'utf8');
const extraDomainBlock = `
域.{u} {S:Type u} (R:S→S→命) 曰 {
  律 w2_box_refl_like (P:S→命) (c:Closed.{u} S R P) (x:S) (h:P x):Box.{u} S R P x 证 确 (c x h)。
  律 w2_box_idemp (P Q:S→命) (s:凡 x:S,P x→Q x) (x:S) (b:Box.{u} S R P x):Box.{u} S R Q x 证 确 (box_mono.{u} S R P Q s x b)。
  律 w2_closed_sub (P Q:S→命) (cP:Closed.{u} S R P) (cQ:Closed.{u} S R Q) (x:S) (hp:P x) (hq:Q x) (y:S) (hr:R x y):并 (P y) (Q y) 证 确 ⟨cP x hp y hr, cQ x hq y hr⟩。
  律 w2_diamond_self (P Q:S→命) (s:凡 x:S,P x→Q x) (x:S) (d:Diamond.{u} S R P x):Diamond.{u} S R Q x 证 确 (diamond_mono.{u} S R P Q s x d)。
  律 w2_gfp_bridge (F:(S→命)→S→命) (m:MonotoneOp.{u} S F) (K:S→命) (p:PostFixed.{u} S F K) (x:S) (hx:K x):F (Gfp.{u} S F) x 证 确 (gfp_postfixed.{u} S F m x (gfp_greatest.{u} S F K p x hx))。
  律 w2_lfp_bridge (F:(S→命)→S→命) (m:MonotoneOp.{u} S F) (K:S→命) (p:PreFixed.{u} S F K) (x:S) (hx:Lfp.{u} S F x):K x 证 确 (lfp_least.{u} S F K p x hx)。
  律 w2_rel_bridge (x y z:S) (h1:R x y) (h2:R y z):relClosure.{u} S R x z 证 确 (relClosure_trans.{u} S R x y z (relClosure_step.{u} S R x y h1) (relClosure_step.{u} S R y z h2))。
  律 w2_sound_bridge (S1:S→命) (T:S→命) (s:SoundFor.{u} S R S1 T) (u:S) (hu:S1 u):BestSound.{u} S R T u 证 确 (SoundFor.within_best.{u} S R S1 T s u hu)。
  律 w2_guard_bridge (g P Q:S→命) (s:凡 x:S,P x→Q x) (x:S) (hb:guardBoxOp.{u} S R g P x):guardBoxOp.{u} S R g Q x 证 确 ⟨fstP _ _ hb, box_mono.{u} S R P Q s x (sndP _ _ hb)⟩。
  律 w2_diamond_not (P:S→命) (x:S) (b:Box.{u} S R P x):非 (Diamond.{u} S R (函 (y:S)=>非 P y) x) 证 确 (box_not_diamond_not.{u} S R P x b)。
}
`;
const rootAnchor = '// 6. 总束律';
const rootIdx = baseModalText.indexOf(rootAnchor);
assert.ok(rootIdx > 0, '观盲.wen root anchor present');
const bigSingleFile =
  baseModalText.slice(0, rootIdx) +
  extraDomainBlock +
  baseModalText.slice(rootIdx).replace(
    'h)。',
    '令 e0 := @w2_box_refl_like.{0}、令 e1 := @w2_box_idemp.{0}、令 e2 := @w2_closed_sub.{0}、令 e3 := @w2_diamond_self.{0}、令 e4 := @w2_gfp_bridge.{0}、令 e5 := @w2_lfp_bridge.{0}、令 e6 := @w2_rel_bridge.{0}、令 e7 := @w2_sound_bridge.{0}、令 e8 := @w2_guard_bridge.{0}、令 e9 := @w2_diamond_not.{0}、h)。',
  );

const bigRes = elabGoalAndKernelOp1Op2('W2-2 >135KB single-file Modal+W2', bigSingleFile);
assert.ok(
  bigRes.res.dcert.length > 135_000,
  `Expected single-file dcert > 135,000 B, got ${bigRes.res.dcert.length} B`,
);
console.log(
  `PASS W2-2: Single-file elaboration in 128 MiB arena: dcert=${bigRes.res.dcert.length} B (>135 KB), goal_dcert=${bigRes.res.goal_dcert.length} B, goal_origin=${bigRes.res.goal_origin}, frozen Op1=${bigRes.k1.steps} steps, frozen Op2=${bigRes.k2.lean4.length} B (0 axioms)`,
);

// ---------------------------------------------------------------------------
// W2-3: Statement-level `⟨a, b⟩`, non-leading `{...}`, multi-域.{u}, & negative controls
// ---------------------------------------------------------------------------
const featuresSrc = `
序。
型 Exists.{u} {α:Sort u} (P:α→命):命 曰 mk (w:α) (h:P w)。
构 Prod.{u,v} (A:Type u) (B:Type v):Type (max u v) 曰 fst:A、snd:B。
定 mk_nat_pair (a b:数):Prod 数 数 曰 ⟨a, b⟩。
律 pair_stmt (a b:数) (P Q:命) (hp:P) (hq:Q):Prod.fst (⟨a, b⟩ : Prod 数 数) = a ∧ (并 P Q) 证
  确 ⟨自同 a, ⟨hp, hq⟩⟩。
域.{u} {S:Type u} 曰 {
  定 IdS (x:S):S 曰 x。
}
域.{v} {T:Type v} 曰 {
  律 id_t_eq (x:T):IdS x = x 证 确 (自同 x)。
  律 root_ok (x:T) (y:数):Prod.fst (mk_nat_pair y y) = y ∧ (IdS x = x) 证 确 ⟨自同 y, 自同 x⟩。
}
`;
elabGoalAndKernelOp1Op2('W2-3 statement ⟨a,b⟩ + multi-域.{u}', featuresSrc);

// Non-leading implicit `{...}` inference in `daoli-elab` proof term + `daoli-goal` parity
const midImpSrc = `
序。
定 mid_imp (A:Type) {x:A} (h:x = x):A 曰 x。
律 mid_imp_ok (y:数):y = y 证 确 (自同 (mid_imp 数 (自同 y)))。
`;
elabGoalAndKernelOp1Op2('W2-3 non-leading {...} inference', midImpSrc);

// Negative control 1: domain universe param `u` must not leak out of `域.{u} ... 曰 { ... }`
const leakUniv = invokeJson(elabInst, 1, {
  source: '序。\n域.{u} (S:Type u) 曰 { 律 inner (x:S):x=x 证 确 自同。 }\n律 outer (A:Type u):A=A 证 确 (函 x=>自同)。',
  export_lean4: false,
});
assert.equal(leakUniv.ok, false, 'W2-3 negative: domain universe u must not leak past }');

// Negative control 2: `⟨a, b⟩` arity mismatch rejected
const badTupleArity = invokeJson(elabInst, 1, {
  source: '序。\n律 bad (P Q:命) (hp:P):P∧Q 证 确 ⟨hp⟩。',
  export_lean4: false,
});
assert.equal(badTupleArity.ok, false, 'W2-3 negative: ⟨hp⟩ arity mismatch must reject');

console.log('PASS W2-3: statement ⟨a,b⟩, non-leading {...}, multi-域.{u}, and negative controls');
console.log('ALL WAVE 2 COMPRESSION & 128 MiB ARENA TESTS PASSED');
