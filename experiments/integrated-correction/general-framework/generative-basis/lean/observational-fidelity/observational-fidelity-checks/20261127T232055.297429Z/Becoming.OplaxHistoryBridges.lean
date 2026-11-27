import Becoming.OplaxHistory
import Becoming.CausalAbstraction
import Becoming.PolyComposition

/-!
# Oplax History Upward Bridges (`Becoming.OplaxHistoryBridges`)

Upward bridges connecting `Becoming.OplaxHistory` to `Becoming.CausalAbstraction`
(`exactAbsChainWithEnds`, `exactAbsChainMap`, `exactAbsChainMap_endpoints`,
`exactCausal_lifts_implies_chain_lift`, `exactCausal_lifts_implies_chi_surjective`,
`causalGoodhart_chi_non_surjective`) and `Becoming.PolyComposition`
(`reserve_disjoint_vs_serial_reconfig`).

Extracted in Wave 3 (`ECW3`) so `Becoming.OplaxHistory` drops `import Becoming.OpenComposition`,
`import Becoming.CausalAbstraction`, and `import Becoming.PolyComposition` while keeping every
fully qualified `Becoming.OplaxHistory.*` declaration name and type signature identical.

AI-written, 27 November 2026. Every declaration compiles from Lean's prelude alone with an empty
axiom report (`0` axioms, `0` `private`, `0` `lemma`, `0` typeclass, `0` unnamed `instance`).
-/

namespace Becoming

namespace OplaxHistory

open Generative Assurance

/-! ## `CausalAbstraction` Chain-Projection & Lifting Bridges -/

/-- Constructive chain projection paired with its exact left/right endpoint invariants. -/
def exactAbsChainWithEnds {S A I Q B J : Type}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (i : I) :
    ∀ (n : Nat) (x : (constFlatSpan (processStepSpan (C₁.proc i)) n).W),
      { y : (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).W //
        (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).left y =
          π ((constFlatSpan (processStepSpan (C₁.proc i)) n).left x) ∧
        (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).right y =
          π ((constFlatSpan (processStepSpan (C₁.proc i)) n).right x) }
  | 0, x => ⟨π x, rfl, rfl⟩
  | n + 1, p =>
    let tail := exactAbsChainWithEnds abs i n p.snd
    ⟨⟨⟨π p.fst.src, φ p.fst.act, π p.fst.dst, abs.factors i _ _ _ p.fst.step⟩,
      tail.1, (congrArg π p.mid).trans tail.2.1.symm⟩,
     rfl, tail.2.2⟩

/-- Trace-level state-projection comparison induced by `ExactCausalAbs`: projects concrete
`n`-step trajectories to macro `n`-step trajectories. -/
def exactAbsChainMap {S A I Q B J : Type}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (i : I) (n : Nat)
    (x : (constFlatSpan (processStepSpan (C₁.proc i)) n).W) :
    (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).W :=
  (exactAbsChainWithEnds abs i n x).1

theorem exactAbsChainMap_endpoints {S A I Q B J : Type}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (i : I) (n : Nat)
    (x : (constFlatSpan (processStepSpan (C₁.proc i)) n).W) :
    (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).left (exactAbsChainMap abs i n x) =
      π ((constFlatSpan (processStepSpan (C₁.proc i)) n).left x) ∧
    (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).right (exactAbsChainMap abs i n x) =
      π ((constFlatSpan (processStepSpan (C₁.proc i)) n).right x) :=
  (exactAbsChainWithEnds abs i n x).2

/-- **Full-Chain Lifting under `ExactCausalAbs.Lifts` (`exactCausal_lifts_implies_chain_lift`):**
Under the same hypotheses as `exactCausal_lifts_implies_chi_surjective`, every macro `n`-step
trajectory `y` rooted at `π s` lifts to a concrete `n`-step trajectory `x` rooted at `s` whose
projection `exactAbsChainMap abs i n x` equals `y` itself (matching every intermediate state and
action, not only endpoints). -/
theorem exactCausal_lifts_implies_chain_lift {S A I Q B J : Type}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (lifts : abs.Lifts) (i : I) (n : Nat) :
    ∀ (s : S) (y : (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).W),
      (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).left y = π s →
      ∃ x : (constFlatSpan (processStepSpan (C₁.proc i)) n).W,
        (constFlatSpan (processStepSpan (C₁.proc i)) n).left x = s ∧
        exactAbsChainMap abs i n x = y := by
  induction n with
  | zero =>
    intro s y hy
    exact ⟨s, rfl, hy.symm⟩
  | succ m ih =>
    intro s y hy
    let hy0 : y.fst.src = π s := hy
    obtain ⟨a, m₁, hact, hstep₁, hm₁⟩ := lifts i s y.fst.act y.fst.dst (hy0 ▸ y.fst.step)
    have hySnd : (constFlatSpan (processStepSpan (C₂.proc (ω i))) m).left y.snd = π m₁ :=
      y.mid.symm.trans hm₁.symm
    obtain ⟨xTail, hxLeft, hxChain⟩ := ih m₁ y.snd hySnd
    refine ⟨⟨⟨s, a, m₁, hstep₁⟩, xTail, hxLeft.symm⟩, rfl, ?_⟩
    exact PullbackElem.ext (ProcessStepWitness.ext hy0.symm hact hm₁) hxChain

/-- **Endpoint Lifting Corollary (`exactCausal_lifts_implies_chi_surjective`):**
Corollary of `exactCausal_lifts_implies_chain_lift`: every rooted macro `n`-step trajectory from
`π s` lifts to a concrete trajectory with matching right-endpoint projection. -/
theorem exactCausal_lifts_implies_chi_surjective {S A I Q B J : Type}
    {C₁ : CausalSystem S A I} {C₂ : CausalSystem Q B J}
    {π : S → Q} {φ : A → B} {ω : I → J}
    (abs : ExactCausalAbs C₁ C₂ π φ ω) (lifts : abs.Lifts) (i : I) (n : Nat) :
    ∀ (s : S) (y : (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).W),
      (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).left y = π s →
      ∃ x : (constFlatSpan (processStepSpan (C₁.proc i)) n).W,
        (constFlatSpan (processStepSpan (C₁.proc i)) n).left x = s ∧
        (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).right
          (exactAbsChainMap abs i n x) =
        (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).right y := by
  intro s y hy
  obtain ⟨x, hxLeft, hxEq⟩ := exactCausal_lifts_implies_chain_lift abs lifts i n s y hy
  exact ⟨x, hxLeft, congrArg (constFlatSpan (processStepSpan (C₂.proc (ω i))) n).right hxEq⟩

/-- **Non-Surjective Macro History Counterexample on `CausalGoodhartWitness`:**
Under interventional `boost` (`true`), the macro proxy sustains `guardQ` forever from `π s₀ = .two`,
yielding a 3-step viable macro trace; yet NO concrete 3-step `micro` boost trace from `s₀` stays
viable (`micro_boost_proxy_collapses`), refuting surjectivity of viable-history abstraction. -/
theorem causalGoodhart_chi_non_surjective :
    ∃ (w : List Unit) (q₃ : CausalGoodhartWitness.Level),
      Trace (CausalGoodhartWitness.macroSys.proc true)
        (CausalGoodhartWitness.π CausalGoodhartWitness.s₀) w q₃ ∧
      CausalGoodhartWitness.guardQ q₃ ∧
      ¬ ∃ s₃, Trace (CausalGoodhartWitness.micro.proc true) CausalGoodhartWitness.s₀ w s₃ ∧
        CausalGoodhartWitness.guardQ (CausalGoodhartWitness.π s₃) := by
  obtain ⟨s₃, tr₃, hbadQ⟩ := CausalGoodhartWitness.micro_boost_proxy_collapses
  have hdet : ∀ s s', Trace (CausalGoodhartWitness.micro.proc true) CausalGoodhartWitness.s₀
      [(), (), ()] s → Trace (CausalGoodhartWitness.micro.proc true) CausalGoodhartWitness.s₀
      [(), (), ()] s' → s = s' := by
    intro s s' t₁ t₂
    match t₁, t₂ with
    | .cons h1 (.cons h2 (.cons h3 (.nil _))),
      .cons g1 (.cons g2 (.cons g3 (.nil _))) =>
      have h1' : _ = CausalGoodhartWitness.stepMicro true CausalGoodhartWitness.s₀ := h1
      have g1' : _ = CausalGoodhartWitness.stepMicro true CausalGoodhartWitness.s₀ := g1
      have e1 : _ = _ := h1'.trans g1'.symm
      rw [e1] at h2
      have h2' : _ = _ := h2
      have g2' : _ = _ := g2
      have e2 : _ = _ := h2'.trans g2'.symm
      rw [e2] at h3
      have h3' : _ = _ := h3
      have g3' : _ = _ := g3
      exact h3'.trans g3'.symm
  have hk := CausalGoodhartWitness.macro_boost_kernel.1
  have hq3 : CausalGoodhartWitness.guardQ .three := fun e => CausalGoodhartWitness.Level.noConfusion e
  have trQ : Trace (CausalGoodhartWitness.macroSys.proc true)
      (CausalGoodhartWitness.π CausalGoodhartWitness.s₀) [(), (), ()] .three :=
    .cons rfl (.cons rfl (.cons rfl (.nil _)))
  refine ⟨[(), (), ()], .three, trQ, hq3, ?_⟩
  intro ⟨s', tr', hgood'⟩
  have hseq := hdet s' s₃ tr' tr₃
  rw [hseq] at hgood'
  exact hbadQ hgood'

/-! ## `PolyComposition` Concurrent 3D Reconfiguration Bridge -/

/-- **Shared-Reserve Breakdown vs Serialized Concurrent 3D Reconfiguration (`reserve_disjoint_vs_serial_reconfig`):**
1. When two concurrent mode transitions do NOT share coupled substrate limits (disjoint independent
   coproduct `⊕`), concurrent reconfiguration distributes cleanly across time (`coprod_pullback_iso`);
2. Under shared coupled substrate draw (`PolyComposition.ConcurrentSerialWitness`), unserialized
   concurrent updates crash `4 -> 3 -> 1 -> 0` violating `Viability.Kernel`, whereas `csProc`
   (`SerialReconfigProcess`) rejects stale-epoch concurrent proposals (`reconfigure_stales_epoch`)
   and certifies closed-loop `Viability.Kernel` persistence. -/
theorem reserve_disjoint_vs_serial_reconfig :
    (∀ {A D C A' D' C' : Type}
      (H : RelSpan A D) (K : RelSpan D C) (H' : RelSpan A' D') (K' : RelSpan D' C'),
      IsBijective (coprod_pullback_iso H K H' K').toFun) ∧
    (PolyComposition.ConcurrentSerialWitness.csProc.step
      PolyComposition.ConcurrentSerialWitness.st₀
      (.reconfigA PolyComposition.ConcurrentSerialWitness.reqA)
      PolyComposition.ConcurrentSerialWitness.stA ∧
     Viability.Kernel PolyComposition.ConcurrentSerialWitness.csProc
       PolyComposition.ConcurrentSerialWitness.csGuard
       PolyComposition.ConcurrentSerialWitness.stA) ∧
    (PolyComposition.ConcurrentSerialWitness.csProc.step
      PolyComposition.ConcurrentSerialWitness.st₀
      (.reconfigB PolyComposition.ConcurrentSerialWitness.reqB)
      PolyComposition.ConcurrentSerialWitness.stB ∧
     Viability.Kernel PolyComposition.ConcurrentSerialWitness.csProc
       PolyComposition.ConcurrentSerialWitness.csGuard
       PolyComposition.ConcurrentSerialWitness.stB) ∧
    ((PolyComposition.ConcurrentSerialWitness.concurrentOrbit 0).1 () = 4 ∧
     (PolyComposition.ConcurrentSerialWitness.concurrentOrbit 1).1 () = 3 ∧
     (PolyComposition.ConcurrentSerialWitness.concurrentOrbit 2).1 () = 1 ∧
     (PolyComposition.ConcurrentSerialWitness.concurrentOrbit 3).1 () = 0 ∧
     ¬ Viability.Kernel PolyComposition.ConcurrentSerialWitness.concurrentUnguardedProcess
       (fun st => 3 ≤ st.1 ())
       (PolyComposition.ConcurrentSerialWitness.concurrentOrbit 0)) ∧
    (Transactions.fresh PolyComposition.ConcurrentSerialWitness.w₁.installation
      PolyComposition.ConcurrentSerialWitness.reqB.req = false ∧
     Reconfiguration.reconfigure
       PolyComposition.ConcurrentSerialWitness.reqB'.opened
       PolyComposition.ConcurrentSerialWitness.reqB'.amount
       PolyComposition.ConcurrentSerialWitness.reqB'.depth
       PolyComposition.ConcurrentSerialWitness.reqB'.candidate
       PolyComposition.ConcurrentSerialWitness.w₁ = none ∧
     (∀ st', ¬ PolyComposition.ConcurrentSerialWitness.csProc.step
       PolyComposition.ConcurrentSerialWitness.stA
       (.reconfigB PolyComposition.ConcurrentSerialWitness.reqB') st') ∧
     Viability.Kernel PolyComposition.ConcurrentSerialWitness.csProc
       PolyComposition.ConcurrentSerialWitness.csGuard
       PolyComposition.ConcurrentSerialWitness.st₀) :=
  ⟨fun H K H' K' => isBijective_of_bij (coprod_pullback_iso H K H' K'),
   PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy⟩

end OplaxHistory

end Becoming
