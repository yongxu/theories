import ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureTheory
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureOpenFuture

/-!
# Reflective Capture & Open-Future Concrete Witnesses (`ConstructiveSynthesis.ReflectiveCaptureAndOpenFutureWitnesses`)

Split concrete falsifier/separation witnesses for `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture`.
-/

namespace ConstructiveSynthesis.ReflectiveCapture

open Becoming Generative

universe u v w z

section StatefulWitnesses
/-- **Strict weakening witness:** `h x g = x + g` on `Nat` satisfies `StatefulReadsShare`
yet fails `Becoming.RuleCapture.ReadsShare` because it genuinely remembers rule `g`. -/
theorem stateful_strictly_weaker_witness :
    StatefulReadsShare natPreorder natPreorder (fun x g => x + g) ∧
      ¬ RuleCapture.ReadsShare natPreorder natPreorder (fun x g => x + g) := by
  refine ⟨fun _ _ _ _ hxy hgg' => Nat.add_le_add hxy hgg', fun hMem => ?_⟩
  have hbad : 0 + 1 ≤ 0 + 0 := hMem 0 0 1 0 (Nat.le_refl 0)
  exact Nat.not_succ_le_zero 0 hbad


/-- **Behavioral separation from memoryless capture:** unlike `RuleCapture.perturbation_absorbed`,
a genuinely stateful rule update (`h x g = x + g`, `f x g = x`) preserves a downward favouring
rule perturbation `10 ↦ 1` rather than resetting it back to `10` at the next reading step. -/
theorem stateful_downward_perturbation_not_reabsorbed :
    let f : Nat → Nat → Nat := fun x _ => x
    let h : Nat → Nat → Nat := fun x g => x + g
    let fav : Nat → Prop := fun g => 1 ≤ g
    let reads : Nat → Bool := fun _ => true
    RuleCapture.Raises natPreorder fav f ∧
      StatefulReadsShare natPreorder natPreorder h ∧
      RuleCapture.Locked natPreorder fav h (0, 10) ∧
      fav 1 ∧
      ¬ natPreorder.le 10 (Pace.paced f h reads (0, 1) 1).2 :=
  ⟨fun x _ _ => Nat.le_refl x,
   fun _ _ _ _ hxy hgg' => Nat.add_le_add hxy hgg',
   ⟨Nat.succ_le_succ (Nat.zero_le 9), Nat.le_refl 10⟩,
   Nat.le_refl 1,
   show ¬ (10 ≤ 1) by decide⟩


end StatefulWitnesses

section ReflectiveWitnesses
/-- Helper step on the hidden substrate coordinate of `selfBlindingWitnessLoop`. -/
def witnessStepSub (b : Nat) : Nat :=
  match Nat.decLe 5 b with
  | isTrue _ => b
  | isFalse _ => b - 1

/-- Helper observation-map rewrite of `selfBlindingWitnessLoop`. -/
def witnessUpdateQ (q : Nat × Nat → Nat) (g : Nat) : Nat × Nat → Nat :=
  match Nat.decLe 4 g with
  | isTrue _ => fun _ => 0
  | isFalse _ => q

/-- Concrete self-blinding loop on `Nat × Nat` `(visibleScore, hiddenSubstrate)`:
once the rule reaches `4`, `updateQ` collapses all observations to constant `0`; meanwhile states
with substrate `≥ 5` sustain substrate `5` forever whereas states below `5` drain to `0`. -/
def selfBlindingWitnessLoop : ReflectiveLoop (Nat × Nat) Nat Nat Nat where
  stepX p _ := (p.1 + 1, witnessStepSub p.2)
  stepR p g := p.1 + g
  receipt p g := p.1 + g
  updateQ := witnessUpdateQ

/-- `selfBlindingWitnessLoop` always factors through the current observation map. -/
theorem selfBlindingWitnessLoop_factors (q : Nat × Nat → Nat) (g : Nat) :
    FactorsThroughCurrent selfBlindingWitnessLoop q g := by
  change ∃ h : Nat → Nat, ∀ x, witnessUpdateQ q g x = h (q x)
  unfold witnessUpdateQ
  cases Nat.decLe 4 g with
  | isTrue _ => exact ⟨fun _ => 0, fun _ => rfl⟩
  | isFalse _ => exact ⟨fun y => y, fun _ => rfl⟩

/-- Substrate evolution along `selfBlindingWitnessLoop` from `(2, 5)` stays `5` forever. -/
theorem witness_surviving_substrate :
    ∀ t, (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state.2 = 5
  | 0 => rfl
  | t + 1 => by
    have ih := witness_surviving_substrate t
    change witnessStepSub (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state.2 = 5
    rw [ih]
    rfl

/-- Substrate evolution along `selfBlindingWitnessLoop` from `(2, 3)` drains to `0` by step `3`
and remains `0` for every later step. -/
theorem witness_draining_substrate_zero :
    ∀ k, (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 (3 + k)).state.2 = 0
  | 0 => rfl
  | k + 1 => by
    have ih := witness_draining_substrate_zero k
    change witnessStepSub (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 (3 + k)).state.2 = 0
    rw [ih]
    rfl

/-- Once `selfBlindingWitnessLoop` reaches step `3` (`g₂ = 6 ≥ 4`), the evolved observation map
is globally blind (`0` on every state `x : Nat × Nat`) at every later step `3 + k`. -/
theorem witness_blind_from_three :
    ∀ k x, (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).obs x = 0
  | 0, _ => rfl
  | k + 1, x => by
    have ih := witness_blind_from_three k
    change witnessUpdateQ (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).obs
        (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).rule x = 0
    unfold witnessUpdateQ
    cases Nat.decLe 4 (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).rule with
    | isTrue _ => rfl
    | isFalse _ => exact ih x

/-- **Concrete initially-blind trap witness:** starting already indistinguishable under `q₀ = Prod.fst`,
`x₁ = (2, 5)` sustains positive substrate `5` forever while `x₂ = (2, 3)` drains to `0` from step `3`
onward; at EVERY step `t : Nat`, both produce identical evolved observation maps, identical observations
`q_t x₁_t = q_t x₂_t`, identical rules `g_t`, and identical receipts — and by step `3`, `q_t` collapses
globally to `0`. (See `active_self_blinding_rewrite_witness` below for active rewrite-induced blindness
starting from an initially distinguishing `q₀`.) -/
theorem self_blinding_concrete_witness :
    (∀ t, 0 < (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state.2) ∧
      (∀ k, (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 (3 + k)).state.2 = 0) ∧
      (∀ t,
        (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).obs
            (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).state =
          (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 t).obs
            (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 t).state ∧
        (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 t).rule =
          (selfBlindingWitnessLoop.run (2, 3) Prod.fst 1 t).rule ∧
        selfBlindingWitnessLoop.receiptAt (2, 5) Prod.fst 1 t =
          selfBlindingWitnessLoop.receiptAt (2, 3) Prod.fst 1 t) ∧
      (∀ k x, (selfBlindingWitnessLoop.run (2, 5) Prod.fst 1 (3 + k)).obs x = 0) := by
  have hInd : ClosedLoopIndist selfBlindingWitnessLoop Prod.fst (2, 5) (2, 3) 1 :=
    ClosedLoopIndist.of_respects rfl (fun p q g' heq =>
      ⟨congrArg (· + 1) heq, congrArg (· + g') heq, congrArg (· + g') heq⟩)
  refine ⟨fun t => (witness_surviving_substrate t).symm ▸ Nat.zero_lt_succ 4,
    witness_draining_substrate_zero, fun t => ?_, witness_blind_from_three⟩
  have hTrap := self_blinding_trap_persists selfBlindingWitnessLoop
    selfBlindingWitnessLoop_factors hInd t
  exact ⟨hTrap.2.1, hTrap.2.2.1, hTrap.2.2.2⟩


/-- Coarsening observation rewrite that drops the substrate channel whenever `1 ≤ g`. -/
def activeCoarsenQ (q : (Nat × Nat) → (Nat × Nat)) (g : Nat) : (Nat × Nat) → (Nat × Nat) :=
  match Nat.decLe 1 g with
  | isTrue _ => fun x => ((q x).1, 0)
  | isFalse _ => q

/-- Full-visibility initial observation map `q₀ = id` observing both visible score and substrate. -/
def fullObs : (Nat × Nat) → (Nat × Nat) := fun x => x

/-- Reflective loop starting with full visibility (`fullObs`) whose coarsening update `activeCoarsenQ`
actively erases the substrate channel on step `0 → 1`. -/
def activeSelfBlindingLoop : ReflectiveLoop (Nat × Nat) (Nat × Nat) Nat Nat where
  stepX p _ := (p.1 + 1, witnessStepSub p.2)
  stepR p g := p.1 + g
  receipt p g := p.1 + g
  updateQ := activeCoarsenQ

/-- `activeSelfBlindingLoop` always factors through the current observation map (`q' = h ∘ q`). -/
theorem activeSelfBlindingLoop_factors (q : (Nat × Nat) → (Nat × Nat)) (g : Nat) :
    FactorsThroughCurrent activeSelfBlindingLoop q g := by
  change ∃ h : (Nat × Nat) → (Nat × Nat), ∀ x, activeCoarsenQ q g x = h (q x)
  unfold activeCoarsenQ
  cases Nat.decLe 1 g with
  | isTrue _ => exact ⟨fun y => (y.1, 0), fun _ => rfl⟩
  | isFalse _ => exact ⟨fun y => y, fun _ => rfl⟩

theorem active_surviving_substrate :
    ∀ t, (activeSelfBlindingLoop.run (2, 5) fullObs 1 t).state.2 = 5
  | 0 => rfl
  | t + 1 => by
    have ih := active_surviving_substrate t
    change witnessStepSub (activeSelfBlindingLoop.run (2, 5) fullObs 1 t).state.2 = 5
    rw [ih]
    rfl

theorem active_draining_substrate_zero :
    ∀ k, (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0
  | 0 => rfl
  | k + 1 => by
    have ih := active_draining_substrate_zero k
    change witnessStepSub (activeSelfBlindingLoop.run (2, 3) fullObs 1 (3 + k)).state.2 = 0
    rw [ih]
    rfl

/-- **Active Self-Blinding Rewrite Witness (genuine `t = 0 → 1` collapse):**
1. At `t = 0`, `q₀ = fullObs` **genuinely distinguishes** `x₁ = (2, 5)` and `x₂ = (2, 3)`
   (`q₀ x₁ ≠ q₀ x₂`) and emits distinct observation-mediated receipts (`obsReceiptAt 0`);
2. `activeSelfBlindingLoop.updateQ` always factors through the current observation quotient
   (`FactorsThroughCurrent`);
3. On step `0 → 1`, the coarsening rewrite `q₁ = h ∘ q₀` actively collapses `q₁ x₁ = q₁ x₂`,
   satisfies `RespectsObs activeSelfBlindingLoop q₁`, and keeps `x₁` alive (`0 < substrate`) for
   all `t ≥ 1` while `x₂` drains to `0` from step `3` onward;
4. For ALL `t = 1 + k` (`k : Nat`), the evolved observation maps `q_t`, observations `q_t x_t`,
   rules `g_t`, loop receipts, and observation-mediated receipts remain permanently identical. -/
theorem active_self_blinding_rewrite_witness :
    let q₀ := fullObs
    let r₁ := activeSelfBlindingLoop.run (2, 5) q₀ 1
    let r₂ := activeSelfBlindingLoop.run (2, 3) q₀ 1
    (q₀ (2, 5) ≠ q₀ (2, 3)) ∧
      (activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 0 ≠
        activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 0) ∧
      (∀ q g, FactorsThroughCurrent activeSelfBlindingLoop q g) ∧
      ((r₁ 1).obs (2, 5) = (r₁ 1).obs (2, 3) ∧ RespectsObs activeSelfBlindingLoop (r₁ 1).obs) ∧
      (∀ k, 0 < (r₁ (1 + k)).state.2) ∧
      (∀ k, (r₂ (3 + k)).state.2 = 0) ∧
      (∀ k,
        (r₁ (1 + k)).obs = (r₂ (1 + k)).obs ∧
        (r₁ (1 + k)).obs (r₁ (1 + k)).state = (r₂ (1 + k)).obs (r₂ (1 + k)).state ∧
        (r₁ (1 + k)).rule = (r₂ (1 + k)).rule ∧
        activeSelfBlindingLoop.receiptAt (2, 5) q₀ 1 (1 + k) =
          activeSelfBlindingLoop.receiptAt (2, 3) q₀ 1 (1 + k) ∧
        activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 (1 + k) =
          activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 (1 + k)) := by
  intro q₀ r₁ r₂
  have hDiff0 : q₀ (2, 5) ≠ q₀ (2, 3) := fun h =>
    Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (congrArg Prod.snd h))))
  have hDiffRec0 : activeSelfBlindingLoop.obsReceiptAt (2, 5) q₀ 1 0 ≠
      activeSelfBlindingLoop.obsReceiptAt (2, 3) q₀ 1 0 := fun h =>
    hDiff0 (congrArg Prod.fst h)
  have hResp1 : RespectsObs activeSelfBlindingLoop (r₁ 1).obs := by
    intro p r g' heq
    have heq' : (p.1, 0) = (r.1, 0) := heq
    have hf := congrArg Prod.fst heq'
    refine ⟨?_, congrArg (· + g') hf, congrArg (· + g') hf⟩
    show ((p.1 + 1, 0) : Nat × Nat) = (r.1 + 1, 0)
    exact congrArg (fun n => (n + 1, 0)) hf
  have hInd1 : ClosedLoopIndist activeSelfBlindingLoop (r₁ 1).obs (r₁ 1).state (r₂ 1).state (r₁ 1).rule :=
    ClosedLoopIndist.of_respects rfl hResp1
  refine ⟨hDiff0, hDiffRec0, activeSelfBlindingLoop_factors, ⟨rfl, hResp1⟩,
    fun k => (active_surviving_substrate (1 + k)).symm ▸ Nat.zero_lt_succ 4,
    active_draining_substrate_zero,
    fun k => self_blinding_trap_after_coarsening activeSelfBlindingLoop
      activeSelfBlindingLoop_factors (x₁ := (2, 5)) (x₂ := (2, 3)) (t₀ := 1) rfl rfl hInd1 k⟩


/-- **Concrete realizable diagonal blind-spot witness:** for any Boolean reflective predictor
family `ψ : Nat → Nat → Bool`, the reactive negation plant `x ↦ !(ψ x x)` is admissible in the
reactive-perturbation family and escapes every reflective agent `a : Nat`. -/
theorem lawvere_reflective_blind_spot_witness (ψ : Nat → Nat → Bool) :
    let Admissible : (Nat → Bool) → Prop :=
      fun p => (∀ x, p x = false) ∨ (∀ x, p x = !(ψ x x))
    (¬ ∃ a : Nat, ∀ x : Nat, ψ a x = !(ψ x x)) ∧
      ∃ p : Nat → Bool, Admissible p ∧ ¬ Diagonal.Says Eq ψ p :=
  lawvere_reflective_blind_spot Diagonal.flip_moves ψ (Or.inr fun _ => rfl)


end ReflectiveWitnesses

section OpenFutureWitnesses
/-- **Non-vacuous concrete Firewall 2 witness:** instantiated on `openBoolProcess` where
`OpenFuture openBoolProcess boolTargets false` genuinely holds, neither `Becoming.Unrestricted`
nor target-protection duty over `boolTargets` is entailed. -/
theorem openFuture_firewall_concrete_witness :
    OpenFuture openBoolProcess boolTargets false ∧
      (¬ ∀ sig : Unit → Nat → Unit → Prop,
        OpenFuture openBoolProcess boolTargets false → Unrestricted sig) ∧
      (¬ ∀ deserves : (Bool → Prop) → Prop,
        OpenFuture openBoolProcess boolTargets false → ∀ g, boolTargets g → deserves g) :=
  ⟨openBoolProcess_openFuture false,
   (openFuture_not_entails_unrestricted (openBoolProcess_openFuture false) () ()).1,
   openFuture_not_entails_target_protection_duty (openBoolProcess_openFuture false)
     ⟨fun b => b = false, Or.inl rfl⟩⟩


end OpenFutureWitnesses

end ConstructiveSynthesis.ReflectiveCapture
