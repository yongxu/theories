import Dao.Core.Structure.CoupledEndogenousRevision

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Gauge Confounding, Controllable Chart Uniqueness & Compositional Atlas

**Main theorem.** `gaugePlantConfoundingObsTraceEq`: conjugate world dynamics produce identical
`n`-step coupled observation traces, so no local alarm can separate them.
**Main theorem.** `uniqueChartIffTrivialStabilizer`: bijective charts conjugating `(A, B)` to
`(A_obs, B_obs)` are unique if and only if the bijective stabilizer of `(A, B)` is trivial.

Constructive (`Init` + `Dao.Core.*` only, without `Dao.Alignment.*` or `Quarantined/` imports)
extension module proving three structural results:

1. **Wall W1 — Gauge Plant Confounding (`gaugePlantConfoundingObsTraceEq`):**
   - On `CoupledEndogenousSystem`, if a gauge-transformed world `(worldStep', obs')` is conjugate
     to `(worldStep, obs)` via a bijection `g : Bijection World₁ World₂` with
     `obs' (g.toFun w) = obs w` and `worldStep' (g.toFun w) a = g.toFun (worldStep w a)`, then
     their coupled `n`-step observation traces, action traces, and local revision trajectories
     are strictly identical (`ObsTraceEq` on the disjoint-union system `gaugeSumSys`), and by
     `CoupledEndogenousRevision.noCoupledAlarmSeparationOfTraceEq` no local alarm `Local → Bool`
     can separate them.
   - Includes a same-carrier specialization (`gaugePlantConfoundingSameCarrier`) and a concrete
     2-state `Bool` witness (`bitFlipGaugeWitness`).

2. **Controllable Chart Uniqueness (`trivialStabilizerUniqueChart`):**
   - Over arbitrary carriers and operators `(A : X → X, B : U → X)`, if the bijective stabilizer
     `{S : Bijection X X | (∀ x, S.toFun (A x) = A (S.toFun x)) ∧ (∀ u, S.toFun (B u) = B u)}`
     is trivial (`∀ x, S.toFun x = x`), then any bijective chart `Φ : Bijection X Y` conjugating
     `(A, B)` to `(A_obs, B_obs)` is unique (`∀ x, Φ₁.toFun x = Φ₂.toFun x`).
   - Proves the exact converse (`nontrivialStabilizerBreaksChartUniqueness`) and characterization
     (`uniqueChartIffTrivialStabilizer`), plus a constructive reachability-span criterion
     (`genSpanTrivialStabilizer`).

3. **Factored Lookup vs. a Flat List of Pairs, for Given Factors
   (`compositionalAtlasStrictlyBeatsFlatBank`):**
   - Constructive finite theorem proving that a factored atlas `A_Φ × A_Ψ` populated strictly from
     single-factor encounters `[(φ₀, ψ₀), (φ₁, ψ₀), (φ₀, ψ₁)]` hits the unseen composition
     `(φ₁, ψ₁)` (`atlasHit`), whereas any flat monolithic bank storing only pairs from those 3
     observed encounters misses `(φ₁, ψ₁)`. The split of a case into two factors is given, and a hit
     only means that both factors are listed. Whether the pair then works is not treated.
   - Includes a concrete `Bool × Bool` witness (`compositionalAtlasBoolWitness`) and general
     axis-encounter coverage (`axisEncountersCoverProduct`).

## Scope & Honesty

- All theorems are constructive structural results on abstract transitions, bijections, and finite
  lists. They do not assert that any empirical plant satisfies a given conjugacy, trivial
  stabilizer, or factored representation hypothesis (`验 ⊭`).
-/

namespace Dao.Core.Structure.GaugeAndCompositionalAtlas

open Dao.Core.Structure.CoupledEndogenousRevision

universe uW uW₁ uW₂ uL uA uO uX uY uU uα uβ

/-! ## 0. Constructive Bijections -/

/-- Constructive bijection with explicit two-sided inverse (zero `Classical.choice` / `Quot.sound`). -/
structure Bijection (α : Type uα) (β : Type uβ) where
  toFun : α → β
  invFun : β → α
  leftInv : ∀ x : α, invFun (toFun x) = x
  rightInv : ∀ y : β, toFun (invFun y) = y

/-- Identity bijection. -/
def Bijection.id (α : Type uα) : Bijection α α where
  toFun x := x
  invFun x := x
  leftInv _ := rfl
  rightInv _ := rfl

/-- Inverse bijection. -/
def Bijection.symm {α : Type uα} {β : Type uβ} (e : Bijection α β) : Bijection β α where
  toFun := e.invFun
  invFun := e.toFun
  leftInv := e.rightInv
  rightInv := e.leftInv

/-- Composition of bijections (`g ∘ f`). -/
def Bijection.comp {α : Type uα} {β : Type uβ} {γ : Type uX}
    (g : Bijection β γ) (f : Bijection α β) : Bijection α γ where
  toFun x := g.toFun (f.toFun x)
  invFun z := f.invFun (g.invFun z)
  leftInv x := Eq.trans (congrArg f.invFun (g.leftInv (f.toFun x))) (f.leftInv x)
  rightInv z := Eq.trans (congrArg g.toFun (f.rightInv (g.invFun z))) (g.rightInv z)

/-! ## 1. Wall W1 — Gauge Plant Confounding -/

/-- Gauge conjugacy between world dynamics `(worldStep₁, obs₁)` and `(worldStep₂, obs₂)` mediated
by a bijection `e : Bijection World₁ World₂`. -/
structure GaugeConjugacy
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Act : Type uA} {Obs : Type uO}
    (worldStep₁ : World₁ → Act → World₁) (obs₁ : World₁ → Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs) where
  equiv : Bijection World₁ World₂
  stepConj : ∀ (w : World₁) (a : Act), worldStep₂ (equiv.toFun w) a = equiv.toFun (worldStep₁ w a)
  obsConj : ∀ (w : World₁), obs₂ (equiv.toFun w) = obs₁ w

/-- Symmetrized inverse conjugacy derived directly from the bijection inverse. -/
theorem GaugeConjugacy.stepConjInv
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Act : Type uA} {Obs : Type uO}
    {worldStep₁ : World₁ → Act → World₁} {obs₁ : World₁ → Obs}
    {worldStep₂ : World₂ → Act → World₂} {obs₂ : World₂ → Obs}
    (g : GaugeConjugacy worldStep₁ obs₁ worldStep₂ obs₂)
    (w₂ : World₂) (a : Act) :
    worldStep₁ (g.equiv.invFun w₂) a = g.equiv.invFun (worldStep₂ w₂ a) := by
  have h1 : worldStep₂ (g.equiv.toFun (g.equiv.invFun w₂)) a =
      g.equiv.toFun (worldStep₁ (g.equiv.invFun w₂) a) :=
    g.stepConj (g.equiv.invFun w₂) a
  have h2 : worldStep₂ w₂ a = g.equiv.toFun (worldStep₁ (g.equiv.invFun w₂) a) := by
    rw [g.equiv.rightInv w₂] at h1
    exact h1
  have h3 : g.equiv.invFun (worldStep₂ w₂ a) =
      g.equiv.invFun (g.equiv.toFun (worldStep₁ (g.equiv.invFun w₂) a)) :=
    congrArg g.equiv.invFun h2
  exact Eq.symm (Eq.trans h3 (g.equiv.leftInv (worldStep₁ (g.equiv.invFun w₂) a)))

/-- A `GaugeConjugacy` commutes with folding any finite action word. -/
theorem gaugeConjugacyFoldl
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Act : Type uA} {Obs : Type uO}
    {worldStep₁ : World₁ → Act → World₁} {obs₁ : World₁ → Obs}
    {worldStep₂ : World₂ → Act → World₂} {obs₂ : World₂ → Obs}
    (g : GaugeConjugacy worldStep₁ obs₁ worldStep₂ obs₂)
    (word : List Act) (w : World₁) :
    word.foldl worldStep₂ (g.equiv.toFun w) = g.equiv.toFun (word.foldl worldStep₁ w) := by
  induction word generalizing w with
  | nil => rfl
  | cons a rest ih =>
    change rest.foldl worldStep₂ (worldStep₂ (g.equiv.toFun w) a) =
      g.equiv.toFun (rest.foldl worldStep₁ (worldStep₁ w a))
    rw [g.stepConj w a]
    exact ih (worldStep₁ w a)

/-- Coupled system running the gauge-transformed world dynamics `(worldStep₂, obs₂)` with the
exact same learner `policy` and `localUpdate`. -/
def gaugeTransformedSys
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs) :
    CoupledEndogenousSystem World₂ Local Act Obs where
  policy := sys.policy
  worldStep := worldStep₂
  obs := obs₂
  localUpdate := sys.localUpdate

/-- Disjoint-union coupled system hosting both the original world (`Sum.inl`) and the
gauge-transformed world (`Sum.inr`) under the exact same learner `policy` and `localUpdate`,
allowing `ObsTraceEq` and `noCoupledAlarmSeparationOfTraceEq` to compare them directly. -/
def gaugeSumSys
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs) :
    CoupledEndogenousSystem (Sum World₁ World₂) Local Act Obs where
  policy := sys.policy
  worldStep sw a :=
    match sw with
    | Sum.inl w₁ => Sum.inl (sys.worldStep w₁ a)
    | Sum.inr w₂ => Sum.inr (worldStep₂ w₂ a)
  obs sw :=
    match sw with
    | Sum.inl w₁ => sys.obs w₁
    | Sum.inr w₂ => obs₂ w₂
  localUpdate := sys.localUpdate

private theorem foldlSumInl
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs)
    (word : List Act) (w₁ : World₁) :
    word.foldl (gaugeSumSys sys worldStep₂ obs₂).worldStep (Sum.inl w₁) =
      Sum.inl (word.foldl sys.worldStep w₁) := by
  induction word generalizing w₁ with
  | nil => rfl
  | cons a rest ih => exact ih (sys.worldStep w₁ a)

private theorem foldlSumInr
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs)
    (word : List Act) (w₂ : World₂) :
    word.foldl (gaugeSumSys sys worldStep₂ obs₂).worldStep (Sum.inr w₂) =
      Sum.inr (word.foldl worldStep₂ w₂) := by
  induction word generalizing w₂ with
  | nil => rfl
  | cons a rest ih => exact ih (worldStep₂ w₂ a)

private theorem sumRunInl
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs)
    (n : Nat) (w₁ : World₁) (loc : Local) :
    (gaugeSumSys sys worldStep₂ obs₂).coupledRun n (Sum.inl w₁, loc) =
      (Sum.inl (sys.coupledRun n (w₁, loc)).1, (sys.coupledRun n (w₁, loc)).2) ∧
    (gaugeSumSys sys worldStep₂ obs₂).coupledObsTrace n (Sum.inl w₁, loc) =
      sys.coupledObsTrace n (w₁, loc) ∧
    (gaugeSumSys sys worldStep₂ obs₂).coupledActTrace n (Sum.inl w₁, loc) =
      sys.coupledActTrace n (w₁, loc) := by
  induction n generalizing w₁ loc with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    let w₁' := sys.worldStep w₁ (sys.policy loc)
    let loc' := sys.localUpdate loc (sys.obs w₁')
    obtain ⟨hRun, hObs, hAct⟩ := ih w₁' loc'
    exact ⟨hRun, congrArg (List.cons (sys.obs w₁')) hObs,
      congrArg (List.cons (sys.policy loc)) hAct⟩

private theorem sumRunInr
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs)
    (n : Nat) (w₂ : World₂) (loc : Local) :
    let sys' := gaugeTransformedSys sys worldStep₂ obs₂
    (gaugeSumSys sys worldStep₂ obs₂).coupledRun n (Sum.inr w₂, loc) =
      (Sum.inr (sys'.coupledRun n (w₂, loc)).1, (sys'.coupledRun n (w₂, loc)).2) ∧
    (gaugeSumSys sys worldStep₂ obs₂).coupledObsTrace n (Sum.inr w₂, loc) =
      sys'.coupledObsTrace n (w₂, loc) ∧
    (gaugeSumSys sys worldStep₂ obs₂).coupledActTrace n (Sum.inr w₂, loc) =
      sys'.coupledActTrace n (w₂, loc) := by
  induction n generalizing w₂ loc with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    let w₂' := worldStep₂ w₂ (sys.policy loc)
    let loc' := sys.localUpdate loc (obs₂ w₂')
    obtain ⟨hRun, hObs, hAct⟩ := ih w₂' loc'
    exact ⟨hRun, congrArg (List.cons (obs₂ w₂')) hObs,
      congrArg (List.cons (sys.policy loc)) hAct⟩

/-- Direct state-level conjugacy of coupled `n`-step runs under a `GaugeConjugacy`. -/
theorem gaugeCoupledRunStateConj
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs)
    (g : GaugeConjugacy sys.worldStep sys.obs worldStep₂ obs₂)
    (w : World₁) (loc : Local) (n : Nat) :
    let sys' := gaugeTransformedSys sys worldStep₂ obs₂
    (sys'.coupledRun n (g.equiv.toFun w, loc)).1 =
      g.equiv.toFun (sys.coupledRun n (w, loc)).1 ∧
    (sys'.coupledRun n (g.equiv.toFun w, loc)).2 =
      (sys.coupledRun n (w, loc)).2 := by
  induction n generalizing w loc with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    let sys' := gaugeTransformedSys sys worldStep₂ obs₂
    let a := sys.policy loc
    let w₁' := sys.worldStep w a
    let loc₁' := sys.localUpdate loc (sys.obs w₁')
    have hStep : sys'.coupledStep (g.equiv.toFun w, loc) = (g.equiv.toFun w₁', loc₁') := by
      change (worldStep₂ (g.equiv.toFun w) a,
        sys.localUpdate loc (obs₂ (worldStep₂ (g.equiv.toFun w) a))) =
        (g.equiv.toFun w₁', sys.localUpdate loc (sys.obs w₁'))
      rw [g.stepConj w a, g.obsConj w₁']
    change (sys'.coupledRun n (sys'.coupledStep (g.equiv.toFun w, loc))).1 =
        g.equiv.toFun (sys.coupledRun n (w₁', loc₁')).1 ∧
      (sys'.coupledRun n (sys'.coupledStep (g.equiv.toFun w, loc))).2 =
        (sys.coupledRun n (w₁', loc₁')).2
    rw [hStep]
    exact ih w₁' loc₁'

/-- **Wall W1 — Gauge Plant Confounding (`gaugePlantConfoundingObsTraceEq`):**
If a gauge-transformed world `(worldStep₂, obs₂)` is conjugate to `(sys.worldStep, sys.obs)` via
a bijection `g.equiv` with `obs₂ (g.equiv.toFun w) = sys.obs w`, then:
1. `(Sum.inl w)` and `(Sum.inr (g.equiv.toFun w))` are `ObsTraceEq` inside `gaugeSumSys`;
2. the coupled `n`-step local revision trajectories are identical;
3. the coupled `n`-step observation traces and action traces are identical;
4. the latent world states remain `g.equiv`-conjugate at every step `n`;
5. by `CoupledEndogenousRevision.noCoupledAlarmSeparationOfTraceEq`, NO local alarm
   `alarm : Local → Bool` can separate the original and gauge-transformed worlds at any step `n`. -/
theorem gaugePlantConfoundingObsTraceEq
    {World₁ : Type uW₁} {World₂ : Type uW₂} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World₁ Local Act Obs)
    (worldStep₂ : World₂ → Act → World₂) (obs₂ : World₂ → Obs)
    (g : GaugeConjugacy sys.worldStep sys.obs worldStep₂ obs₂)
    (w : World₁) (loc : Local) (n : Nat) :
    let sumSys := gaugeSumSys sys worldStep₂ obs₂
    let sys' := gaugeTransformedSys sys worldStep₂ obs₂
    ObsTraceEq sumSys (Sum.inl w) (Sum.inr (g.equiv.toFun w)) ∧
    (sys.coupledRun n (w, loc)).2 = (sys'.coupledRun n (g.equiv.toFun w, loc)).2 ∧
    sys.coupledObsTrace n (w, loc) = sys'.coupledObsTrace n (g.equiv.toFun w, loc) ∧
    sys.coupledActTrace n (w, loc) = sys'.coupledActTrace n (g.equiv.toFun w, loc) ∧
    (sys'.coupledRun n (g.equiv.toFun w, loc)).1 =
      g.equiv.toFun (sys.coupledRun n (w, loc)).1 ∧
    (∀ alarm : Local → Bool,
      alarm (sys.coupledRun n (w, loc)).2 =
        alarm (sys'.coupledRun n (g.equiv.toFun w, loc)).2) := by
  let sumSys := gaugeSumSys sys worldStep₂ obs₂
  let sys' := gaugeTransformedSys sys worldStep₂ obs₂
  have hTrace : ObsTraceEq sumSys (Sum.inl w) (Sum.inr (g.equiv.toFun w)) := by
    intro word
    change sumSys.obs (word.foldl sumSys.worldStep (Sum.inl w)) =
      sumSys.obs (word.foldl sumSys.worldStep (Sum.inr (g.equiv.toFun w)))
    rw [foldlSumInl sys worldStep₂ obs₂ word w,
      foldlSumInr sys worldStep₂ obs₂ word (g.equiv.toFun w),
      gaugeConjugacyFoldl g word w]
    exact Eq.symm (g.obsConj (word.foldl sys.worldStep w))
  obtain ⟨_, _, hSumObs, hSumAct⟩ :=
    endogenousIndistinguishability sumSys hTrace loc n
  obtain ⟨hInlRun, hInlObs, hInlAct⟩ := sumRunInl sys worldStep₂ obs₂ n w loc
  obtain ⟨hInrRun, hInrObs, hInrAct⟩ := sumRunInr sys worldStep₂ obs₂ n (g.equiv.toFun w) loc
  obtain ⟨hStateConj, hLocEq⟩ := gaugeCoupledRunStateConj sys worldStep₂ obs₂ g w loc n
  refine ⟨hTrace, Eq.symm hLocEq, ?_, ?_, hStateConj, ?_⟩
  · exact Eq.trans (Eq.symm hInlObs) (Eq.trans hSumObs hInrObs)
  · exact Eq.trans (Eq.symm hInlAct) (Eq.trans hSumAct hInrAct)
  · intro alarm
    have hAlarm := noCoupledAlarmSeparationOfTraceEq sumSys hTrace alarm loc n
    have hLeft : (sumSys.coupledRun n (Sum.inl w, loc)).2 = (sys.coupledRun n (w, loc)).2 :=
      congrArg Prod.snd hInlRun
    have hRight : (sumSys.coupledRun n (Sum.inr (g.equiv.toFun w), loc)).2 =
        (sys'.coupledRun n (g.equiv.toFun w, loc)).2 :=
      congrArg Prod.snd hInrRun
    exact Eq.trans (Eq.symm (congrArg alarm hLeft))
      (Eq.trans hAlarm (congrArg alarm hRight))

/-- Same-carrier specialization of Wall W1: a self-gauge symmetry `g` of `sys` yields direct
`ObsTraceEq sys w (g.equiv.toFun w)` and alarm indistinguishability inside `sys` itself. -/
theorem gaugePlantConfoundingSameCarrier
    {World : Type uW} {Local : Type uL} {Act : Type uA} {Obs : Type uO}
    (sys : CoupledEndogenousSystem World Local Act Obs)
    (g : GaugeConjugacy sys.worldStep sys.obs sys.worldStep sys.obs)
    (w : World) (loc : Local) (n : Nat) :
    ObsTraceEq sys w (g.equiv.toFun w) ∧
    (∀ alarm : Local → Bool,
      alarm (sys.coupledRun n (w, loc)).2 =
        alarm (sys.coupledRun n (g.equiv.toFun w, loc)).2) := by
  have hTrace : ObsTraceEq sys w (g.equiv.toFun w) := by
    intro word
    rw [gaugeConjugacyFoldl g word w]
    exact Eq.symm (g.obsConj (word.foldl sys.worldStep w))
  exact ⟨hTrace, fun alarm => noCoupledAlarmSeparationOfTraceEq sys hTrace alarm loc n⟩

/-- Concrete nontrivial `Bool` witness of Wall W1: bit-flip gauge `not` swaps two distinct latent
worlds (`false ≠ true`) while leaving `obs` and all action-observation traces strictly identical. -/
theorem bitFlipGaugeWitness (loc : Bool) (n : Nat) :
    let sys : CoupledEndogenousSystem Bool Bool Bool Bool := {
      policy := fun l => l
      worldStep := fun w a => if a then !w else w
      obs := fun _ => false
      localUpdate := fun l _ => l
    }
    let flip : Bijection Bool Bool := {
      toFun := fun b => !b
      invFun := fun b => !b
      leftInv := fun b => by cases b <;> rfl
      rightInv := fun b => by cases b <;> rfl
    }
    flip.toFun false ≠ false ∧
    ObsTraceEq sys false (flip.toFun false) ∧
    (∀ alarm : Bool → Bool,
      alarm (sys.coupledRun n (false, loc)).2 =
        alarm (sys.coupledRun n (flip.toFun false, loc)).2) := by
  let sys : CoupledEndogenousSystem Bool Bool Bool Bool := {
    policy := fun l => l
    worldStep := fun w a => if a then !w else w
    obs := fun _ => false
    localUpdate := fun l _ => l
  }
  let flip : Bijection Bool Bool := {
    toFun := fun b => !b
    invFun := fun b => !b
    leftInv := fun b => by cases b <;> rfl
    rightInv := fun b => by cases b <;> rfl
  }
  let g : GaugeConjugacy sys.worldStep sys.obs sys.worldStep sys.obs := {
    equiv := flip
    stepConj := fun w a => by cases w <;> cases a <;> rfl
    obsConj := fun _ => rfl
  }
  obtain ⟨hTrace, hAlarm⟩ := gaugePlantConfoundingSameCarrier sys g false loc n
  exact ⟨fun h => Bool.noConfusion h, hTrace, hAlarm⟩

/-! ## 2. Controllable Chart Uniqueness -/

/-- A bijective chart `Φ` conjugates `(A, B)` to `(A_obs, B_obs)`. -/
def IsChartConj
    {X : Type uX} {Y : Type uY} {U : Type uU}
    (A : X → X) (B : U → X) (A_obs : Y → Y) (B_obs : U → Y)
    (Φ : Bijection X Y) : Prop :=
  (∀ x : X, Φ.toFun (A x) = A_obs (Φ.toFun x)) ∧
  (∀ u : U, Φ.toFun (B u) = B_obs u)

/-- A bijective stabilizer symmetry commutes with `A` and fixes the image of `B`. -/
def IsStabilizer
    {X : Type uX} {U : Type uU}
    (A : X → X) (B : U → X) (S : Bijection X X) : Prop :=
  (∀ x : X, S.toFun (A x) = A (S.toFun x)) ∧
  (∀ u : U, S.toFun (B u) = B u)

/-- The stabilizer of `(A, B)` is trivial if every bijective stabilizer is pointwise the identity. -/
def HasTrivialStabilizer
    {X : Type uX} {U : Type uU} (A : X → X) (B : U → X) : Prop :=
  ∀ S : Bijection X X, IsStabilizer A B S → ∀ x : X, S.toFun x = x

/-- **Controllable Chart Uniqueness (`trivialStabilizerUniqueChart`):**
If the bijective stabilizer `{S | (∀ x, S (A x) = A (S x)) ∧ (∀ u, S (B u) = B u)}` is trivial
(only `id`), then any two bijective charts `Φ₁, Φ₂` conjugating `(A, B)` to `(A_obs, B_obs)` agree
pointwise everywhere (`∀ x, Φ₁.toFun x = Φ₂.toFun x`). -/
theorem trivialStabilizerUniqueChart
    {X : Type uX} {Y : Type uY} {U : Type uU}
    (A : X → X) (B : U → X) (A_obs : Y → Y) (B_obs : U → Y)
    (hTriv : HasTrivialStabilizer A B)
    (Φ₁ Φ₂ : Bijection X Y)
    (h₁ : IsChartConj A B A_obs B_obs Φ₁)
    (h₂ : IsChartConj A B A_obs B_obs Φ₂) :
    ∀ x : X, Φ₁.toFun x = Φ₂.toFun x := by
  let S : Bijection X X := Bijection.comp (Bijection.symm Φ₂) Φ₁
  have hS : IsStabilizer A B S := by
    refine ⟨?_, ?_⟩
    · intro x
      change Φ₂.invFun (Φ₁.toFun (A x)) = A (Φ₂.invFun (Φ₁.toFun x))
      have hLeft : Φ₂.invFun (Φ₁.toFun (A x)) = Φ₂.invFun (A_obs (Φ₁.toFun x)) :=
        congrArg Φ₂.invFun (h₁.1 x)
      have hMid : A_obs (Φ₁.toFun x) = A_obs (Φ₂.toFun (Φ₂.invFun (Φ₁.toFun x))) :=
        congrArg A_obs (Eq.symm (Φ₂.rightInv (Φ₁.toFun x)))
      have hRight : Φ₂.invFun (A_obs (Φ₂.toFun (Φ₂.invFun (Φ₁.toFun x)))) =
          Φ₂.invFun (Φ₂.toFun (A (Φ₂.invFun (Φ₁.toFun x)))) :=
        congrArg Φ₂.invFun (Eq.symm (h₂.1 (Φ₂.invFun (Φ₁.toFun x))))
      exact Eq.trans hLeft
        (Eq.trans (congrArg Φ₂.invFun hMid)
          (Eq.trans hRight (Φ₂.leftInv (A (Φ₂.invFun (Φ₁.toFun x))))))
    · intro u
      change Φ₂.invFun (Φ₁.toFun (B u)) = B u
      have hEq : Φ₁.toFun (B u) = Φ₂.toFun (B u) := Eq.trans (h₁.2 u) (Eq.symm (h₂.2 u))
      exact Eq.trans (congrArg Φ₂.invFun hEq) (Φ₂.leftInv (B u))
  intro x
  have hId : Φ₂.invFun (Φ₁.toFun x) = x := hTriv S hS x
  exact Eq.trans (Eq.symm (Φ₂.rightInv (Φ₁.toFun x))) (congrArg Φ₂.toFun hId)

/-- Sharp converse: any non-identity bijective stabilizer induces a strictly distinct valid chart
for every valid chart `Φ`. -/
theorem nontrivialStabilizerBreaksChartUniqueness
    {X : Type uX} {Y : Type uY} {U : Type uU}
    (A : X → X) (B : U → X) (A_obs : Y → Y) (B_obs : U → Y)
    (Φ : Bijection X Y) (hΦ : IsChartConj A B A_obs B_obs Φ)
    (S : Bijection X X) (hS : IsStabilizer A B S)
    (x₀ : X) (hNe : S.toFun x₀ ≠ x₀) :
    let Φ' : Bijection X Y := Bijection.comp Φ S
    IsChartConj A B A_obs B_obs Φ' ∧ Φ'.toFun x₀ ≠ Φ.toFun x₀ := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    change Φ.toFun (S.toFun (A x)) = A_obs (Φ.toFun (S.toFun x))
    rw [hS.1 x]
    exact hΦ.1 (S.toFun x)
  · intro u
    change Φ.toFun (S.toFun (B u)) = B_obs u
    rw [hS.2 u]
    exact hΦ.2 u
  · intro hEq
    have hInv : Φ.invFun (Φ.toFun (S.toFun x₀)) = Φ.invFun (Φ.toFun x₀) :=
      congrArg Φ.invFun hEq
    have hSId : S.toFun x₀ = x₀ :=
      Eq.trans (Eq.symm (Φ.leftInv (S.toFun x₀))) (Eq.trans hInv (Φ.leftInv x₀))
    exact hNe hSId

/-- Exact necessary-and-sufficient characterization: given a chart `Φ₀` conjugating `(A, B)` to
`(A_obs, B_obs)`, the chart is unique iff the bijective stabilizer of `(A, B)` is trivial. -/
theorem uniqueChartIffTrivialStabilizer
    {X : Type uX} {Y : Type uY} {U : Type uU}
    (A : X → X) (B : U → X) (A_obs : Y → Y) (B_obs : U → Y)
    (Φ₀ : Bijection X Y) (h₀ : IsChartConj A B A_obs B_obs Φ₀) :
    (∀ Φ : Bijection X Y, IsChartConj A B A_obs B_obs Φ → ∀ x : X, Φ.toFun x = Φ₀.toFun x) ↔
    HasTrivialStabilizer A B := by
  constructor
  · intro hUniq S hS x
    let Φ' : Bijection X Y := Bijection.comp Φ₀ S
    have hΦ' : IsChartConj A B A_obs B_obs Φ' := by
      refine ⟨fun z => ?_, fun u => ?_⟩
      · change Φ₀.toFun (S.toFun (A z)) = A_obs (Φ₀.toFun (S.toFun z))
        rw [hS.1 z]
        exact h₀.1 (S.toFun z)
      · change Φ₀.toFun (S.toFun (B u)) = B_obs u
        rw [hS.2 u]
        exact h₀.2 u
    have hEq : Φ₀.toFun (S.toFun x) = Φ₀.toFun x := hUniq Φ' hΦ' x
    exact Eq.trans (Eq.symm (Φ₀.leftInv (S.toFun x)))
      (Eq.trans (congrArg Φ₀.invFun hEq) (Φ₀.leftInv x))
  · intro hTriv Φ hΦ x
    exact trivialStabilizerUniqueChart A B A_obs B_obs hTriv Φ Φ₀ hΦ h₀ x

/-- Abstract reachability generation from inputs `B u` via iterated dynamics `A`. -/
inductive GenSpan {X : Type uX} {U : Type uU} (A : X → X) (B : U → X) : X → Prop where
  | ofInput (u : U) : GenSpan A B (B u)
  | ofStep {x : X} : GenSpan A B x → GenSpan A B (A x)

/-- Reachability span kills every stabilizer symmetry on all reachable states. -/
theorem genSpanStabilizerFixed
    {X : Type uX} {U : Type uU}
    (A : X → X) (B : U → X) (S : Bijection X X)
    (hS : IsStabilizer A B S) :
    ∀ {x : X}, GenSpan A B x → S.toFun x = x
  | _, GenSpan.ofInput u => hS.2 u
  | _, GenSpan.ofStep hx => Eq.trans (hS.1 _) (congrArg A (genSpanStabilizerFixed A B S hS hx))

/-- If `(A, B)` generates the entire state carrier `X`, then the stabilizer is strictly trivial
(and hence any bijective chart is unique). -/
theorem genSpanTrivialStabilizer
    {X : Type uX} {U : Type uU}
    (A : X → X) (B : U → X) (hGen : ∀ x : X, GenSpan A B x) :
    HasTrivialStabilizer A B :=
  fun S hS x => genSpanStabilizerFixed A B S hS (hGen x)

/-! ## 3. Factored Lookup vs. a Flat List of Pairs, for Given Factors -/

/-- Factored compositional atlas storing independent factor banks `A_Φ` and `A_Ψ`. -/
structure FactoredAtlas (α : Type uα) (β : Type uβ) where
  leftBank : List α
  rightBank : List β

/-- Populate a factored atlas from a list of encountered `(φ, ψ)` pairs. -/
def populateAtlas {α : Type uα} {β : Type uβ} (encounters : List (α × β)) : FactoredAtlas α β where
  leftBank := encounters.map Prod.fst
  rightBank := encounters.map Prod.snd

/-- Membership predicate for a flat monolithic bank. -/
def flatBankHit {α : Type uα} {β : Type uβ} (bank : List (α × β)) (p : α × β) : Prop :=
  p ∈ bank

/-- Membership predicate for a factored compositional atlas (`A_Φ × A_Ψ`). -/
def atlasHit {α : Type uα} {β : Type uβ} (atlas : FactoredAtlas α β) (p : α × β) : Prop :=
  p.1 ∈ atlas.leftBank ∧ p.2 ∈ atlas.rightBank

/-- Constructive `Bool` membership lookup on a list with `DecidableEq`. -/
def listContains {γ : Type uX} [DecidableEq γ] (xs : List γ) (x : γ) : Bool :=
  match xs with
  | [] => false
  | y :: ys =>
    match decEq x y with
    | isTrue _ => true
    | isFalse _ => listContains ys x

/-- Exact correctness of `listContains` (zero `propext`). -/
theorem listContains_eq_true_iff {γ : Type uX} [DecidableEq γ] (xs : List γ) (x : γ) :
    listContains xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact False.elim (Bool.noConfusion h)
    · intro h; cases h
  | cons y ys ih =>
    change (match decEq x y with | isTrue _ => true | isFalse _ => listContains ys x) = true ↔
      x ∈ y :: ys
    cases decEq x y with
    | isTrue hEq =>
      subst hEq
      exact ⟨fun _ => List.Mem.head ys, fun _ => rfl⟩
    | isFalse hNe =>
      constructor
      · intro h
        exact List.Mem.tail y (ih.mp h)
      · intro h
        cases h with
        | head => exact False.elim (hNe rfl)
        | tail _ hTail => exact ih.mpr hTail

/-- Zero-axiom constructive membership image lemma (avoids `propext`/`Quot.sound` from stdlib
`List.mem_map_of_mem`). -/
private theorem memMapOfMem {γ : Type uX} {δ : Type uY} (f : γ → δ) {a : γ} :
    ∀ {xs : List γ}, a ∈ xs → f a ∈ xs.map f
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (memMapOfMem f h)

/-- Any factored lookup finds every composition whose individual factors appeared in any two
separate encounters. -/
theorem axisEncountersCoverProduct
    {α : Type uα} {β : Type uβ}
    (encounters : List (α × β)) (p : α × β)
    (hLeft : ∃ ψ : β, (p.1, ψ) ∈ encounters)
    (hRight : ∃ φ : α, (φ, p.2) ∈ encounters) :
    atlasHit (populateAtlas encounters) p := by
  obtain ⟨ψ, hL⟩ := hLeft
  obtain ⟨φ, hR⟩ := hRight
  exact ⟨memMapOfMem Prod.fst (a := (p.1, ψ)) hL, memMapOfMem Prod.snd (a := (φ, p.2)) hR⟩

/-- The three single-factor encounters `(φ₀, ψ₀), (φ₁, ψ₀), (φ₀, ψ₁)`. -/
def singleFactorEncounters {α : Type uα} {β : Type uβ}
    (φ₀ φ₁ : α) (ψ₀ ψ₁ : β) : List (α × β) :=
  [(φ₀, ψ₀), (φ₁, ψ₀), (φ₀, ψ₁)]

/-- **Factored Lookup vs. a Flat List of Pairs (`compositionalAtlasStrictlyBeatsFlatBank`):**
Let every case be a given pair of factors, with `φ₀ ≠ φ₁` and `ψ₀ ≠ ψ₁`, and fill both stores from
`[(φ₀, ψ₀), (φ₁, ψ₀), (φ₀, ψ₁)]`. A factored hit means that both factors are listed. Then:
1. both stores hit every encountered pair;
2. the factored store hits the unseen pair `(φ₁, ψ₁)`;
3. no list that contains only those three pairs contains `(φ₁, ψ₁)`.
Whether the unseen pair behaves well is not part of a hit. -/
theorem compositionalAtlasStrictlyBeatsFlatBank
    {α : Type uα} {β : Type uβ}
    (φ₀ φ₁ : α) (ψ₀ ψ₁ : β)
    (hφ : φ₀ ≠ φ₁) (hψ : ψ₀ ≠ ψ₁) :
    let encounters := singleFactorEncounters φ₀ φ₁ ψ₀ ψ₁
    let atlas := populateAtlas encounters
    (∀ p : α × β, p ∈ encounters → flatBankHit encounters p ∧ atlasHit atlas p) ∧
    atlasHit atlas (φ₁, ψ₁) ∧
    ¬ flatBankHit encounters (φ₁, ψ₁) ∧
    (∀ bank : List (α × β), (∀ p : α × β, p ∈ bank → p ∈ encounters) →
      ¬ flatBankHit bank (φ₁, ψ₁)) := by
  let encounters := singleFactorEncounters φ₀ φ₁ ψ₀ ψ₁
  let atlas := populateAtlas encounters
  have hMiss : ¬ flatBankHit encounters (φ₁, ψ₁) := by
    intro hMem
    have memCons : ∀ {γ : Type _} {x y : γ} {ys : List γ}, x ∈ y :: ys → x = y ∨ x ∈ ys := by
      intro _ _ _ _ h
      cases h with
      | head => exact Or.inl rfl
      | tail _ ht => exact Or.inr ht
    cases memCons hMem with
    | inl hEq => exact hφ (Eq.symm (congrArg Prod.fst hEq))
    | inr h1 =>
      cases memCons h1 with
      | inl hEq => exact hψ (Eq.symm (congrArg Prod.snd hEq))
      | inr h2 =>
        cases memCons h2 with
        | inl hEq => exact hφ (Eq.symm (congrArg Prod.fst hEq))
        | inr h3 => cases h3
  have hHit : atlasHit atlas (φ₁, ψ₁) :=
    axisEncountersCoverProduct encounters (φ₁, ψ₁)
      ⟨ψ₀, List.Mem.tail (φ₀, ψ₀) (List.Mem.head [(φ₀, ψ₁)])⟩
      ⟨φ₀, List.Mem.tail (φ₀, ψ₀) (List.Mem.tail (φ₁, ψ₀) (List.Mem.head []))⟩
  refine ⟨?_, hHit, hMiss, fun bank hSub hIn => hMiss (hSub (φ₁, ψ₁) hIn)⟩
  intro p hMem
  exact ⟨hMem, ⟨memMapOfMem Prod.fst hMem, memMapOfMem Prod.snd hMem⟩⟩

/-- Concrete `Bool × Bool` witness of factored lookup, with the lookups computed. -/
theorem compositionalAtlasBoolWitness :
    let encounters := singleFactorEncounters false true false true
    let atlas := populateAtlas encounters
    atlasHit atlas (true, true) ∧
    ¬ flatBankHit encounters (true, true) ∧
    (listContains atlas.leftBank true && listContains atlas.rightBank true) = true ∧
    listContains encounters (true, true) = false := by
  let encounters := singleFactorEncounters false true false true
  let atlas := populateAtlas encounters
  obtain ⟨_, hHit, hMiss, _⟩ :=
    compositionalAtlasStrictlyBeatsFlatBank false true false true
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
  exact ⟨hHit, hMiss, rfl, rfl⟩

end Dao.Core.Structure.GaugeAndCompositionalAtlas
