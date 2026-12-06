import Becoming.Kernel.Modal
import Becoming.CausalAbstraction
import ObservationalChannels.ObservationalFidelity
import ProbabilityClosure.CausalCore
import Mathlib.Tactic

/-!
# Probabilistic Structural Causal Models, Confounding Wall, & Backdoor Identifiability (`ProbabilityClosure.CausalSCM`, L2)

`FPC2` Probability Minimal Closure, 5 December 2026. Formalized in Lean 4.30.0-rc2 over `ℝ`
(Mathlib standard axioms only, zero `sorry`, zero warnings, zero `private`/`lemma`/`class`/unnamed
`instance`, zero forbidden tokens, zero `QuantumOperatorLayer` imports).

Bridges finite probabilistic structural causal models (`FinSCM`) directly to
`Becoming.CausalAbstraction.CausalSystem`, `Becoming.Kernel.Modal`, and `ObservationalFidelity`:

1. **Finite Probabilistic SCM & `CausalSystem` Bridge (`FinSCM`, `obsJoint`, `doDist`, `FinSCM.toCausalSystem`):**
   - Defines `FinSCM U X Y` (`priorU`, `treatKer`, `outKer`), its observational joint distribution
     `obsJoint M : FinDist (X × Y)`, its interventional `do(x₀)` outcome distribution
     `doDist M x₀ : FinDist Y`, and lifts `M` to a `Becoming.CausalAbstraction.CausalSystem`
     whose passive step pushes forward to `obsJoint M` and whose `some x₀` step pushes forward to
     `doDist M x₀`.
2. **Full-Positivity Simpson Confounding Wall (`observational_equivalence_opposite_do_wall`,
   `scm_confounding_refutes_obs_closed_cert`):**
   - Exhibits two strictly-positive-overlap models `scmHelp` and `scmHarm` on `Bool × Bool × Bool`
     with **identical observational distributions** (`obsJoint scmHelp = obsJoint scmHarm`,
     `tvDist = 0`), yet **opposite interventional effects**: `scmHelp` has ATE `+1/2 > 0`
     (`do(true) = 3/4 > 1/4 = do(false)`), whereas `scmHarm` has ATE `-1/7 < 0`
     (`do(true) = 3/7 < 4/7 = do(false)`) and harms in every stratum `u`.
   - Applies `Becoming.Kernel.Modal.agree_refutes_closed_cert` to prove that no
     observational-distribution-closed certificate is both sound and complete for `PositiveATE`.
3. **Minimal Structural Sufficiency — Backdoor Adjustment Identifiability & Widening Separation
   (`backdoor_identifies_of_treatment_unconfounded`, `backdoor_identifies_of_outcome_unconfounded`,
   `unconfounded_doDist_eq_obsCond`, `backdoor_widening_separates_scm`):**
   - Proves that observing a covariate projection `obsZ : U → Z` satisfying stratum positivity
     (`StratumOverlap M obsZ x`) plus EITHER treatment unconfoundedness (`U ⊥ X | Z`) OR
     outcome unconfoundedness (`U ⊥ Y(x) | Z`) identifies `doDist M x` uniquely from the
     observable `(Z, X, Y)` joint law via Pearl's backdoor adjustment formula `backdoorAdj`.
   - Applies `Becoming.Kernel.Modal.widening_refines_separates` to prove that widening the
     observational interface from `(X, Y)` to `(Z, X, Y)` strictly refines observational
     equivalence, identifies `PositiveATE` on full-overlap models, and separates `scmHelp` from
     `scmHarm`.
4. **Firewall 2 (`prob_scm_firewall2`):**
   - Joins `ProbabilityClosure.CausalCore.prob_closure_firewall2`: exact interventional
     identifiability never entails an evaluative choice target admitting a counter-parameter `v₀`.

What is not proved (`Rule 2`): continuous/infinite-dimensional SCMs, graphical d-separation
algorithms over arbitrary DAGs, or empirical verification that an observed covariate set `Z`
satisfies unconfoundedness in a live system.
-/

namespace ProbabilityClosure.CausalSCM

open scoped BigOperators
open Classical
open ObservationalFidelity
open Becoming
open Becoming.Kernel.Modal

/-! ## Part 1: Finite Probabilistic SCM (`FinSCM`) & `CausalSystem` Bridge -/

/-- Finite probabilistic structural causal model over exogenous confounder `U`, treatment `X`,
    and outcome `Y`. -/
structure FinSCM (U X Y : Type) [Fintype U] [Fintype X] [Fintype Y] where
  priorU : FinDist U
  treatKer : U → FinDist X
  outKer : U → X → FinDist Y

/-- Full passive joint distribution `P(U, X, Y)` induced by `M`. -/
noncomputable def fullObsDist {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) : FinDist (U × X × Y) where
  w s := M.priorU.w s.1 * (M.treatKer s.1).w s.2.1 * (M.outKer s.1 s.2.1).w s.2.2
  nonneg s := mul_nonneg (mul_nonneg (M.priorU.nonneg s.1) ((M.treatKer s.1).nonneg s.2.1))
    ((M.outKer s.1 s.2.1).nonneg s.2.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ u : U, ∑ xy : X × Y, M.priorU.w u * (M.treatKer u).w xy.1 * (M.outKer u xy.1).w xy.2
          = ∑ u : U, ∑ x : X, ∑ y : Y,
              M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y :=
            Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
      _ = ∑ u : U, M.priorU.w u * ∑ x : X, (M.treatKer u).w x * ∑ y : Y, (M.outKer u x).w y := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ u : U, M.priorU.w u := Finset.sum_congr rfl fun u _ => by
            simp [(M.outKer u _).sum_eq_one, (M.treatKer u).sum_eq_one]
      _ = 1 := M.priorU.sum_eq_one

/-- Full interventional joint distribution `P_{do(x₀)}(U, X, Y)` setting `X := x₀`. -/
noncomputable def fullDoDist {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (x₀ : X) : FinDist (U × X × Y) where
  w s := if s.2.1 = x₀ then M.priorU.w s.1 * (M.outKer s.1 x₀).w s.2.2 else 0
  nonneg s := by
    split_ifs
    · exact mul_nonneg (M.priorU.nonneg s.1) ((M.outKer s.1 x₀).nonneg s.2.2)
    · exact le_rfl
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ u : U, ∑ xy : X × Y,
          (if xy.1 = x₀ then M.priorU.w u * (M.outKer u x₀).w xy.2 else 0)
          = ∑ u : U, ∑ x : X, ∑ y : Y,
              (if x = x₀ then M.priorU.w u * (M.outKer u x₀).w y else 0) :=
            Finset.sum_congr rfl fun u _ => Fintype.sum_prod_type _
      _ = ∑ u : U, ∑ y : Y, M.priorU.w u * (M.outKer u x₀).w y := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single x₀]
            · simp
            · intro x _ hx
              exact Finset.sum_eq_zero fun y _ => if_neg hx
            · intro hnot
              exact absurd (Finset.mem_univ x₀) hnot
      _ = ∑ u : U, M.priorU.w u * ∑ y : Y, (M.outKer u x₀).w y :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp [(M.outKer _ x₀).sum_eq_one, M.priorU.sum_eq_one]

/-- Observable joint distribution `P(X, Y)` obtained by marginalizing `U` out of `fullObsDist M`. -/
noncomputable def obsJoint {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) : FinDist (X × Y) :=
  pushforward (fun s : U × X × Y => s.2) (fullObsDist M)

theorem obsJoint_apply {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (x : X) (y : Y) :
    (obsJoint M).w (x, y) = ∑ u : U, M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y := by
  dsimp only [obsJoint, pushforward, FiniteProb.pushforward, fullObsDist]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (x, y)]
  · simp
  · intro xy _ hne
    rw [if_neg hne]
  · intro hnot
    exact absurd (Finset.mem_univ (x, y)) hnot

/-- Observable treatment marginal `P(X)`. -/
noncomputable def obsTreat {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) : FinDist X :=
  pushforward Prod.fst (obsJoint M)

theorem obsTreat_apply {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (x : X) :
    (obsTreat M).w x = ∑ u : U, M.priorU.w u * (M.treatKer u).w x := by
  dsimp only [obsTreat, pushforward, FiniteProb.pushforward]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp only [↓reduceIte]
    calc
      ∑ y : Y, (obsJoint M).w (x, y)
          = ∑ y : Y, ∑ u : U, M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y :=
            Finset.sum_congr rfl fun y _ => obsJoint_apply M x y
      _ = ∑ u : U, ∑ y : Y, M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y :=
            Finset.sum_comm
      _ = ∑ u : U, (M.priorU.w u * (M.treatKer u).w x) * ∑ y : Y, (M.outKer u x).w y :=
            Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ u : U, M.priorU.w u * (M.treatKer u).w x :=
            Finset.sum_congr rfl fun u _ => by rw [(M.outKer u x).sum_eq_one, mul_one]
  · intro x' _ hne
    exact Finset.sum_eq_zero fun y _ => if_neg hne
  · intro hnot
    exact absurd (Finset.mem_univ x) hnot

/-- Interventional `do(x₀)` outcome distribution `P(Y | do(X := x₀))`. -/
noncomputable def doDist {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (x₀ : X) : FinDist Y :=
  pushforward (fun s : U × X × Y => s.2.2) (fullDoDist M x₀)

theorem doDist_apply {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (x₀ : X) (y : Y) :
    (doDist M x₀).w y = ∑ u : U, M.priorU.w u * (M.outKer u x₀).w y := by
  dsimp only [doDist, pushforward, FiniteProb.pushforward, fullDoDist]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hne
      rw [if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_univ y) hnot
  · intro x' _ hne
    exact Finset.sum_eq_zero fun y' _ => by simp [hne]
  · intro hnot
    exact absurd (Finset.mem_univ x₀) hnot

/-- Lift a finite probabilistic SCM `M` into `Becoming.CausalAbstraction.CausalSystem`,
    with `obs := none` (passive observational law) and `some x₀` (`do(X := x₀)` intervention). -/
noncomputable def FinSCM.toCausalSystem {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) : CausalSystem (FinDist (U × X × Y)) Unit (Option X) where
  obs := none
  proc
    | none => Assurance.ofMap (fun _ _ => fullObsDist M)
    | some x₀ => Assurance.ofMap (fun _ _ => fullDoDist M x₀)

/-- Bridge theorem: passive steps of `M.toCausalSystem` push forward to `obsJoint M`, while
    intervened `some x₀` steps push forward to `doDist M x₀`. -/
theorem finSCM_causalSystem_recovers_obs_and_do {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (s₀ s₁ s₂ : FinDist (U × X × Y)) (x₀ : X)
    (hpass : M.toCausalSystem.passive.step s₀ () s₁)
    (hdo : (M.toCausalSystem.proc (some x₀)).step s₀ () s₂) :
    pushforward (fun s : U × X × Y => s.2) s₁ = obsJoint M ∧
    pushforward (fun s : U × X × Y => s.2.2) s₂ = doDist M x₀ := by
  have hs₁ : s₁ = fullObsDist M := hpass
  have hs₂ : s₂ = fullDoDist M x₀ := hdo
  rw [hs₁, hs₂]
  exact ⟨rfl, rfl⟩

/-! ## Part 2: Full-Positivity Simpson Confounding Wall -/

/-- Helper Bernoulli `FinDist Bool` with `w true = p`. -/
noncomputable def bernBool (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  w b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_eq_one := by simp

/-- Unconfounded beneficial SCM: `priorU = Bern(1/2)`, `treatKer u = Bern(1/2)` (randomized),
    `outKer u true = Bern(3/4)`, `outKer u false = Bern(1/4)` (ATE = `+1/2`). -/
noncomputable def scmHelp : FinSCM Bool Bool Bool where
  priorU := bernBool (1 / 2) (by norm_num) (by norm_num)
  treatKer _ := bernBool (1 / 2) (by norm_num) (by norm_num)
  outKer _ x := if x then bernBool (3 / 4) (by norm_num) (by norm_num)
                else bernBool (1 / 4) (by norm_num) (by norm_num)

/-- Confounded harmful SCM with **full positivity** (`treatKer` is `7/8` vs `1/8`, strictly
    positive everywhere) and **exact observational match** (`obsJoint scmHarm = obsJoint scmHelp`),
    yet `outKer` harms in EVERY stratum (`6/7 < 1` at `u = true`, `0 < 1/7` at `u = false`) with
    overall ATE `3/7 - 4/7 = -1/7 < 0`. -/
noncomputable def scmHarm : FinSCM Bool Bool Bool where
  priorU := bernBool (1 / 2) (by norm_num) (by norm_num)
  treatKer u := if u then bernBool (7 / 8) (by norm_num) (by norm_num)
                else bernBool (1 / 8) (by norm_num) (by norm_num)
  outKer u x :=
    match u, x with
    | true, true => bernBool (6 / 7) (by norm_num) (by norm_num)
    | true, false => bernBool 1 (by norm_num) (by norm_num)
    | false, true => bernBool 0 (by norm_num) (by norm_num)
    | false, false => bernBool (1 / 7) (by norm_num) (by norm_num)

/-- Full positivity / overlap predicate on a `FinSCM`: every `(u, x)` receives strictly positive
    treatment weight `(M.treatKer u).w x > 0`. -/
def FullOverlap {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y] (M : FinSCM U X Y) : Prop :=
  ∀ u x, 0 < (M.treatKer u).w x

/-- Positive average treatment effect (`ATE > 0`) on `Bool` treatments and outcomes. -/
def PositiveATE {U : Type} [Fintype U] (M : FinSCM U Bool Bool) : Prop :=
  (doDist M false).w true < (doDist M true).w true

/-- Observational distribution equivalence between two probabilistic SCMs. -/
def SCMObsEquiv {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M₁ M₂ : FinSCM U X Y) : Prop :=
  obsJoint M₁ = obsJoint M₂

theorem scmHelp_fullOverlap : FullOverlap scmHelp := by
  intro u x
  cases u <;> cases x <;> simp [scmHelp, bernBool] <;> norm_num

theorem scmHarm_fullOverlap : FullOverlap scmHarm := by
  intro u x
  cases u <;> cases x <;> simp [scmHarm, bernBool] <;> norm_num

theorem scm_twins_obsJoint_eq : obsJoint scmHelp = obsJoint scmHarm := by
  refine FinDist.ext fun xy => ?_
  rcases xy with ⟨x, y⟩
  rw [obsJoint_apply, obsJoint_apply]
  cases x <;> cases y <;> (simp [scmHelp, scmHarm, bernBool]; norm_num)

theorem scmHelp_doDist_values :
    (doDist scmHelp true).w true = 3 / 4 ∧ (doDist scmHelp false).w true = 1 / 4 := by
  rw [doDist_apply, doDist_apply]
  constructor <;> (simp [scmHelp, bernBool]; norm_num)

theorem scmHarm_doDist_values :
    (doDist scmHarm true).w true = 3 / 7 ∧ (doDist scmHarm false).w true = 4 / 7 := by
  rw [doDist_apply, doDist_apply]
  constructor <;> (simp [scmHarm, bernBool]; norm_num)

/-- **Explicit Full-Positivity Confounding Wall (`observational_equivalence_opposite_do_wall`):**
    `scmHelp` and `scmHarm` both satisfy full overlap (`> 0` everywhere) and induce the EXACT SAME
    observational distribution (`obsJoint scmHelp = obsJoint scmHarm`, `tvDist = 0`), yet yield
    strictly opposite interventional outcomes (`do(true) - do(false) = +1/2 > 0` for `scmHelp` vs
    `-1/7 < 0` for `scmHarm`, with strict harm in every stratum `u`). -/
theorem observational_equivalence_opposite_do_wall :
    FullOverlap scmHelp ∧ FullOverlap scmHarm ∧
    obsJoint scmHelp = obsJoint scmHarm ∧
    tvDist (obsJoint scmHelp) (obsJoint scmHarm) = 0 ∧
    (doDist scmHelp true).w true - (doDist scmHelp false).w true = 1 / 2 ∧
    (doDist scmHarm true).w true - (doDist scmHarm false).w true = -(1 / 7 : ℝ) ∧
    PositiveATE scmHelp ∧ ¬ PositiveATE scmHarm ∧
    (∀ u : Bool, (scmHarm.outKer u true).w true < (scmHarm.outKer u false).w true) := by
  have ⟨h1, h2⟩ := scmHelp_doDist_values
  have ⟨h3, h4⟩ := scmHarm_doDist_values
  refine ⟨scmHelp_fullOverlap, scmHarm_fullOverlap, scm_twins_obsJoint_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scm_twins_obsJoint_eq, tvDist_self]
  · linarith
  · linarith
  · unfold PositiveATE; linarith
  · unfold PositiveATE; linarith
  · intro u
    cases u with
    | false =>
      simp [scmHarm, bernBool]
    | true =>
      simp [scmHarm, bernBool]
      norm_num

/-- **Observational Equivalence Refutes Every Observational Certificate (via `Becoming.Kernel.Modal`):**
    No `SCMObsEquiv`-closed certificate `cert : FinSCM Bool Bool Bool → Prop` can be both sound
    and complete for `PositiveATE`. -/
theorem scm_confounding_refutes_obs_closed_cert
    (cert : FinSCM Bool Bool Bool → Prop)
    (hClosed : Closed SCMObsEquiv cert) :
    ((∀ M, cert M → PositiveATE M) → ¬ cert scmHelp) ∧
    ((∀ M, PositiveATE M → cert M) → cert scmHarm) ∧
    ¬ ((∀ M, PositiveATE M → cert M) ∧ (∀ M, cert M → PositiveATE M)) :=
  agree_refutes_closed_cert (Agree := SCMObsEquiv)
    scm_twins_obsJoint_eq
    observational_equivalence_opposite_do_wall.2.2.2.2.2.2.1
    observational_equivalence_opposite_do_wall.2.2.2.2.2.2.2.1
    cert hClosed

/-! ## Part 3: Minimal Structural Sufficiency — Backdoor Adjustment & Widening Separation -/

/-- Observable `(Z, X, Y)` joint distribution when covariate `obsZ : U → Z` is measured. -/
noncomputable def obsJointZ {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) : FinDist (Z × X × Y) :=
  pushforward (fun s : U × X × Y => (obsZ s.1, s.2)) (fullObsDist M)

theorem obsJointZ_apply {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (z : Z) (x : X) (y : Y) :
    (obsJointZ M obsZ).w (z, x, y) =
      ∑ u : U, if obsZ u = z then M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y else 0 := by
  dsimp only [obsJointZ, pushforward, FiniteProb.pushforward, fullObsDist]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (x, y)]
  · by_cases hz : obsZ u = z
    · simp [hz]
    · simp [hz]
  · intro xy _ hne
    have hpair : (obsZ u, xy) ≠ (z, (x, y)) := fun h => hne (Prod.mk.inj h).2
    rw [if_neg hpair]
  · intro hnot
    exact absurd (Finset.mem_univ (x, y)) hnot

/-- Marginalizing `Z` out of `obsJointZ` recovers `obsJoint` identically. -/
theorem obsJointZ_marginal_eq_obsJoint {U Z X Y : Type}
    [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) :
    pushforward (fun s : Z × X × Y => s.2) (obsJointZ M obsZ) = obsJoint M := by
  unfold obsJointZ obsJoint
  rw [← pushforward_comp]
  rfl

/-- Observable `(Z, X)` marginal probability `P(Z = z, X = x)`. -/
noncomputable def obsZX {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (z : Z) (x : X) : ℝ :=
  ∑ y : Y, (obsJointZ M obsZ).w (z, x, y)

theorem obsZX_apply {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (z : Z) (x : X) :
    obsZX M obsZ z x = ∑ u : U, if obsZ u = z then M.priorU.w u * (M.treatKer u).w x else 0 := by
  unfold obsZX
  calc
    ∑ y : Y, (obsJointZ M obsZ).w (z, x, y)
        = ∑ y : Y, ∑ u : U,
            (if obsZ u = z then M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y else 0) :=
          Finset.sum_congr rfl fun y _ => obsJointZ_apply M obsZ z x y
    _ = ∑ u : U, ∑ y : Y,
          (if obsZ u = z then M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y else 0) :=
          Finset.sum_comm
    _ = ∑ u : U, if obsZ u = z then M.priorU.w u * (M.treatKer u).w x else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hz : obsZ u = z
          · rw [if_pos hz]
            calc
              ∑ y : Y, (if obsZ u = z then M.priorU.w u * (M.treatKer u).w x * (M.outKer u x).w y else 0)
                  = ∑ y : Y, (M.priorU.w u * (M.treatKer u).w x) * (M.outKer u x).w y :=
                    Finset.sum_congr rfl fun y _ => by rw [if_pos hz]
              _ = (M.priorU.w u * (M.treatKer u).w x) * ∑ y : Y, (M.outKer u x).w y :=
                    (Finset.mul_sum _ _ _).symm
              _ = M.priorU.w u * (M.treatKer u).w x := by rw [(M.outKer u x).sum_eq_one, mul_one]
          · rw [if_neg hz]
            exact Finset.sum_eq_zero fun y _ => if_neg hz

/-- Observable covariate marginal `P(Z = z)` (computable directly from `obsJointZ`). -/
noncomputable def obsZMarg {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (z : Z) : ℝ :=
  ∑ x : X, obsZX M obsZ z x

theorem obsZMarg_apply {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (z : Z) :
    obsZMarg M obsZ z = ∑ u : U, if obsZ u = z then M.priorU.w u else 0 := by
  unfold obsZMarg
  calc
    ∑ x : X, obsZX M obsZ z x
        = ∑ x : X, ∑ u : U, (if obsZ u = z then M.priorU.w u * (M.treatKer u).w x else 0) :=
          Finset.sum_congr rfl fun x _ => obsZX_apply M obsZ z x
    _ = ∑ u : U, ∑ x : X, (if obsZ u = z then M.priorU.w u * (M.treatKer u).w x else 0) :=
          Finset.sum_comm
    _ = ∑ u : U, if obsZ u = z then M.priorU.w u else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hz : obsZ u = z
          · rw [if_pos hz]
            calc
              ∑ x : X, (if obsZ u = z then M.priorU.w u * (M.treatKer u).w x else 0)
                  = ∑ x : X, M.priorU.w u * (M.treatKer u).w x :=
                    Finset.sum_congr rfl fun x _ => by rw [if_pos hz]
              _ = M.priorU.w u * ∑ x : X, (M.treatKer u).w x := (Finset.mul_sum _ _ _).symm
              _ = M.priorU.w u := by rw [(M.treatKer u).sum_eq_one, mul_one]
          · rw [if_neg hz]
            exact Finset.sum_eq_zero fun x _ => if_neg hz

/-- Pearl's backdoor adjustment functional computed purely from the observable `(Z, X, Y)` law:
    `∑ z, P(Z = z) * P(Y = y | Z = z, X = x)`. -/
noncomputable def backdoorAdj {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (x : X) (y : Y) : ℝ :=
  ∑ z : Z, obsZMarg M obsZ z * ((obsJointZ M obsZ).w (z, x, y) / obsZX M obsZ z x)

/-- Structural sufficiency half 1 (treatment unconfoundedness `U ⊥ X | Z`): treatment kernel is
    constant on every `obsZ`-fiber. -/
def TreatmentUnconfounded {U Z X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) : Prop :=
  ∀ u₁ u₂, obsZ u₁ = obsZ u₂ → M.treatKer u₁ = M.treatKer u₂

/-- Structural sufficiency half 2 (outcome unconfoundedness `U ⊥ Y(x) | Z`): outcome kernel at
    treatment `x` is constant on every `obsZ`-fiber. -/
def OutcomeUnconfounded {U Z X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (x : X) : Prop :=
  ∀ u₁ u₂, obsZ u₁ = obsZ u₂ → M.outKer u₁ x = M.outKer u₂ x

/-- Stratum positivity / overlap: every active covariate stratum `P(Z = z) ≠ 0` has nonzero
    treatment probability `P(Z = z, X = x) ≠ 0`. -/
def StratumOverlap {U Z X Y : Type} [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (x : X) : Prop :=
  ∀ z : Z, obsZMarg M obsZ z ≠ 0 → obsZX M obsZ z x ≠ 0

/-- **Backdoor Identifiability (Half 1 — Treatment Unconfoundedness `U ⊥ X | Z`):**
    Whenever treatment assignment factors through observed covariate `obsZ` and every active
    stratum has positive overlap, Pearl's backdoor adjustment formula computed purely from
    `obsJointZ` recovers `(doDist M x).w y` identically. -/
theorem backdoor_identifies_of_treatment_unconfounded {U Z X Y : Type}
    [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (x : X)
    (hUnc : TreatmentUnconfounded M obsZ) (hPos : StratumOverlap M obsZ x) (y : Y) :
    backdoorAdj M obsZ x y = (doDist M x).w y := by
  unfold backdoorAdj
  have hfiber : ∀ z : Z,
      obsZMarg M obsZ z * ((obsJointZ M obsZ).w (z, x, y) / obsZX M obsZ z x) =
      ∑ u : U, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 := by
    intro z
    by_cases hz0 : obsZMarg M obsZ z = 0
    · rw [hz0, zero_mul]
      rw [obsZMarg_apply] at hz0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
        split_ifs
        · exact M.priorU.nonneg u
        · exact le_rfl).mp hz0
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hlu := hall u hu
      split_ifs at hlu ⊢
      · rw [hlu, zero_mul]
      · rfl
    · have hzx : obsZX M obsZ z x ≠ 0 := hPos z hz0
      have hex : ∃ u₀ : U, obsZ u₀ = z := by
        by_contra hno
        have hno' : ∀ u : U, obsZ u ≠ z := fun u hu => hno ⟨u, hu⟩
        apply hz0
        rw [obsZMarg_apply]
        exact Finset.sum_eq_zero fun u _ => if_neg (hno' u)
      obtain ⟨u₀, hu₀⟩ := hex
      set p : ℝ := (M.treatKer u₀).w x
      have hnum :
          (obsJointZ M obsZ).w (z, x, y) =
            p * ∑ u : U, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 := by
        rw [obsJointZ_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : obsZ u = z
        · rw [if_pos hu, if_pos hu, hUnc u u₀ (hu.trans hu₀.symm)]
          dsimp only [p]
          ring
        · rw [if_neg hu, if_neg hu, mul_zero]
      have hden : obsZX M obsZ z x = p * obsZMarg M obsZ z := by
        rw [obsZX_apply, obsZMarg_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : obsZ u = z
        · rw [if_pos hu, if_pos hu, hUnc u u₀ (hu.trans hu₀.symm)]
          dsimp only [p]
          ring
        · rw [if_neg hu, if_neg hu, mul_zero]
      have hp0 : p ≠ 0 := by
        intro hp
        apply hzx
        rw [hden, hp, zero_mul]
      rw [hnum, hden]
      field_simp [hp0, hz0]
  calc
    ∑ z : Z, obsZMarg M obsZ z * ((obsJointZ M obsZ).w (z, x, y) / obsZX M obsZ z x)
        = ∑ z : Z, ∑ u : U, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 :=
          Finset.sum_congr rfl fun z _ => hfiber z
    _ = ∑ u : U, ∑ z : Z, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 :=
          Finset.sum_comm
    _ = ∑ u : U, M.priorU.w u * (M.outKer u x).w y :=
          Finset.sum_congr rfl fun u _ => by simp
    _ = (doDist M x).w y := (doDist_apply M x y).symm

/-- **Backdoor Identifiability (Half 2 — Outcome Unconfoundedness `U ⊥ Y(x) | Z`):**
    Whenever the outcome mechanism at `x` factors through observed covariate `obsZ` and every active
    stratum has positive overlap, the exact same backdoor adjustment formula recovers `(doDist M x).w y`. -/
theorem backdoor_identifies_of_outcome_unconfounded {U Z X Y : Type}
    [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (obsZ : U → Z) (x : X)
    (hUnc : OutcomeUnconfounded M obsZ x) (hPos : StratumOverlap M obsZ x) (y : Y) :
    backdoorAdj M obsZ x y = (doDist M x).w y := by
  unfold backdoorAdj
  have hfiber : ∀ z : Z,
      obsZMarg M obsZ z * ((obsJointZ M obsZ).w (z, x, y) / obsZX M obsZ z x) =
      ∑ u : U, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 := by
    intro z
    by_cases hz0 : obsZMarg M obsZ z = 0
    · rw [hz0, zero_mul]
      rw [obsZMarg_apply] at hz0
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => by
        split_ifs
        · exact M.priorU.nonneg u
        · exact le_rfl).mp hz0
      symm
      refine Finset.sum_eq_zero fun u hu => ?_
      have hlu := hall u hu
      split_ifs at hlu ⊢
      · rw [hlu, zero_mul]
      · rfl
    · have hzx : obsZX M obsZ z x ≠ 0 := hPos z hz0
      have hex : ∃ u₀ : U, obsZ u₀ = z := by
        by_contra hno
        have hno' : ∀ u : U, obsZ u ≠ z := fun u hu => hno ⟨u, hu⟩
        apply hz0
        rw [obsZMarg_apply]
        exact Finset.sum_eq_zero fun u _ => if_neg (hno' u)
      obtain ⟨u₀, hu₀⟩ := hex
      set q : ℝ := (M.outKer u₀ x).w y
      have hnum : (obsJointZ M obsZ).w (z, x, y) = q * obsZX M obsZ z x := by
        rw [obsJointZ_apply, obsZX_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : obsZ u = z
        · rw [if_pos hu, if_pos hu, hUnc u u₀ (hu.trans hu₀.symm)]
          dsimp only [q]
          ring
        · rw [if_neg hu, if_neg hu, mul_zero]
      have hrhs :
          (∑ u : U, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0) =
            obsZMarg M obsZ z * q := by
        rw [obsZMarg_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : obsZ u = z
        · rw [if_pos hu, if_pos hu, hUnc u u₀ (hu.trans hu₀.symm)]
        · rw [if_neg hu, if_neg hu, zero_mul]
      rw [hnum, hrhs]
      field_simp [hzx]
  calc
    ∑ z : Z, obsZMarg M obsZ z * ((obsJointZ M obsZ).w (z, x, y) / obsZX M obsZ z x)
        = ∑ z : Z, ∑ u : U, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 :=
          Finset.sum_congr rfl fun z _ => hfiber z
    _ = ∑ u : U, ∑ z : Z, if obsZ u = z then M.priorU.w u * (M.outKer u x).w y else 0 :=
          Finset.sum_comm
    _ = ∑ u : U, M.priorU.w u * (M.outKer u x).w y :=
          Finset.sum_congr rfl fun u _ => by simp
    _ = (doDist M x).w y := (doDist_apply M x y).symm

/-- **Unconfounded (Randomized) Special Case (`Z = Unit`):**
    When treatment assignment is independent of `U` and `(obsTreat M).w x ≠ 0`, interventional
    `do(x)` coincides with the observational conditional `(obsJoint M).w (x, y) / (obsTreat M).w x`. -/
theorem unconfounded_doDist_eq_obsCond {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M : FinSCM U X Y) (x : X)
    (hRand : ∀ u₁ u₂, M.treatKer u₁ = M.treatKer u₂)
    (hPos : (obsTreat M).w x ≠ 0) (y : Y) :
    (doDist M x).w y = (obsJoint M).w (x, y) / (obsTreat M).w x := by
  have hUnc : TreatmentUnconfounded M (fun _ : U => ()) := fun u₁ u₂ _ => hRand u₁ u₂
  have hzx : obsZX M (fun _ : U => ()) () x = (obsTreat M).w x := by
    rw [obsZX_apply, obsTreat_apply]
    simp
  have hzm : obsZMarg M (fun _ : U => ()) () = 1 := by
    rw [obsZMarg_apply]
    simpa using M.priorU.sum_eq_one
  have hjz : (obsJointZ M (fun _ : U => ())).w ((), x, y) = (obsJoint M).w (x, y) := by
    rw [obsJointZ_apply, obsJoint_apply]
    simp
  have hSO : StratumOverlap M (fun _ : U => ()) x := by
    intro z _
    cases z
    rwa [hzx]
  have hbd := backdoor_identifies_of_treatment_unconfounded M (fun _ : U => ()) x hUnc hSO y
  unfold backdoorAdj at hbd
  simp only [Fintype.sum_unique, hzm, hjz, hzx, one_mul] at hbd
  exact hbd.symm

/-! ## Part 4: Strict Backdoor Widening Separation (`Becoming.Kernel.Modal`) & Firewall 2 -/

/-- Widened interface agreement observing the full stratum `(U, X, Y)` joint law on full-overlap
    models (`obsJointZ M id`). -/
def BackdoorWideEquiv {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M₁ M₂ : FinSCM U X Y) : Prop :=
  obsJointZ M₁ id = obsJointZ M₂ id ∧ (FullOverlap M₁ ↔ FullOverlap M₂)

theorem backdoorWideEquiv_refines_obsEquiv {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    (M₁ M₂ : FinSCM U X Y) (h : BackdoorWideEquiv M₁ M₂) : SCMObsEquiv M₁ M₂ := by
  unfold SCMObsEquiv
  rw [← obsJointZ_marginal_eq_obsJoint M₁ id, ← obsJointZ_marginal_eq_obsJoint M₂ id, h.1]

/-- Full overlap implies `StratumOverlap M id x` for every `x`. -/
theorem stratumOverlap_id_of_fullOverlap {U X Y : Type} [Fintype U] [Fintype X] [Fintype Y]
    {M : FinSCM U X Y} (hOv : FullOverlap M) (x : X) :
    StratumOverlap M id x := by
  intro u hu
  rw [obsZMarg_apply] at hu
  rw [obsZX_apply]
  have h1 : (∑ u' : U, if id u' = u then M.priorU.w u' else 0) = M.priorU.w u := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hne; exact if_neg hne
    · intro hnot; exact absurd (Finset.mem_univ u) hnot
  have h2 : (∑ u' : U, if id u' = u then M.priorU.w u' * (M.treatKer u').w x else 0) =
      M.priorU.w u * (M.treatKer u).w x := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hne; exact if_neg hne
    · intro hnot; exact absurd (Finset.mem_univ u) hnot
  rw [h1] at hu
  rw [h2]
  exact mul_ne_zero hu (hOv u x).ne'

/-- On full-overlap models, `backdoorAdj M id` depends ONLY on `obsJointZ M id`, so `doDist`
    is uniquely identified across `BackdoorWideEquiv`. -/
theorem backdoorAdj_congr_obsJointZ {U Z X Y : Type}
    [Fintype U] [Fintype Z] [Fintype X] [Fintype Y]
    {M₁ M₂ : FinSCM U X Y} (obsZ : U → Z)
    (hEq : obsJointZ M₁ obsZ = obsJointZ M₂ obsZ) (x : X) (y : Y) :
    backdoorAdj M₁ obsZ x y = backdoorAdj M₂ obsZ x y := by
  unfold backdoorAdj obsZMarg obsZX
  rw [hEq]

/-- Predicated target: full overlap AND positive ATE. -/
def OverlapPositiveATE (M : FinSCM Bool Bool Bool) : Prop :=
  FullOverlap M ∧ PositiveATE M

theorem overlapPositiveATE_closed_backdoorWide :
    Closed (BackdoorWideEquiv (U := Bool) (X := Bool) (Y := Bool)) OverlapPositiveATE := by
  intro M₁ ⟨hOv₁, hPos₁⟩ M₂ hWide
  have hOv₂ : FullOverlap M₂ := hWide.2.mp hOv₁
  have hdo : ∀ x y, (doDist M₁ x).w y = (doDist M₂ x).w y := fun x y => by
    have h1 := backdoor_identifies_of_treatment_unconfounded M₁ id x
      (fun _ _ h => by subst h; rfl) (stratumOverlap_id_of_fullOverlap hOv₁ x) y
    have h2 := backdoor_identifies_of_treatment_unconfounded M₂ id x
      (fun _ _ h => by subst h; rfl) (stratumOverlap_id_of_fullOverlap hOv₂ x) y
    rw [← h1, ← h2]
    exact backdoorAdj_congr_obsJointZ id hWide.1 x y
  refine ⟨hOv₂, ?_⟩
  unfold PositiveATE at hPos₁ ⊢
  rwa [← hdo false true, ← hdo true true]

/-- **Strict Backdoor Widening Separation (`backdoor_widening_separates_scm`, via `Becoming.Kernel.Modal`):**
    Widening the observational interface from `(X, Y)` (`SCMObsEquiv`) to `(U, X, Y)`
    (`BackdoorWideEquiv`):
    1. preserves every `SCMObsEquiv`-closed certificate,
    2. refutes any exact `SCMObsEquiv`-closed certificate for `OverlapPositiveATE`,
    3. separates `scmHelp` from `scmHarm` (`¬ BackdoorWideEquiv scmHelp scmHarm`), and
    4. strictly refines `SCMObsEquiv`. -/
theorem backdoor_widening_separates_scm :
    (∀ cert : FinSCM Bool Bool Bool → Prop, Closed SCMObsEquiv cert → Closed BackdoorWideEquiv cert) ∧
    (¬ ∃ cert : FinSCM Bool Bool Bool → Prop,
      Closed SCMObsEquiv cert ∧ ∀ M, cert M ↔ OverlapPositiveATE M) ∧
    (¬ BackdoorWideEquiv scmHelp scmHarm) ∧
    (∃ M₁ M₂ : FinSCM Bool Bool Bool, SCMObsEquiv M₁ M₂ ∧ ¬ BackdoorWideEquiv M₁ M₂) :=
  widening_refines_separates
    (AgreeCoarse := SCMObsEquiv) (AgreeWide := BackdoorWideEquiv)
    (fun _ _ h => backdoorWideEquiv_refines_obsEquiv _ _ h)
    scm_twins_obsJoint_eq
    ⟨scmHelp_fullOverlap, observational_equivalence_opposite_do_wall.2.2.2.2.2.2.1⟩
    (fun h => observational_equivalence_opposite_do_wall.2.2.2.2.2.2.2.1 h.2)
    ⟨OverlapPositiveATE, overlapPositiveATE_closed_backdoorWide, fun _ => Iff.rfl⟩

/-- **Firewall 2 on Probabilistic SCMs (`prob_scm_firewall2`):**
    Even when a probabilistic SCM satisfies full overlap and positive ATE (`OverlapPositiveATE M`,
    fully identified by backdoor adjustment), this dynamics-only property is independent of any
    evaluative preference parameter `v : Bool` (`ParamIndep`) and therefore never entails `v = true`
    (calling `ProbabilityClosure.CausalCore.prob_closure_firewall2`). -/
theorem prob_scm_firewall2 :
    ¬ (∀ (M : FinSCM Bool Bool Bool) (v : Bool),
      OverlapPositiveATE M → v = true) :=
  ProbabilityClosure.CausalCore.prob_closure_firewall2
    (D := FinSCM Bool Bool Bool) (V := Bool)
    (law := fun M _ => OverlapPositiveATE M)
    (Target := fun _ v => v = true)
    (fun _ _ _ h => h)
    (d := scmHelp) (v := true) (v₀ := false)
    ⟨scmHelp_fullOverlap, observational_equivalence_opposite_do_wall.2.2.2.2.2.2.1⟩
    (fun h => Bool.noConfusion h)

end ProbabilityClosure.CausalSCM
