import Dao.Core.Meta
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Dissipation.StorageEscape
import Dao.Core.Dissipation.QuasiMetric
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Structure.SurgicalIntervention
import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.QuotientLaw
import Dao.Analysis.Synthesis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Quantitative Lifts, Stochastic `ε`-Quotients, and Drift Breakdown (`Dao.Analysis.QuantitativeLift`)

Unifies both quantitative lifts of the exact quotient core `C₀` (`Dao.Core.*`) and their
stochastic quotient / annealed Ville breakdown boundary over `Dao.Core.*`, `Dao.Analysis.*`, and
`Mathlib` (`0 sorryAx`, standard axioms only; the Lift 1 section is `[]`-axiom `Init`-level):

1. **Lift 1 — Ordered-Scale Enrichment (`boolScale`, `discreteDist`, `pullDist`,
   `liftOneConservativeEmbedding`, `liftOnePullbackNatural`):**
   Replaces `Bool` truth values by an `OrderedScale V` and equips carriers with `QuasiDist`, while
   leaving plain windows `q : S → Q` and transition steps unchanged (`[]` axioms).
2. **Lift 2 — Markov / Finite-Distribution Monad Lift (`stochCopyNotNaturalWitness`,
   `detCopyNatural`, `probCompositionNotFuzzyMaxWitness`, `liftTwoTvIsLiftOneEnrichment`):**
   Upgrades states to `FinDist` laws and steps to `FinKernel` stochastic kernels. Proves by
   explicit witnesses that copying is non-natural on stochastic kernels (`Δ ∘ f ≠ (f ⊗ f) ∘ Δ`)
   while natural on every deterministic (Dirac) kernel, and that step composition is
   Chapman–Kolmogorov addition rather than idempotent max-product. Total variation makes every
   `FinDist` object a Lift 1 object over `realOrderedScale`, embedding the two lifts concentrically.
3. **Stochastic `ε`-Approximate Quotient & Lossless `ε = 0` Collapse (`IsEpsApproxQuotient`,
   `IsEpsApproxSurgicalQuotient`, `epsQuotientTStepTvBound`, `epsQuotientSurgicalTStepTvBound`,
   `liftTwoDiracEpsZeroIffCommuting`, `liftTwoDiracSurgicalIsolationPointwise`,
   `liftTwoZeroEpsRecoversExactQuotient`):**
   Bounds `T`-step macro rollout total-variation deviation by `T * ε`, recovers exact commuting
   squares at `ε = 0` on Dirac kernels (`iff`), and collapses marginal write isolation to
   pointwise channel isolation.
4. **Annealed Ville Drift Deflation, `η* = e^μ - 1`, and Viability-Cone Reserve Wall
   (`IsDriftBiasedSupermartingale`, `deflatedProcess`, `villeGatedBirthFalseTriggerBound`,
   `driftExceedsSignalErasesDetectionPower`, `ViabilityConeState`, `epsQuotientVilleReserveBridge`,
   `concreteEtaStarPhaseWitness`):**
   Restores anytime-valid Ville bounds `≤ α` under predictable drift envelope `η ≥ 0`, establishes
   the sharp breakdown radius `η* = Real.exp μ - 1` separating non-positive deflated one-step
   expected log-growth (`η* ≤ η`) from positive deflated one-step growth (`η < η*`), and couples
   residual birth vs. noise expansion inside a finite-dimensional `ViabilityConeState`.
5. **Boundaries (`epsQuotientNeverCertifiesEternal`, `epsQuotientNotEntailsNormative`,
   `liftTwoPreservesBoundariesAndVilleRadius`):**
   Preserves `验 ⊭` (`Core.FiniteLog.PrefixSplit`, `splitRefutesClosedCert`, `splitPassesBad`) and
   `独 ⊭` (`ParamIndep.cannotEntail`) uniformly across Lift 2.

Not proved here: empirical satisfaction of `ε`-quotient bounds, known drift envelopes `η`, or
real-world premise correspondence remains outside formal scope.
-/

namespace Dao.Analysis.QuantitativeLift

open scoped BigOperators
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Dissipation.QuasiMetric
open Dao.Core.Dissipation.ReservePool
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.SurgicalIntervention
open Dao.Analysis.Operational
open Dao.Analysis.Probability
open Dao.Analysis.Synthesis

/-! ## 1. Lift 1: Ordered-Scale Enrichment Leaving Windows and Steps Unchanged -/

/-- Two-valued ordered scale: `false` is zero, join is `||`, order is implication. -/
def boolScale : OrderedScale Bool where
  zero := false
  add := fun a b => a || b
  le := fun a b => a = true → b = true
  leRefl := fun _ h => h
  leTrans := fun hab hbc h => hbc (hab h)
  zeroAdd := fun a => by cases a <;> rfl
  addZero := fun a => by cases a <;> rfl
  addLeAdd := fun {a b c d} hab hcd h => by
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
        | rfl
        | exact Bool.noConfusion (hab rfl)
        | exact Bool.noConfusion (hcd rfl)
        | exact Bool.noConfusion h

/-- Discrete two-valued quasi-distance: `false` on the diagonal, `true` off it. -/
def discreteDist (S : Type*) [DecidableEq S] : QuasiDist boolScale S where
  d x y := match decEq x y with | isTrue _ => false | isFalse _ => true
  refl x := by
    dsimp only [boolScale]
    cases decEq x x with
    | isTrue _ => rfl
    | isFalse hne => exact False.elim (hne rfl)
  tri x y z := fun h => by
    dsimp only [boolScale] at h ⊢
    cases decEq x y with
    | isTrue hEq =>
      cases hEq
      exact h
    | isFalse _ => rfl

/-- **Conservative Embedding of `C₀` into Lift 1 (`liftOneConservativeEmbedding`):**
over `boolScale`, every plain map is non-expansive and the zero set of the distance is equality. -/
theorem liftOneConservativeEmbedding {S T : Type*} [DecidableEq S] [DecidableEq T]
    (f : S → T) :
    IsScaleDPI (discreteDist S) (discreteDist T) f ∧
    (∀ x y : S, (discreteDist S).d x y = false ↔ x = y) := by
  refine ⟨fun x y => ?_, fun x y => ⟨?_, fun h => ?_⟩⟩
  · dsimp only [discreteDist, boolScale]
    cases decEq x y with
    | isTrue hEq =>
      cases hEq
      cases decEq (f x) (f x) with
      | isTrue _ => exact fun h => Bool.noConfusion h
      | isFalse hne => exact False.elim (hne rfl)
    | isFalse _ => exact fun _ => rfl
  · dsimp only [discreteDist]
    cases decEq x y with
    | isTrue hEq => exact fun _ => hEq
    | isFalse _ => exact fun h => Bool.noConfusion h
  · cases h
    exact (discreteDist S).refl x

/-- Pullback of a quasi-distance along a plain map without modifying the map itself. -/
def pullDist {V S T : Type*} {M : OrderedScale V} (dT : QuasiDist M T) (f : S → T) :
    QuasiDist M S where
  d x y := dT.d (f x) (f y)
  refl x := dT.refl (f x)
  tri x y z := dT.tri (f x) (f y) (f z)

/-- **Lift 1 Leaves Windows Plain (`liftOnePullbackNatural`):**
every window is non-expansive into its pulled-back distance, pullback is strictly functorial,
and non-expansiveness into a pullback holds iff it holds for the composite. -/
theorem liftOnePullbackNatural {V S T W : Type*} {M : OrderedScale V}
    (dW : QuasiDist M W) (g : T → W) (f : S → T) (dS : QuasiDist M S) :
    IsScaleDPI (pullDist dW g) dW g ∧
    (pullDist (pullDist dW g) f).d = (pullDist dW (g ∘ f)).d ∧
    (IsScaleDPI dS (pullDist dW g) f ↔ IsScaleDPI dS dW (g ∘ f)) :=
  ⟨fun x y => M.leRefl (dW.d (g x) (g y)), rfl, Iff.rfl⟩

/-! ## 2. Lift 2: Markov Lift Forces Copy and Step-Composition Upgrades -/

section LiftTwoStochastic

open Classical

/-- Real total-variation `QuasiDist` built directly from `Dao.Analysis.Probability.tvQuasiDist`
and `Dao.Analysis.Operational.realOrderedScale`. -/
noncomputable abbrev tvRealQuasiDist (Y : Type*) [Fintype Y] :
    QuasiDist realOrderedScale (FinDist Y) :=
  tvQuasiDist realOrderedScale rfl rfl rfl Y

/-- **Concentric Lift Embedding (`liftTwoTvIsLiftOneEnrichment`):**
under total variation, every `FinDist` carrier is a Lift 1 `QuasiDist realOrderedScale` object,
and every deterministic pushforward and every finite Markov kernel is non-expansive (`IsScaleDPI`),
reusing `tvDistPushMapLe` and `tvDistIsScaleDpi`. -/
theorem liftTwoTvIsLiftOneEnrichment {Y Z : Type*} [Fintype Y] [Fintype Z] :
    (∀ g : Y → Z, IsScaleDPI (tvRealQuasiDist Y) (tvRealQuasiDist Z) (pushMap g)) ∧
    (∀ K : FinKernel Y Z,
      IsScaleDPI (tvRealQuasiDist Y) (tvRealQuasiDist Z) (pushKernel K)) :=
  ⟨fun g μ ν => tvDistPushMapLe g μ ν,
   fun K => tvDistIsScaleDpi realOrderedScale rfl rfl rfl K⟩

/-- Copy (diagonal) kernel `x ↦ δ_(x, x)`. -/
noncomputable def copyKernel (X : Type*) [Fintype X] : FinKernel X (X × X) :=
  fun x => diracDist (x, x)

/-- Fair-coin kernel `() ↦ (1/2, 1/2)` on `Bool`. -/
noncomputable def fairCoinKernel : FinKernel Unit Bool :=
  fun _ => fairBool

/-- Collapse kernel `Bool → Unit` sending both outcomes to `()`. -/
noncomputable def unitCollapseKernel : FinKernel Bool Unit :=
  fun _ => diracDist ()

/-- Max-product (idempotent lattice) composite weight through a `Bool` intermediate. -/
noncomputable def maxProductBool (a : FinDist Bool) (b : Bool → ℝ) : ℝ :=
  max (a.w true * b true) (a.w false * b false)

/-- **Stochastic Copy Non-Naturality (`stochCopyNotNaturalWitness`, P1 obstruction):**
for the fair-coin kernel `f`, `Δ ∘ f` assigns weight `0` to `(true, false)` whereas `(f ⊗ f) ∘ Δ`
assigns `1/4`, proving `Δ ∘ f ≠ (f ⊗ f) ∘ Δ`: joining two noisy windows requires an explicit
coupling rather than marginal copying alone. -/
@[pillar P1 obstruction]
theorem stochCopyNotNaturalWitness :
    (compKernel fairCoinKernel (copyKernel Bool) ()).w (true, false) = 0 ∧
    (compKernel (copyKernel Unit)
      (tensorKernel fairCoinKernel fairCoinKernel) ()).w (true, false) = 1 / 4 ∧
    compKernel fairCoinKernel (copyKernel Bool) ≠
      compKernel (copyKernel Unit)
        (tensorKernel fairCoinKernel fairCoinKernel) := by
  have hL : (compKernel fairCoinKernel (copyKernel Bool) ()).w (true, false) = 0 := by
    norm_num [compKernel, pushKernel, copyKernel, diracDist,
      fairCoinKernel, fairBool, Fintype.sum_bool]
  have hR : (compKernel (copyKernel Unit)
      (tensorKernel fairCoinKernel fairCoinKernel) ()).w (true, false) = 1 / 4 := by
    norm_num [compKernel, pushKernel, copyKernel, diracDist,
      fairCoinKernel, fairBool, tensorKernel, prodDist, Fintype.sum_prod_type]
  refine ⟨hL, hR, fun hEq => ?_⟩
  have hW : (compKernel fairCoinKernel (copyKernel Bool) ()).w (true, false) =
      (compKernel (copyKernel Unit)
        (tensorKernel fairCoinKernel fairCoinKernel) ()).w (true, false) := by
    rw [hEq]
  rw [hL, hR] at hW
  norm_num at hW

/-- **Deterministic Copy Naturality (`detCopyNatural`):**
on deterministic (Dirac) kernels `x ↦ δ_(g x)`, copying commutes strictly:
`Δ ∘ δ_g = (δ_g ⊗ δ_g) ∘ Δ`. -/
theorem detCopyNatural {X Y : Type*} [Fintype X] [Fintype Y]
    (g : X → Y) :
    compKernel (fun x => diracDist (g x)) (copyKernel Y) =
      compKernel (copyKernel X)
        (tensorKernel (fun x => diracDist (g x)) (fun x => diracDist (g x))) := by
  refine funext fun x => FinDist.ext fun y => ?_
  obtain ⟨a, b⟩ := y
  show (∑ u : Y, (diracDist (g x)).w u * (diracDist (u, u)).w (a, b)) =
    ∑ p : X × X, (diracDist (x, x)).w p *
      ((diracDist (g p.1)).w a * (diracDist (g p.2)).w b)
  rw [Finset.sum_eq_single (g x) (fun u _ hu => by simp [diracDist, hu])
      (fun hNot => absurd (Finset.mem_univ _) hNot),
    Finset.sum_eq_single (x, x) (fun p _ hp => by simp [diracDist, hp])
      (fun hNot => absurd (Finset.mem_univ _) hNot)]
  by_cases ha : a = g x <;> by_cases hb : b = g x <;> simp [diracDist, ha, hb]

/-- **Additive vs. Idempotent Composition (`probCompositionNotFuzzyMaxWitness`):**
two mutually exclusive paths of weight `1/2` compose via Chapman–Kolmogorov (`compKernel`) to `1`,
whereas max-product lattice composition evaluates to `1/2`. -/
theorem probCompositionNotFuzzyMaxWitness :
    (compKernel fairCoinKernel unitCollapseKernel ()).w () = 1 ∧
    maxProductBool (fairCoinKernel ()) (fun y => (unitCollapseKernel y).w ()) = 1 / 2 ∧
    (compKernel fairCoinKernel unitCollapseKernel ()).w () ≠
      maxProductBool (fairCoinKernel ()) (fun y => (unitCollapseKernel y).w ()) := by
  have hCK : (compKernel fairCoinKernel unitCollapseKernel ()).w () = 1 := by
    norm_num [compKernel, pushKernel, unitCollapseKernel,
      diracDist, fairCoinKernel, fairBool, Fintype.sum_bool]
  have hMax : maxProductBool (fairCoinKernel ()) (fun y => (unitCollapseKernel y).w ()) =
      1 / 2 := by
    norm_num [maxProductBool, unitCollapseKernel, diracDist, fairCoinKernel, fairBool]
  refine ⟨hCK, hMax, ?_⟩
  rw [hCK, hMax]
  norm_num

/-! ## 3. Stochastic `ε`-Approximate Quotients & Lossless `ε = 0` Collapse -/

/-- Stochastic `ε`-approximate quotient: per-step total-variation discrepancy between
`pushMap q (K s a)` and `KBar (q s) a` is at most `ε` uniformly over `(s, a)`. -/
def IsEpsApproxQuotient {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) (ε : ℝ) : Prop :=
  ∀ s a, tvDist (pushMap q (K s a)) (KBar (q s) a) ≤ ε

/-- Stochastic `ε`-approximate surgical quotient over a `ModularSystem` and intervention
family `I`, preserving non-downstream channel marginals. -/
def IsEpsApproxSurgicalQuotient {S Q Idx Mech : Type*} {Val : Idx → Type*}
    [Fintype S] [Fintype Q]
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (KDo : (Idx → Mech) → S → FinDist S)
    (KBarDo : Q → Idx → Mech → FinDist Q)
    (ε : ℝ) : Prop :=
  (∀ i, CausalScope i i) ∧
  (∀ i m' j s, I i m' → ¬ CausalScope i j → ∀ v : Val j,
    (∑ x : S, if M.channel j x = v then (KDo (M.override sys i m') s).w x else 0) =
    (∑ x : S, if M.channel j x = v then (KDo sys s).w x else 0)) ∧
  (∀ i m', I i m' → ∀ s,
    tvDist (pushMap q (KDo (M.override sys i m') s)) (KBarDo (q s) i m') ≤ ε)

/-- **Exact `ε = 0` Quotient Recovery (`epsZeroRecoversExactQuotient`):**
at `ε = 0`, `pushMap q (K s a) = KBar (q s) a` everywhere, `q`-merged states induce identical
macro laws, and deterministic realizations recover functional `quotRel`. -/
theorem epsZeroRecoversExactQuotient {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q)
    (hEps : IsEpsApproxQuotient q K KBar 0) :
    (∀ s a, pushMap q (K s a) = KBar (q s) a) ∧
    (∀ s t a, q s = q t → pushMap q (K s a) = pushMap q (K t a)) ∧
    (∀ (next : S → Act → S),
      (∀ s a, K s a = diracDist (next s a)) →
      ∀ a k y z,
        quotRel q (fun u v => v = next u a) k y →
        quotRel q (fun u v => v = next u a) k z →
        y = z) := by
  have hExact : ∀ s a, pushMap q (K s a) = KBar (q s) a := by
    intro s a
    exact (tvDistEqZeroIff _ _).mp (le_antisymm (hEps s a) (tvDistNonneg _ _))
  refine ⟨hExact, fun s t a hst => ?_, fun next hNext a => ?_⟩
  · have bound := QuotientLaw.fiberTvLe q (fun u => pushMap q (K u a)) (fun k => KBar k a)
      (fun u => hEps u a) hst
    exact (tvDistEqZeroIff _ _).mp (le_antisymm (by simpa using bound) (tvDistNonneg _ _))
  · apply QuotientLaw.diracQuotRelFunctional q (fun s => next s a) (fun k => KBar k a)
      (ε := 0) _ (by norm_num)
    intro s
    simpa only [hNext, pushMapDirac] using hEps s a

theorem epsqPushforwardPushKernelTvLe {S Q : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K₁ : FinKernel S S) (K₂ : FinKernel Q Q) {ε : ℝ}
    (hRow : ∀ s, tvDist (pushMap q (K₁ s)) (K₂ (q s)) ≤ ε)
    (p : FinDist S) (lam : FinDist Q) :
    tvDist (pushMap q (pushKernel K₁ p)) (pushKernel K₂ lam) ≤
      tvDist (pushMap q p) lam + ε := by
  have h1 : ∀ z : Q,
      (pushMap q (pushKernel K₁ p)).w z = ∑ s : S, p.w s * (pushMap q (K₁ s)).w z := by
    intro z
    dsimp only [pushMap, pushKernel]
    calc ∑ v : S, (if q v = z then ∑ s : S, p.w s * (K₁ s).w v else 0)
        = ∑ v : S, ∑ s : S, p.w s * (if q v = z then (K₁ s).w v else 0) :=
          Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
      _ = ∑ s : S, p.w s * ∑ v : S, (if q v = z then (K₁ s).w v else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  have h2 : ∀ z : Q,
      (pushKernel K₂ (pushMap q p)).w z = ∑ s : S, p.w s * (K₂ (q s)).w z := by
    intro z
    dsimp only [pushKernel]
    exact sumPushMapMul q p (fun w => (K₂ w).w z)
  have hStep : tvDist (pushMap q (pushKernel K₁ p)) (pushKernel K₂ (pushMap q p)) ≤ ε := by
    unfold tvDist
    calc (1 / 2 : ℝ) * ∑ z : Q,
          |(pushMap q (pushKernel K₁ p)).w z - (pushKernel K₂ (pushMap q p)).w z|
        = (1 / 2 : ℝ) * ∑ z : Q,
            |∑ s : S, p.w s * ((pushMap q (K₁ s)).w z - (K₂ (q s)).w z)| := by
          congr 1
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [h1 z, h2 z, ← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun s _ => by ring
      _ ≤ (1 / 2 : ℝ) * ∑ z : Q,
            ∑ s : S, p.w s * |(pushMap q (K₁ s)).w z - (K₂ (q s)).w z| := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by norm_num)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ => by rw [abs_mul, abs_of_nonneg (p.nonneg s)])
      _ = ∑ s : S, p.w s *
            ((1 / 2 : ℝ) * ∑ z : Q, |(pushMap q (K₁ s)).w z - (K₂ (q s)).w z|) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]; ring
      _ ≤ ∑ s : S, p.w s * ε :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hRow s) (p.nonneg s)
      _ = ε := by rw [← Finset.sum_mul, p.sumEqOne, one_mul]
  have hNonExp : tvDist (pushKernel K₂ (pushMap q p)) (pushKernel K₂ lam) ≤
      tvDist (pushMap q p) lam := by
    have hK := tvDistPushKernelStep K₂ K₂ (fun w => le_of_eq (tvDistSelf (K₂ w)))
      (pushMap q p) lam
    linarith
  exact (tvDistTriangle _ (pushKernel K₂ (pushMap q p)) _).trans (by linarith)

theorem epsqIterTvBound {S Q : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K₁ : FinKernel S S) (K₂ : FinKernel Q Q) {ε : ℝ}
    (hRow : ∀ s, tvDist (pushMap q (K₁ s)) (K₂ (q s)) ≤ ε)
    (p₀ : FinDist S) :
    ∀ T : ℕ, tvDist (pushMap q (iterKernel K₁ T p₀)) (iterKernel K₂ T (pushMap q p₀)) ≤
      (T : ℝ) * ε
  | 0 => by simp [iterKernel, tvDistSelf]
  | T + 1 => by
    have ih := epsqIterTvBound q K₁ K₂ hRow p₀ T
    have hStep := epsqPushforwardPushKernelTvLe q K₁ K₂ hRow
      (iterKernel K₁ T p₀) (iterKernel K₂ T (pushMap q p₀))
    dsimp only [iterKernel]
    push_cast
    linarith

/-- **Multi-Step `ε`-Quotient TV Deviation (`epsQuotientTStepTvBound`, P3 construction):**
under `IsEpsApproxQuotient q K KBar ε`, `T`-step macro rollout total-variation deviation from
initial distribution `p₀` is bounded by `(T : ℝ) * ε`. -/
@[pillar P3 construction]
theorem epsQuotientTStepTvBound {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q)
    {ε : ℝ} (hEps : IsEpsApproxQuotient q K KBar ε)
    (a : Act) (p₀ : FinDist S) (T : ℕ) :
    tvDist (pushMap q (iterKernel (fun s => K s a) T p₀))
      (iterKernel (fun z => KBar z a) T (pushMap q p₀)) ≤ (T : ℝ) * ε :=
  epsqIterTvBound q (fun s => K s a) (fun z => KBar z a) (fun s => hEps s a) p₀ T

/-- **Multi-Step Surgical `ε`-Quotient TV Deviation (`epsQuotientSurgicalTStepTvBound`):**
under `IsEpsApproxSurgicalQuotient`, `T`-step rollout TV deviation under surgical override
`do(i ← m')` (`I i m'`) is bounded by `(T : ℝ) * ε`. -/
theorem epsQuotientSurgicalTStepTvBound {S Q Idx Mech : Type*} {Val : Idx → Type*}
    [Fintype S] [Fintype Q]
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (KDo : (Idx → Mech) → S → FinDist S) (KBarDo : Q → Idx → Mech → FinDist Q)
    {ε : ℝ} (hSurg : IsEpsApproxSurgicalQuotient q M sys CausalScope I KDo KBarDo ε)
    {i : Idx} {m' : Mech} (hi : I i m') (p₀ : FinDist S) (T : ℕ) :
    tvDist (pushMap q (iterKernel (KDo (M.override sys i m')) T p₀))
      (iterKernel (fun z => KBarDo z i m') T (pushMap q p₀)) ≤ (T : ℝ) * ε :=
  epsqIterTvBound q (KDo (M.override sys i m')) (fun z => KBarDo z i m')
    (fun s => hSurg.2.2 i m' hi s) p₀ T

/-- **Exact `ε = 0` on Dirac Kernels is a Commuting Square (`liftTwoDiracEpsZeroIffCommuting`):**
for deterministic transitions, `IsEpsApproxQuotient … 0` holds iff `q (next s a) = nextBar (q s) a`. -/
theorem liftTwoDiracEpsZeroIffCommuting {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (next : S → Act → S) (nextBar : Q → Act → Q) :
    IsEpsApproxQuotient q (fun s a => diracDist (next s a))
        (fun z a => diracDist (nextBar z a)) 0 ↔
      ∀ s a, q (next s a) = nextBar (q s) a := by
  constructor
  · intro hEps s a
    have hEx := (epsZeroRecoversExactQuotient q _ _ hEps).1 s a
    rw [pushMapDirac] at hEx
    have hW := congrArg (fun d : FinDist Q => d.w (q (next s a))) hEx
    dsimp only [diracDist] at hW
    rw [if_pos rfl] at hW
    by_contra hNe
    rw [if_neg hNe] at hW
    norm_num at hW
  · intro hSq s a
    have h1 : pushMap q (diracDist (next s a)) = diracDist (nextBar (q s) a) := by
      rw [pushMapDirac, hSq s a]
    change tvDist (pushMap q (diracDist (next s a))) (diracDist (nextBar (q s) a)) ≤ 0
    rw [h1, tvDistSelf]

/-- Channel marginal of a Dirac distribution is the indicator of the channel value. -/
theorem diracChannelMarginal {S V : Type*} [Fintype S]
    (c : S → V) (y : S) (v : V) :
    (∑ x : S, if c x = v then (diracDist y).w x else 0) = if c y = v then 1 else 0 := by
  rw [Finset.sum_eq_single y]
  · simp [diracDist]
  · intro x _ hx
    simp [diracDist, hx]
  · intro hNot
    exact absurd (Finset.mem_univ y) hNot

/-- **Marginal Write Isolation Collapses to Pointwise Isolation on Dirac Kernels
(`liftTwoDiracSurgicalIsolationPointwise`).** -/
theorem liftTwoDiracSurgicalIsolationPointwise {S Q Idx Mech : Type*} {Val : Idx → Type*}
    [Fintype S] [Fintype Q]
    (q : S → Q) (M : ModularSystem S Idx Val Mech)
    (sys : Idx → Mech) (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (step : (Idx → Mech) → S → S) (KBarDo : Q → Idx → Mech → FinDist Q) {ε : ℝ}
    (hSurg : IsEpsApproxSurgicalQuotient q M sys CausalScope I
      (fun sys' s => diracDist (step sys' s)) KBarDo ε)
    {i j : Idx} {m' : Mech} (hi : I i m') (hOut : ¬ CausalScope i j) (s : S) :
    M.channel j (step (M.override sys i m') s) = M.channel j (step sys s) := by
  have hMarg := hSurg.2.1 i m' j s hi hOut (M.channel j (step sys s))
  dsimp only at hMarg
  rw [diracChannelMarginal, diracChannelMarginal, if_pos rfl] at hMarg
  by_contra hNe
  rw [if_neg hNe] at hMarg
  norm_num at hMarg

/-- **Lossless Collapse of Lift 2 at `ε = 0` (`liftTwoZeroEpsRecoversExactQuotient`):**
on Dirac kernels, `ε = 0` recovers the commuting deterministic square (`iff`), surgical marginal
isolation collapses to pointwise channel isolation, and the surgical macro kernel is recovered
exactly. -/
theorem liftTwoZeroEpsRecoversExactQuotient {S Q Act Idx Mech : Type*} {Val : Idx → Type*}
    [Fintype S] [Fintype Q]
    (q : S → Q) (next : S → Act → S) (nextBar : Q → Act → Q)
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop)
    (step : (Idx → Mech) → S → S) (KBarDo : Q → Idx → Mech → FinDist Q)
    (hSurg : IsEpsApproxSurgicalQuotient q M sys CausalScope I
      (fun sys' s => diracDist (step sys' s)) KBarDo 0) :
    (IsEpsApproxQuotient q (fun s a => diracDist (next s a))
        (fun z a => diracDist (nextBar z a)) 0 ↔
      ∀ s a, q (next s a) = nextBar (q s) a) ∧
    (∀ i j m', I i m' → ¬ CausalScope i j → ∀ s,
      M.channel j (step (M.override sys i m') s) = M.channel j (step sys s)) ∧
    (∀ i m', I i m' → ∀ s,
      pushMap q (diracDist (step (M.override sys i m') s)) = KBarDo (q s) i m') := by
  refine ⟨liftTwoDiracEpsZeroIffCommuting q next nextBar,
    fun i j m' hi hOut s => liftTwoDiracSurgicalIsolationPointwise q M sys CausalScope I step
      KBarDo hSurg hi hOut s, fun i m' hi s => ?_⟩
  exact (tvDistEqZeroIff _ _).mp (le_antisymm (hSurg.2.2 i m' hi s) (tvDistNonneg _ _))

/-! ## 4. Annealed Ville Drift Deflation, `η* = e^μ - 1`, and Viability-Cone Reserve Wall -/

/-- Non-Markovian drift-biased supermartingale: `E[M_{t+1} | F_t] ≤ (1 + η_t) * M_t`. -/
def IsDriftBiasedSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (η : List Obs → ℝ) (M : List Obs → ℝ) : Prop :=
  (∀ h, 0 ≤ M h) ∧ (∀ h, ∑ o : Obs, (K h).w o * M (o :: h) ≤ (1 + η h) * M h)

/-- Cumulative predictable deflation factor `∏_{s < t} (1 + η_s)⁻¹` along reverse-chronological
history `h`. -/
noncomputable def driftDeflator {Obs : Type*} (η : List Obs → ℝ) (h : List Obs) : ℝ :=
  List.rec 1 (fun _ h' acc => acc / (1 + η h')) h

theorem driftDeflatorNil {Obs : Type*} (η : List Obs → ℝ) : driftDeflator η [] = 1 :=
  rfl

theorem driftDeflatorCons {Obs : Type*} (η : List Obs → ℝ) (o : Obs) (h : List Obs) :
    driftDeflator η (o :: h) = driftDeflator η h / (1 + η h) :=
  rfl

theorem driftDeflatorPos {Obs : Type*} (η : List Obs → ℝ) (hη : ∀ h, 0 ≤ η h) (h : List Obs) :
    0 < driftDeflator η h := by
  induction h with
  | nil => exact zero_lt_one
  | cons _ tail ih =>
    rw [driftDeflatorCons]
    exact div_pos ih (by linarith [hη tail])

/-- Deflated process `M̃_t = (∏_{s < t} (1 + η_s)⁻¹) * M_t`. -/
noncomputable def deflatedProcess {Obs : Type*} (M : List Obs → ℝ)
    (η : List Obs → ℝ) (h : List Obs) : ℝ :=
  driftDeflator η h * M h

theorem deflatedProcessNil {Obs : Type*} (M : List Obs → ℝ) (η : List Obs → ℝ) :
    deflatedProcess M η [] = M [] := by
  simp [deflatedProcess, driftDeflatorNil]

theorem deflatedProcessCons {Obs : Type*} (M : List Obs → ℝ) (η : List Obs → ℝ)
    (o : Obs) (h : List Obs) :
    deflatedProcess M η (o :: h) = (driftDeflator η h / (1 + η h)) * M (o :: h) :=
  rfl

theorem deflatedProcessIsNonnegSupermartingale {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) (η : List Obs → ℝ)
    (hη : ∀ h, 0 ≤ η h) (hbias : IsDriftBiasedSupermartingale K η M) :
    IsNonnegSupermartingale K (deflatedProcess M η) := by
  refine ⟨fun h => mul_nonneg (driftDeflatorPos η hη h).le (hbias.1 h), fun h => ?_⟩
  have hdefPos : 0 < driftDeflator η h := driftDeflatorPos η hη h
  have h1ηPos : 0 < 1 + η h := by linarith [hη h]
  have hstepPos : 0 ≤ driftDeflator η h / (1 + η h) := (div_pos hdefPos h1ηPos).le
  calc
    ∑ o : Obs, (K h).w o * deflatedProcess M η (o :: h)
        = ∑ o : Obs, (driftDeflator η h / (1 + η h)) * ((K h).w o * M (o :: h)) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [deflatedProcessCons]
          ring
    _ = (driftDeflator η h / (1 + η h)) * ∑ o : Obs, (K h).w o * M (o :: h) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ (driftDeflator η h / (1 + η h)) * ((1 + η h) * M h) :=
          mul_le_mul_of_nonneg_left (hbias.2 h) hstepPos
    _ = driftDeflator η h * M h := by
          have hne : 1 + η h ≠ 0 := h1ηPos.ne'
          field_simp [hne]
    _ = deflatedProcess M η h := rfl

/-- Monotonicity of finite-horizon crossing probability `treeProb K (crossed M thresh) [] T`. -/
theorem treeProbCrossedMonoHorizon {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) (thresh : ℝ) :
    ∀ {T₁ T₂ : ℕ}, T₁ ≤ T₂ →
      treeProb K (crossed M thresh) [] T₁ ≤ treeProb K (crossed M thresh) [] T₂ := by
  have hStep : ∀ (n : ℕ) (h : List Obs),
      treeProb K (crossed M thresh) h n ≤ treeProb K (crossed M thresh) h (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro h
      unfold treeProb
      rw [treeExpZero, treeExpSucc]
      by_cases hc : crossed M thresh h
      · rw [if_pos hc]
        have hEq1 : (1 : ℝ) = ∑ o : Obs, (K h).w o *
            treeExp K (fun h' => if crossed M thresh h' then 1 else 0) (o :: h) 0 := by
          calc (1 : ℝ) = ∑ o : Obs, (K h).w o * 1 := by
                rw [← Finset.sum_mul, (K h).sumEqOne, one_mul]
            _ = ∑ o : Obs, (K h).w o *
                treeExp K (fun h' => if crossed M thresh h' then 1 else 0) (o :: h) 0 := by
                refine Finset.sum_congr rfl fun o _ => ?_
                rw [treeExpZero, if_pos (crossedStepMono M thresh hc o)]
        exact le_of_eq hEq1
      · rw [if_neg hc]
        exact Finset.sum_nonneg fun o _ =>
          mul_nonneg ((K h).nonneg o) (by rw [treeExpZero]; split_ifs <;> norm_num)
    | succ n ih =>
      intro h
      unfold treeProb at ih ⊢
      rw [treeExpSucc, treeExpSucc]
      exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih (o :: h)) ((K h).nonneg o)
  intro T₁ T₂ hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hStep _ [])

/-- Deflated Ville restores anytime-valid false-crossing bounds `≤ α` across all horizons `T`. -/
theorem deflatedVilleRestoresAnytimeValidity {Obs : Type*} [Fintype Obs]
    (K : List Obs → FinDist Obs) (M : List Obs → ℝ) (η : List Obs → ℝ) {α : ℝ}
    (hα : 0 < α) (hη : ∀ h, 0 ≤ η h)
    (hbias : IsDriftBiasedSupermartingale K η M) (hinit : M [] ≤ 1) (T : ℕ) :
    IsNonnegSupermartingale K (deflatedProcess M η) ∧
    treeProb K (crossed (deflatedProcess M η) (1 / α)) [] T ≤ α := by
  have hsm := deflatedProcessIsNonnegSupermartingale K M η hη hbias
  have hinit' : deflatedProcess M η [] ≤ 1 := by
    rw [deflatedProcessNil]
    exact hinit
  exact ⟨hsm, anytimeVilleInequality K (deflatedProcess M η) hα hsm hinit' T⟩

/-- Naive (un-deflated) Ville breaks above `α` at every horizon `T ≥ 1` under positive drift `η > 0`. -/
theorem naiveVilleBreaksUnderPositiveDriftBias {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    ∃ (K : List Bool → FinDist Bool) (M : List Bool → ℝ),
      IsDriftBiasedSupermartingale K (fun _ => η) M ∧
      M [] = 1 ∧
      ∀ T : ℕ, 1 ≤ T → α < treeProb K (crossed M (1 / α)) [] T := by
  let p : ℝ := min 1 (α * (1 + η))
  have hαmul : α < α * (1 + η) := by nlinarith
  have hpGt : α < p := lt_min hα1 hαmul
  have hp0 : 0 ≤ p := le_trans hα0.le hpGt.le
  have hp1 : p ≤ 1 := min_le_left 1 (α * (1 + η))
  let K : List Bool → FinDist Bool := fun _ => bernDist p hp0 hp1
  let M : List Bool → ℝ := sharpVilleWealth α
  have hnonneg : ∀ h, 0 ≤ M h := sharpVilleWealthNonneg hα0
  have hbias : IsDriftBiasedSupermartingale K (fun _ => η) M := by
    refine ⟨hnonneg, fun h => ?_⟩
    cases h with
    | nil =>
      rw [Fintype.sum_bool]
      change p * (1 / α) + (1 - p) * 0 ≤ (1 + η) * 1
      have hpLe : p ≤ α * (1 + η) := min_le_right 1 (α * (1 + η))
      have hdiv : p / α ≤ 1 + η := (div_le_iff₀ hα0).mpr (by linarith)
      have heq : p * (1 / α) + (1 - p) * 0 = p / α := by ring
      linarith
    | cons o h' =>
      rw [Fintype.sum_bool]
      change p * M (o :: h') + (1 - p) * M (o :: h') ≤ (1 + η) * M (o :: h')
      have hMnn : 0 ≤ M (o :: h') := hnonneg (o :: h')
      have hsum : p * M (o :: h') + (1 - p) * M (o :: h') = M (o :: h') := by ring
      nlinarith
  have hnot0 : ¬ crossed M (1 / α) [] := by
    change ¬ (1 / α ≤ 1)
    have h1lt : (1 : ℝ) < 1 / α := (one_lt_div hα0).mpr hα1
    linarith
  have hnotF : ¬ crossed M (1 / α) [false] := by
    rintro (hc | hc)
    · exact hnot0 hc
    · change 1 / α ≤ 0 at hc
      have hpos : 0 < 1 / α := one_div_pos.mpr hα0
      linarith
  have hhitT : crossed M (1 / α) [true] := Or.inr le_rfl
  have hprob1 : treeProb K (crossed M (1 / α)) [] 1 = p := by
    unfold treeProb
    rw [treeExpSucc]
    simp only [treeExpZero, Fintype.sum_bool, K, bernDist, bernWeight, ↓reduceIte, Bool.false_eq_true]
    rw [if_pos hhitT, if_neg hnotF]
    ring
  refine ⟨K, M, hbias, rfl, fun T hT => ?_⟩
  have hmono := treeProbCrossedMonoHorizon K M (1 / α) hT
  rw [hprob1] at hmono
  exact lt_of_lt_of_le hpGt hmono

/-- Deflated Ville birth-trigger event: a new feature birth is triggered once `deflatedProcess M η`
crosses `1 / α`. -/
def villeBirthTriggered {Obs : Type*} (M : List Obs → ℝ) (η : List Obs → ℝ) (α : ℝ) :
    List Obs → Prop :=
  crossed (deflatedProcess M η) (1 / α)

/-- **Ville-Gated Birth Trigger Under Correlated Residual Drift (`villeGatedBirthFalseTriggerBound`):**
under correlated residual drift `0 ≤ η h`, deflated e-process gating holds anytime-valid
false-birth probability `≤ α`, whereas un-deflated gating exceeds `α` at every `T ≥ 1`. -/
theorem villeGatedBirthFalseTriggerBound {Obs : Type*} [Fintype Obs]
    (K₀ : List Obs → FinDist Obs) (M : List Obs → ℝ) (η : List Obs → ℝ) {α : ℝ}
    (hα : 0 < α) (hη : ∀ h, 0 ≤ η h)
    (hbias : IsDriftBiasedSupermartingale K₀ η M) (hinit : M [] ≤ 1) :
    IsNonnegSupermartingale K₀ (deflatedProcess M η) ∧
    (∀ T : ℕ, treeProb K₀ (villeBirthTriggered M η α) [] T ≤ α) ∧
    (α < 1 → ∀ η₀ : ℝ, 0 < η₀ →
      ∃ (K : List Bool → FinDist Bool) (M_bad : List Bool → ℝ),
        IsDriftBiasedSupermartingale K (fun _ => η₀) M_bad ∧
        M_bad [] = 1 ∧
        ∀ T : ℕ, 1 ≤ T → α < treeProb K (crossed M_bad (1 / α)) [] T) := by
  have hdef := deflatedVilleRestoresAnytimeValidity K₀ M η hα hη hbias hinit
  exact ⟨(hdef 0).1, fun T => (hdef T).2, fun hα1 η₀ hη0 =>
    naiveVilleBreaksUnderPositiveDriftBias hα hα1 hη0⟩

/-- Single-step likelihood ratio `(P₁ a).w o / (P₀ a).w o` for `ActionAbsCont` action channels. -/
noncomputable def likelihoodRatio {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (a : Act) (o : Obs) : ℝ :=
  (P₁ a).w o / (P₀ a).w o

/-- Expected un-deflated one-step log-growth rate of multiplicative factor `E` under `K₁`. -/
noncomputable def stepLogGrowth {Obs : Type*} [Fintype Obs]
    (K₁ : List Obs → FinDist Obs) (E : List Obs → Obs → ℝ) (h : List Obs) : ℝ :=
  ∑ o : Obs, (K₁ h).w o * Real.log (E h o)

/-- Expected deflated one-step log-growth rate of factor `E h o / (1 + η)` under `K₁`. -/
noncomputable def deflatedStepLogGrowth {Obs : Type*} [Fintype Obs]
    (K₁ : List Obs → FinDist Obs) (E : List Obs → Obs → ℝ) (η : ℝ) (h : List Obs) : ℝ :=
  ∑ o : Obs, (K₁ h).w o * Real.log (E h o / (1 + η))

theorem deflatedStepLogGrowthEqSub {Obs : Type*} [Fintype Obs]
    (K₁ : List Obs → FinDist Obs) (E : List Obs → Obs → ℝ) {η : ℝ}
    (h1η : 0 < 1 + η) (h : List Obs) (hsupp : ∀ o : Obs, (K₁ h).w o ≠ 0 → 0 < E h o) :
    deflatedStepLogGrowth K₁ E η h = stepLogGrowth K₁ E h - Real.log (1 + η) := by
  unfold deflatedStepLogGrowth stepLogGrowth
  have hterm : ∀ o : Obs,
      (K₁ h).w o * Real.log (E h o / (1 + η)) =
        (K₁ h).w o * Real.log (E h o) - (K₁ h).w o * Real.log (1 + η) := by
    intro o
    by_cases hw : (K₁ h).w o = 0
    · simp [hw]
    · have hEpos : 0 < E h o := hsupp o hw
      rw [Real.log_div hEpos.ne' h1η.ne']
      ring
  rw [Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (K₁ h).sumEqOne, one_mul]

theorem stepLogGrowthLikelihoodRatioEqActionKl {Act Obs : Type} [Fintype Obs]
    (P₁ P₀ : Act → FinDist Obs) (hAc : ActionAbsCont P₁ P₀) (a : Act) :
    ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o) = actionKl P₁ P₀ a := by
  unfold actionKl klDiv klDivFinset
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h1 : (P₁ a).w o = 0
  · simp [h1]
  · have h0 : (P₀ a).w o ≠ 0 := fun hz => h1 (hAc a o hz)
    unfold likelihoodRatio
    rw [Real.log_div h1 h0]

/-- **Single-Step Deflated Log-Growth Sign-Flip Radius (`driftExceedsSignalErasesDetectionPower`):**
Establishes `η* = Real.exp μ - 1` as the exact threshold where the *deflated one-step expected
log-growth* `gDef = stepLogGrowth - Real.log (1 + η)` changes sign (`≤ 0` for `η* ≤ η` vs. `> 0`
for `η < η*` when `stepLogGrowth = μ`). Note: this is a one-step deflated log-growth sign flip,
NOT a universal collapse of test power across arbitrary tests (e.g., against a deterministic
alternative vs. a fair-coin null, a `T`-step all-`true` test still has power `1` and false-alarm
probability `2^(-T)` independently of `η`). -/
theorem driftExceedsSignalErasesDetectionPower
    {Obs : Type} [Fintype Obs]
    (K₁ : List Obs → FinDist Obs) (E : List Obs → Obs → ℝ) {μ η : ℝ}
    (hμ : 0 < μ) (hη : 0 ≤ η) (h : List Obs)
    (hsupp : ∀ o : Obs, (K₁ h).w o ≠ 0 → 0 < E h o) :
    let gDef := deflatedStepLogGrowth K₁ E η h
    (gDef = stepLogGrowth K₁ E h - Real.log (1 + η)) ∧
    (0 < Real.exp μ - 1 ∧
      (μ ≤ Real.log (1 + η) ↔ Real.exp μ - 1 ≤ η) ∧
      (stepLogGrowth K₁ E h ≤ μ → μ ≤ Real.log (1 + η) → gDef ≤ 0) ∧
      (stepLogGrowth K₁ E h = μ → Real.log (1 + η) < μ → 0 < gDef)) ∧
    (∀ {Act : Type} [Fintype Act] [Nonempty Act]
      (P₁ P₀ : Act → FinDist Obs),
      ActionAbsCont P₁ P₀ → maxActionKl P₁ P₀ ≤ μ → μ ≤ Real.log (1 + η) →
      ∀ a : Act,
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) =
          actionKl P₁ P₀ a - Real.log (1 + η) ∧
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) ≤ 0) := by
  dsimp only
  have h1η : 0 < 1 + η := by linarith
  have hdiff := deflatedStepLogGrowthEqSub K₁ E h1η h hsupp
  have hrad : μ ≤ Real.log (1 + η) ↔ Real.exp μ - 1 ≤ η := by
    constructor
    · intro hle
      have hexp := Real.exp_le_exp.mpr hle
      rw [Real.exp_log h1η] at hexp
      linarith
    · intro hle
      have hexp : Real.exp μ ≤ 1 + η := by linarith
      have hlog := Real.log_le_log (Real.exp_pos μ) hexp
      rwa [Real.log_exp] at hlog
  have hcrit : 0 < Real.exp μ - 1 := by
    have hexp1 : 1 < Real.exp μ := Real.one_lt_exp_iff.mpr hμ
    linarith
  refine ⟨hdiff, ⟨hcrit, hrad, ?_, ?_⟩, ?_⟩
  · intro hsig hpen
    linarith
  · intro hsig hpen
    linarith
  · intro Act _ _ P₁ P₀ hAc hmax hpen a
    have hactLe : actionKl P₁ P₀ a ≤ μ := le_trans (actionKlLeMaxActionKl P₁ P₀ a) hmax
    have hlogEq :
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) =
          (∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o)) - Real.log (1 + η) := by
      have hterm : ∀ o : Obs,
          (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) =
            (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o) -
              (P₁ a).w o * Real.log (1 + η) := by
        intro o
        by_cases h1 : (P₁ a).w o = 0
        · simp [h1]
        · have h0 : (P₀ a).w o ≠ 0 := fun hz => h1 (hAc a o hz)
          have hpos1 : 0 < (P₁ a).w o := lt_of_le_of_ne ((P₁ a).nonneg o) (Ne.symm h1)
          have hpos0 : 0 < (P₀ a).w o := lt_of_le_of_ne ((P₀ a).nonneg o) (Ne.symm h0)
          have hlrPos : 0 < likelihoodRatio P₁ P₀ a o := div_pos hpos1 hpos0
          rw [Real.log_div hlrPos.ne' h1η.ne']
          ring
      rw [Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (P₁ a).sumEqOne, one_mul]
    rw [hlogEq, stepLogGrowthLikelihoodRatioEqActionKl P₁ P₀ hAc a]
    exact ⟨rfl, by linarith⟩

/-! ### Orthonormal Feature Frame & Viability-Cone Reserve Wall -/

/-- A continuous feature frame of `m` directions in `Fin d → ℝ`. -/
def FeatureFrame (m d : ℕ) : Type := Fin m → (Fin d → ℝ)

/-- Orthogonal complement `ker(Φ) = {v | ∀ i, ⟨Φ i, v⟩ = 0}`. -/
def InFrameKernel {m d : ℕ} (Φ : FeatureFrame m d) (v : Fin d → ℝ) : Prop :=
  ∀ i : Fin m, eucDot (Φ i) v = 0

/-- Linear combination `∑ i, c i * Φ i` written coordinatewise. -/
def frameLinComb {m d : ℕ} (Φ : FeatureFrame m d) (c : Fin m → ℝ) : Fin d → ℝ :=
  fun j => ∑ i : Fin m, c i * Φ i j

/-- Membership in the linear span of `Φ`. -/
def InFrameSpan {m d : ℕ} (Φ : FeatureFrame m d) (w : Fin d → ℝ) : Prop :=
  ∃ c : Fin m → ℝ, w = fun j => ∑ i : Fin m, c i * Φ i j

/-- Orthonormality of `Φ : Fin m → (Fin d → ℝ)`. -/
def IsOrthonormalFrame {m d : ℕ} (Φ : FeatureFrame m d) : Prop :=
  (∀ i : Fin m, eucDot (Φ i) (Φ i) = 1) ∧
  (∀ i j : Fin m, i ≠ j → eucDot (Φ i) (Φ j) = 0)

/-- Orthogonal projection of `r : Fin d → ℝ` onto `Φ`. -/
def frameProj {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) : Fin d → ℝ :=
  fun j => ∑ i : Fin m, eucDot (Φ i) r * Φ i j

/-- Gram–Schmidt orthogonal residual `r - frameProj Φ r`. -/
def gramSchmidtResidual {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) : Fin d → ℝ :=
  r - frameProj Φ r

/-- Endogenously synthesized unit feature direction from a nonzero Gram–Schmidt residual. -/
noncomputable def birthFeature {m d : ℕ} (Φ : FeatureFrame m d) (r : Fin d → ℝ) : Fin d → ℝ :=
  (eucNorm (gramSchmidtResidual Φ r))⁻¹ • gramSchmidtResidual Φ r

/-- Expanded feature frame obtained by appending `u` at index `Fin.last m`. -/
def appendFeature {m d : ℕ} (Φ : FeatureFrame m d) (u : Fin d → ℝ) : FeatureFrame (m + 1) d :=
  Fin.snoc Φ u

theorem frameLinCombEqSumSmul {m d : ℕ} (Φ : FeatureFrame m d) (c : Fin m → ℝ) :
    frameLinComb Φ c = ∑ i : Fin m, c i • Φ i := by
  funext j
  simp [frameLinComb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem eucDotFrameLinCombLeft {m d : ℕ} (Φ : FeatureFrame m d)
    (c : Fin m → ℝ) (v : Fin d → ℝ) :
    eucDot (frameLinComb Φ c) v = ∑ i : Fin m, c i * eucDot (Φ i) v := by
  unfold eucDot frameLinComb
  calc
    ∑ j : Fin d, (∑ i : Fin m, c i * Φ i j) * v j
        = ∑ j : Fin d, ∑ i : Fin m, c i * (Φ i j * v j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin m, ∑ j : Fin d, c i * (Φ i j * v j) := Finset.sum_comm
    _ = ∑ i : Fin m, c i * ∑ j : Fin d, Φ i j * v j := by
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

theorem eucDotSumSmulLeft {m d : ℕ} (Φ : FeatureFrame m d)
    (c : Fin m → ℝ) (v : Fin d → ℝ) :
    eucDot (∑ i : Fin m, c i • Φ i) v = ∑ i : Fin m, c i * eucDot (Φ i) v := by
  rw [← frameLinCombEqSumSmul Φ c, eucDotFrameLinCombLeft]

theorem inFrameKernelSmul {m d : ℕ} {Φ : FeatureFrame m d} {v : Fin d → ℝ}
    (hv : InFrameKernel Φ v) (t : ℝ) : InFrameKernel Φ (t • v) := by
  intro i
  rw [eucDotSmulRight, hv i, mul_zero]

theorem eucDotFeatureFrameProj {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) (k : Fin m) :
    eucDot (Φ k) (frameProj Φ r) = eucDot (Φ k) r := by
  rw [eucDotComm]
  change eucDot (frameLinComb Φ (fun i => eucDot (Φ i) r)) (Φ k) = eucDot (Φ k) r
  rw [eucDotFrameLinCombLeft, Finset.sum_eq_single k]
  · rw [hOrtho.1 k, mul_one]
  · intro i _ hik
    rw [hOrtho.2 i k hik, mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

theorem gramSchmidtResidualInKernel {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    InFrameKernel Φ (gramSchmidtResidual Φ r) := by
  intro k
  unfold gramSchmidtResidual
  rw [eucDotSubRight, eucDotFeatureFrameProj hOrtho r k, sub_self]

theorem eucDotFrameProjGramSchmidtResidual {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    eucDot (frameProj Φ r) (gramSchmidtResidual Φ r) = 0 := by
  change eucDot (frameLinComb Φ (fun i => eucDot (Φ i) r)) (gramSchmidtResidual Φ r) = 0
  rw [eucDotFrameLinCombLeft]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [gramSchmidtResidualInKernel hOrtho r i, mul_zero]

theorem birthFeatureInKernel {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ) :
    InFrameKernel Φ (birthFeature Φ r) :=
  inFrameKernelSmul (gramSchmidtResidualInKernel hOrtho r) _

theorem birthFeatureUnitNorm {m d : ℕ} {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hr : gramSchmidtResidual Φ r ≠ 0) :
    eucDot (birthFeature Φ r) (birthFeature Φ r) = 1 ∧
    eucNorm (birthFeature Φ r) = 1 := by
  have hpos : 0 < eucNorm (gramSchmidtResidual Φ r) := eucNormPosOfNeZero hr
  have hdot : eucDot (birthFeature Φ r) (birthFeature Φ r) = 1 := by
    change eucSqNorm ((eucNorm (gramSchmidtResidual Φ r))⁻¹ • gramSchmidtResidual Φ r) = 1
    rw [eucSqNormSmul, ← eucNormSq (gramSchmidtResidual Φ r)]
    field_simp [hpos.ne']
  have hnorm : eucNorm (birthFeature Φ r) = 1 := by
    unfold eucNorm eucSqNorm
    rw [hdot, Real.sqrt_one]
  exact ⟨hdot, hnorm⟩

theorem appendFeatureOrthonormal {m d : ℕ} {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) :
    IsOrthonormalFrame (appendFeature Φ (birthFeature Φ r)) := by
  have hunit := (birthFeatureUnitNorm hr).1
  have hkern := birthFeatureInKernel hOrtho r
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [appendFeature, Fin.snoc_last]; exact hunit
    · simp only [appendFeature, Fin.snoc_castSucc]; exact hOrtho.1 k
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · intro h; exact False.elim (h rfl)
      · intro _
        simp only [appendFeature, Fin.snoc_last, Fin.snoc_castSucc]
        rw [eucDotComm]
        exact hkern l
    · refine Fin.lastCases ?_ (fun l => ?_) j
      · intro _
        simp only [appendFeature, Fin.snoc_castSucc, Fin.snoc_last]
        exact hkern k
      · intro hkl
        simp only [appendFeature, Fin.snoc_castSucc]
        exact hOrtho.2 k l (fun h => hkl (congrArg Fin.castSucc h))

theorem orthonormalFrameLinearIndependent {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) : LinearIndependent ℝ Φ := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h0 : eucDot (∑ i : Fin m, g i • Φ i) (Φ k) = 0 := by
    rw [hg, eucDotZeroLeft]
  rw [eucDotSumSmulLeft, Finset.sum_eq_single k] at h0
  · rw [hOrtho.1 k, mul_one] at h0; exact h0
  · intro i _ hik; rw [hOrtho.2 i k hik, mul_zero]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

theorem orthonormalFrameCardLeDim {m d : ℕ} {Φ : FeatureFrame m d}
    (hOrtho : IsOrthonormalFrame Φ) : m ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · cases m with
    | zero => exact Nat.zero_le 0
    | succ _ => exact absurd (hOrtho.1 0) (by simp [eucDot])
  · exact orthogonalRecordCapacityLeDim hd Φ hOrtho.1 hOrtho.2

theorem orthonormalFrameCardLtDimOfResidualNeZero {m d : ℕ}
    {Φ : FeatureFrame m d} {r : Fin d → ℝ}
    (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) : m < d :=
  orthonormalFrameCardLeDim (appendFeatureOrthonormal hOrtho hr)

theorem endogenousBirthEliminatesResidualError {m d : ℕ} {Φ : FeatureFrame m d}
    {r : Fin d → ℝ} (hOrtho : IsOrthonormalFrame Φ) (hr : gramSchmidtResidual Φ r ≠ 0) :
    eucDot (birthFeature Φ r) r = eucNorm (gramSchmidtResidual Φ r) ∧
    frameProj (appendFeature Φ (birthFeature Φ r)) r = r ∧
    gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r = 0 := by
  set res := gramSchmidtResidual Φ r
  have hnormPos : 0 < eucNorm res := eucNormPosOfNeZero hr
  have hdotRes : eucDot res r = eucSqNorm res := by
    have hsplit : r = frameProj Φ r + res := by
      funext j
      simp only [res, gramSchmidtResidual, Pi.add_apply, Pi.sub_apply]
      ring
    conv_lhs => rw [hsplit]
    rw [eucDotAddRight, eucDotComm res (frameProj Φ r),
      eucDotFrameProjGramSchmidtResidual hOrtho r, zero_add]
    rfl
  have hdotBirth : eucDot (birthFeature Φ r) r = eucNorm res := by
    change eucDot ((eucNorm res)⁻¹ • res) r = eucNorm res
    rw [eucDotSmulLeft, hdotRes, ← eucNormSq res]
    field_simp [hnormPos.ne']
  have hproj : frameProj (appendFeature Φ (birthFeature Φ r)) r = r := by
    funext j
    unfold frameProj
    rw [Fin.sum_univ_castSucc]
    simp only [appendFeature, Fin.snoc_castSucc, Fin.snoc_last]
    have hlast : eucDot (birthFeature Φ r) r * birthFeature Φ r j = res j := by
      rw [hdotBirth]
      change eucNorm res * ((eucNorm res)⁻¹ * res j) = res j
      field_simp [hnormPos.ne']
    rw [hlast]
    change frameProj Φ r j + res j = r j
    simp [res, gramSchmidtResidual]
  refine ⟨hdotBirth, hproj, ?_⟩
  unfold gramSchmidtResidual
  rw [hproj, sub_self]

/-- Realizable viability-cone state tracking reserve, viability floor, nonnegative squared
residual error, frame dimension count `≤ ambientDim`, and strictly positive upkeep `varDraw`. -/
structure ViabilityConeState where
  reserve : ℝ
  floor : ℝ
  residualSqErr : ℝ
  residualSqErrNonneg : 0 ≤ residualSqErr
  dimCount : ℕ
  ambientDim : ℕ
  dimCountLeAmbient : dimCount ≤ ambientDim
  varDraw : ℝ
  varDrawPos : 0 < varDraw

/-- Construct a `ViabilityConeState` directly from an orthonormal frame `Φ` and residual `r`. -/
def ViabilityConeState.ofFrame {m d : ℕ}
    (Φ : FeatureFrame m d) (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ)
    (reserve floor varDraw : ℝ) (hVar : 0 < varDraw) : ViabilityConeState where
  reserve := reserve
  floor := floor
  residualSqErr := eucSqNorm (gramSchmidtResidual Φ r)
  residualSqErrNonneg := eucSqNormNonneg _
  dimCount := m
  ambientDim := d
  dimCountLeAmbient := orthonormalFrameCardLeDim hOrtho
  varDraw := varDraw
  varDrawPos := hVar

/-- Combined residual + interface-upkeep burden `residualSqErr + varDraw * dimCount`. -/
def totalBurden (s : ViabilityConeState) : ℝ :=
  s.residualSqErr + s.varDraw * (s.dimCount : ℝ)

/-- Remaining viability-cone headroom `reserve - (floor + totalBurden s)`. -/
def viabilityHeadroom (s : ViabilityConeState) : ℝ :=
  s.reserve - (s.floor + totalBurden s)

/-- Viability cone predicate `floor + residualSqErr + varDraw * dimCount ≤ reserve`. -/
def InViabilityCone (s : ViabilityConeState) : Prop :=
  s.floor + s.residualSqErr + s.varDraw * (s.dimCount : ℝ) ≤ s.reserve

/-- Realizable pure-noise expansion step saturating at `ambientDim`. -/
def noiseExpandStep (s : ViabilityConeState) : ViabilityConeState :=
  if h : s.dimCount < s.ambientDim then
    { s with dimCount := s.dimCount + 1, dimCountLeAmbient := h }
  else
    s

theorem noiseExpandIterFields (s : ViabilityConeState) :
    ∀ k : ℕ, s.dimCount + k ≤ s.ambientDim →
      (iterMap noiseExpandStep k s).reserve = s.reserve ∧
      (iterMap noiseExpandStep k s).floor = s.floor ∧
      (iterMap noiseExpandStep k s).residualSqErr = s.residualSqErr ∧
      (iterMap noiseExpandStep k s).varDraw = s.varDraw ∧
      (iterMap noiseExpandStep k s).ambientDim = s.ambientDim ∧
      (iterMap noiseExpandStep k s).dimCount = s.dimCount + k
  | 0, _ => ⟨rfl, rfl, rfl, rfl, rfl, (Nat.add_zero s.dimCount).symm⟩
  | k + 1, hle => by
    have ih := noiseExpandIterFields s k (by omega)
    rw [iterMapSuccApply]
    set sk := iterMap noiseExpandStep k s
    have hlt : sk.dimCount < sk.ambientDim := by
      rw [ih.2.2.2.2.1, ih.2.2.2.2.2]; omega
    have hstep : noiseExpandStep sk =
        { sk with dimCount := sk.dimCount + 1, dimCountLeAmbient := hlt } := by
      unfold noiseExpandStep; exact dif_pos hlt
    rw [hstep]
    refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_⟩
    dsimp only
    rw [ih.2.2.2.2.2]; omega

/-- Step count sufficient for pure-noise expansion to breach `InViabilityCone`. -/
noncomputable def breachNoiseSteps (s : ViabilityConeState) : ℕ :=
  if s.reserve < s.floor + totalBurden s then 0 else Nat.floor (viabilityHeadroom s / s.varDraw) + 1

theorem overExpansionBreaksViabilityCone (s : ViabilityConeState) :
    (s.dimCount < s.ambientDim →
      s.varDraw * (s.dimCount : ℝ) < s.varDraw * ((noiseExpandStep s).dimCount : ℝ) ∧
      viabilityHeadroom (noiseExpandStep s) < viabilityHeadroom s) ∧
    (∀ k : ℕ, s.dimCount + k ≤ s.ambientDim →
      (¬ InViabilityCone (iterMap noiseExpandStep k s) ↔
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw < ((s.dimCount + k : ℕ) : ℝ))) ∧
    ((s.reserve - s.floor - s.residualSqErr) / s.varDraw < (s.ambientDim : ℝ) →
      s.dimCount + breachNoiseSteps s ≤ s.ambientDim ∧
      (s.reserve - s.floor - s.residualSqErr) / s.varDraw <
        ((s.dimCount + breachNoiseSteps s : ℕ) : ℝ) ∧
      ¬ InViabilityCone (iterMap noiseExpandStep (breachNoiseSteps s) s) ∧
      ¬ ViabilityKernel (detProcess noiseExpandStep) InViabilityCone s) := by
  have hvpos : 0 < s.varDraw := s.varDrawPos
  have hstep : s.dimCount < s.ambientDim →
      s.varDraw * (s.dimCount : ℝ) < s.varDraw * ((noiseExpandStep s).dimCount : ℝ) ∧
      viabilityHeadroom (noiseExpandStep s) < viabilityHeadroom s := by
    intro hlt
    have heq : noiseExpandStep s =
        { s with dimCount := s.dimCount + 1, dimCountLeAmbient := hlt } := by
      unfold noiseExpandStep; exact dif_pos hlt
    rw [heq]
    refine ⟨?_, ?_⟩
    · dsimp only; push_cast; nlinarith
    · unfold viabilityHeadroom totalBurden; dsimp only; push_cast; linarith
  have hiff : ∀ k : ℕ, s.dimCount + k ≤ s.ambientDim →
      (¬ InViabilityCone (iterMap noiseExpandStep k s) ↔
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw < ((s.dimCount + k : ℕ) : ℝ)) := by
    intro k hle
    have hf := noiseExpandIterFields s k hle
    unfold InViabilityCone
    rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.2, not_le, div_lt_iff₀ hvpos]
    constructor <;> intro h <;> linarith
  refine ⟨hstep, hiff, fun hAmb => ?_⟩
  have capacity : (s.reserve - s.floor - s.residualSqErr) / s.varDraw =
      (s.dimCount : ℝ) + viabilityHeadroom s / s.varDraw := by
    unfold viabilityHeadroom totalBurden
    field_simp [hvpos.ne']
    ring
  suffices bounds : s.dimCount + breachNoiseSteps s ≤ s.ambientDim ∧
      (s.reserve - s.floor - s.residualSqErr) / s.varDraw <
        ((s.dimCount + breachNoiseSteps s : ℕ) : ℝ) by
    obtain ⟨hle, hbound⟩ := bounds
    classical
    let state (i : ℕ) := iterMap noiseExpandStep i s
    have count (i : ℕ) (hi : i ≤ breachNoiseSteps s) : (state i).dimCount = s.dimCount + i :=
      (noiseExpandIterFields s i (by omega)).2.2.2.2.2
    obtain ⟨⟨i, hi, _, out⟩, escape⟩ := Dao.Core.Dissipation.StorageEscape.boundedStorageEscape
      (P := detProcess noiseExpandStep) realOrderedScale InViabilityCone
      (fun x => (x.dimCount : ℝ)) (fun _ => True) state
      (fun i => ((s.dimCount + i : ℕ) : ℝ)) (fun v => v + 1)
      ((s.reserve - s.floor - s.residualSqErr) / s.varDraw) (breachNoiseSteps s)
      (fun i _ => Reach.ofStep (a := ()) (iterMapSuccApply noiseExpandStep i s))
      ⟨trivial, le_rfl⟩ (fun h => add_le_add h le_rfl)
      (fun i => by push_cast; ring)
      (fun i hi _ _ _ => by
        refine ⟨trivial, ?_⟩
        change ((state i).dimCount : ℝ) + 1 ≤ ((state (i + 1)).dimCount : ℝ)
        rw [count i hi.le, count (i + 1) hi]
        push_cast
        linarith)
      (fun i hi hg => by
        change ((state i).dimCount : ℝ) ≤ _
        have fields := noiseExpandIterFields s i (by omega)
        change (state i).floor + (state i).residualSqErr +
          (state i).varDraw * ((state i).dimCount : ℝ) ≤ (state i).reserve at hg
        dsimp only [state] at hg
        rw [fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1] at hg
        rw [le_div_iff₀ hvpos]
        linarith only [hg, mul_comm s.varDraw ((state i).dimCount : ℝ)])
      (not_le.mpr hbound)
    have earliest : breachNoiseSteps s ≤ i := by
      unfold breachNoiseSteps
      split
      · exact Nat.zero_le _
      · rename_i inside
        have head : 0 ≤ viabilityHeadroom s := sub_nonneg.mpr (le_of_not_gt inside)
        apply Nat.succ_le_of_lt
        apply (Nat.floor_lt (div_nonneg head hvpos.le)).2
        have exceeds := (hiff i (by omega)).mp out
        rw [capacity, Nat.cast_add] at exceeds
        linarith only [exceeds]
    exact ⟨hle, hbound, Nat.le_antisymm hi earliest ▸ out, escape⟩
  by_cases hOut : s.reserve < s.floor + totalBurden s
  · have hsteps0 : breachNoiseSteps s = 0 := by unfold breachNoiseSteps; exact if_pos hOut
    have hle0 : s.dimCount + breachNoiseSteps s ≤ s.ambientDim := by
      rw [hsteps0, Nat.add_zero]; exact s.dimCountLeAmbient
    have hbound0 :
        (s.reserve - s.floor - s.residualSqErr) / s.varDraw <
          ((s.dimCount + breachNoiseSteps s : ℕ) : ℝ) := by
      rw [hsteps0, Nat.add_zero, div_lt_iff₀ hvpos]
      unfold totalBurden at hOut; linarith
    exact ⟨hle0, hbound0⟩
  · have hheadNonneg : 0 ≤ viabilityHeadroom s := by
      unfold viabilityHeadroom; linarith [not_lt.mp hOut]
    have hratioNonneg : 0 ≤ viabilityHeadroom s / s.varDraw := div_nonneg hheadNonneg hvpos.le
    have hstepsEq : breachNoiseSteps s = Nat.floor (viabilityHeadroom s / s.varDraw) + 1 := by
      unfold breachNoiseSteps; exact if_neg hOut
    have hceilLt :
        ((s.dimCount : ℝ) + viabilityHeadroom s / s.varDraw) < (s.ambientDim : ℝ) := capacity ▸ hAmb
    have hfloorLt :
        (s.dimCount : ℝ) + (Nat.floor (viabilityHeadroom s / s.varDraw) : ℝ) < (s.ambientDim : ℝ) := by
      have hfl := Nat.floor_le hratioNonneg
      linarith
    have hnatLt : s.dimCount + Nat.floor (viabilityHeadroom s / s.varDraw) < s.ambientDim := by
      exact_mod_cast hfloorLt
    have hle : s.dimCount + breachNoiseSteps s ≤ s.ambientDim := by
      rw [hstepsEq]; omega
    have hltRatio : viabilityHeadroom s / s.varDraw < (breachNoiseSteps s : ℝ) := by
      rw [hstepsEq]; push_cast; exact Nat.lt_floor_add_one (viabilityHeadroom s / s.varDraw)
    refine ⟨hle, ?_⟩
    rw [capacity, Nat.cast_add]
    linarith only [hltRatio]

/-- Realizable threshold-gated feature birth step on `ViabilityConeState`. -/
noncomputable def gatedBirthStep (s : ViabilityConeState) (δ : ℝ) : ViabilityConeState :=
  if h : s.varDraw < δ ∧ δ ≤ s.residualSqErr ∧ s.dimCount < s.ambientDim then
    { reserve := s.reserve
      floor := s.floor
      residualSqErr := s.residualSqErr - δ
      residualSqErrNonneg := sub_nonneg.mpr h.2.1
      dimCount := s.dimCount + 1
      ambientDim := s.ambientDim
      dimCountLeAmbient := h.2.2
      varDraw := s.varDraw
      varDrawPos := s.varDrawPos }
  else
    s

theorem gatedBirthStrictlyImprovesHeadroom
    {m d : ℕ} {Φ : FeatureFrame m d} (hOrtho : IsOrthonormalFrame Φ)
    (r : Fin d → ℝ) (reserve floor varDraw : ℝ) (hVar : 0 < varDraw) :
    let s := ViabilityConeState.ofFrame Φ hOrtho r reserve floor varDraw hVar
    let δ := eucSqNorm (gramSchmidtResidual Φ r)
    varDraw < δ →
    let sNext := gatedBirthStep s δ
    ∃ (hr : gramSchmidtResidual Φ r ≠ 0),
      m < d ∧
      IsOrthonormalFrame (appendFeature Φ (birthFeature Φ r)) ∧
      gramSchmidtResidual (appendFeature Φ (birthFeature Φ r)) r = 0 ∧
      sNext = ViabilityConeState.ofFrame
        (appendFeature Φ (birthFeature Φ r)) (appendFeatureOrthonormal hOrtho hr)
        r reserve floor varDraw hVar ∧
      sNext.residualSqErr = 0 ∧
      sNext.dimCount = m + 1 ∧
      totalBurden sNext = totalBurden s - (δ - varDraw) ∧
      totalBurden sNext < totalBurden s ∧
      viabilityHeadroom s < viabilityHeadroom sNext ∧
      (InViabilityCone s → InViabilityCone sNext) := by
  intro s δ hclear sNext
  have hsqPos : 0 < δ := lt_trans hVar hclear
  have hr : gramSchmidtResidual Φ r ≠ 0 := by
    intro h0
    have hsq0 : δ = 0 := by
      change eucSqNorm (gramSchmidtResidual Φ r) = 0
      rw [h0, eucSqNormZero]
    linarith
  have hmd : m < d := orthonormalFrameCardLtDimOfResidualNeZero hOrtho hr
  have hOrtho' := appendFeatureOrthonormal hOrtho hr
  have helim := endogenousBirthEliminatesResidualError hOrtho hr
  have hgate : s.varDraw < δ ∧ δ ≤ s.residualSqErr ∧ s.dimCount < s.ambientDim :=
    ⟨hclear, le_rfl, hmd⟩
  have hNextEq : sNext =
      { reserve := s.reserve
        floor := s.floor
        residualSqErr := s.residualSqErr - δ
        residualSqErrNonneg := sub_nonneg.mpr hgate.2.1
        dimCount := s.dimCount + 1
        ambientDim := s.ambientDim
        dimCountLeAmbient := hgate.2.2
        varDraw := s.varDraw
        varDrawPos := s.varDrawPos } := by
    unfold sNext gatedBirthStep; exact dif_pos hgate
  have hNextFrame : sNext =
      ViabilityConeState.ofFrame (appendFeature Φ (birthFeature Φ r)) hOrtho'
        r reserve floor varDraw hVar := by
    rw [hNextEq]
    simp [s, δ, ViabilityConeState.ofFrame, helim.2.2, eucSqNormZero]
  have hErr0 : sNext.residualSqErr = 0 := by
    rw [hNextFrame]
    dsimp only [ViabilityConeState.ofFrame]
    rw [helim.2.2, eucSqNormZero]
  have hDim1 : sNext.dimCount = m + 1 := by rw [hNextFrame]; rfl
  have hburdEq : totalBurden sNext = totalBurden s - (δ - varDraw) := by
    rw [hNextEq]; unfold totalBurden s ViabilityConeState.ofFrame; dsimp only; push_cast; ring
  have hburdLt : totalBurden sNext < totalBurden s := by linarith
  have hflNext : sNext.floor = s.floor := by rw [hNextEq]
  have hresNext : sNext.reserve = s.reserve := by rw [hNextEq]
  have hheadGt : viabilityHeadroom s < viabilityHeadroom sNext := by
    unfold viabilityHeadroom; rw [hflNext, hresNext]; linarith
  have hcone : InViabilityCone s → InViabilityCone sNext := by
    intro hs
    unfold InViabilityCone at hs ⊢
    have htot : sNext.floor + sNext.residualSqErr + sNext.varDraw * (sNext.dimCount : ℝ) =
        s.floor + totalBurden sNext := by
      unfold totalBurden; rw [hflNext]; ring
    have htotS : s.floor + s.residualSqErr + s.varDraw * (s.dimCount : ℝ) =
        s.floor + totalBurden s := by
      unfold totalBurden; ring
    linarith
  exact ⟨hr, hmd, hOrtho', helim.2.2, hNextFrame, hErr0, hDim1, hburdEq, hburdLt, hheadGt, hcone⟩

/-- **Stochastic Split-vs-Noise & Fragment Reserve Bridge (`epsQuotientVilleReserveBridge`):**
couples `IsEpsApproxQuotient` `T`-step TV accumulation with deflated Ville anytime-validity `≤ α`,
the sharp breakdown radius `η* = Real.exp μ - 1`, and the viability-cone fragment reserve wall. -/
theorem epsQuotientVilleReserveBridge
    {S Q Act Obs : Type} [Fintype S] [Fintype Q] [Fintype Act] [Nonempty Act] [Fintype Obs]
    (q : S → Q) (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q)
    {ε : ℝ} (hEps : IsEpsApproxQuotient q K KBar ε)
    (a₀ : Act) (p₀ : FinDist S) (T : ℕ)
    (K₀ : List Obs → FinDist Obs) (MProc : List Obs → ℝ) {η α : ℝ}
    (hα0 : 0 < α) (hη0 : 0 ≤ η)
    (hbias : IsDriftBiasedSupermartingale K₀ (fun _ => η) MProc)
    (hinit : MProc [] ≤ 1)
    (P₁ P₀ : Act → FinDist Obs)
    (hAc : ActionAbsCont P₁ P₀) (hKlPos : 0 < maxActionKl P₁ P₀)
    {m d : ℕ} (Φ : FeatureFrame m d) (hOrtho : IsOrthonormalFrame Φ) (r : Fin d → ℝ)
    (reserve floor varDraw : ℝ) (hVar : 0 < varDraw) :
    (tvDist (pushMap q (iterKernel (fun s => K s a₀) T p₀))
        (iterKernel (fun z => KBar z a₀) T (pushMap q p₀)) ≤ (T : ℝ) * ε) ∧
    (IsNonnegSupermartingale K₀ (deflatedProcess MProc (fun _ => η)) ∧
      (∀ TV : ℕ, treeProb K₀ (villeBirthTriggered MProc (fun _ => η) α) [] TV ≤ α)) ∧
    (0 < Real.exp (maxActionKl P₁ P₀) - 1 ∧
      ((Real.exp (maxActionKl P₁ P₀) - 1 ≤ η →
          ∀ a : Act,
            ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) ≤ 0) ∧
        (η < Real.exp (maxActionKl P₁ P₀) - 1 →
          ∃ aDo : Act,
            0 < ∑ o : Obs, (P₁ aDo).w o * Real.log (likelihoodRatio P₁ P₀ aDo o / (1 + η))))) ∧
    (let s := ViabilityConeState.ofFrame Φ hOrtho r reserve floor varDraw hVar;
      ((s.reserve - s.floor - s.residualSqErr) / s.varDraw < (s.ambientDim : ℝ) →
        ¬ InViabilityCone (iterMap noiseExpandStep (breachNoiseSteps s) s) ∧
        ¬ ViabilityKernel (detProcess noiseExpandStep) InViabilityCone s) ∧
      (s.varDraw < eucSqNorm (gramSchmidtResidual Φ r) → InViabilityCone s →
        viabilityHeadroom s <
          viabilityHeadroom (gatedBirthStep s (eucSqNorm (gramSchmidtResidual Φ r))) ∧
        InViabilityCone (gatedBirthStep s (eucSqNorm (gramSchmidtResidual Φ r))))) := by
  have hTV := epsQuotientTStepTvBound q K KBar hEps a₀ p₀ T
  have hVille := villeGatedBirthFalseTriggerBound K₀ MProc (fun _ => η)
    hα0 (fun _ => hη0) hbias hinit
  have h1η : 0 < 1 + η := by linarith
  have hDrift := driftExceedsSignalErasesDetectionPower
    (Obs := Obs) (fun _ => P₁ (Classical.arbitrary Act)) (fun _ _ => 1)
    hKlPos hη0 ([] : List Obs) (fun _ _ => by norm_num)
  have hCrit := hDrift.2.1.1
  have hRad : maxActionKl P₁ P₀ ≤ Real.log (1 + η) ↔ Real.exp (maxActionKl P₁ P₀) - 1 ≤ η :=
    hDrift.2.1.2.1
  have hErase : Real.exp (maxActionKl P₁ P₀) - 1 ≤ η →
      ∀ a : Act, ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) ≤ 0 := by
    intro hEta a
    exact (hDrift.2.2 P₁ P₀ hAc le_rfl (hRad.mpr hEta) a).2
  have hSurvive : η < Real.exp (maxActionKl P₁ P₀) - 1 →
      ∃ aDo : Act, 0 < ∑ o : Obs, (P₁ aDo).w o * Real.log (likelihoodRatio P₁ P₀ aDo o / (1 + η)) := by
    intro hSub
    have hNotLe : ¬ (Real.exp (maxActionKl P₁ P₀) - 1 ≤ η) := not_le_of_gt hSub
    have hLogLt : Real.log (1 + η) < maxActionKl P₁ P₀ :=
      lt_of_not_ge (fun hle => hNotLe (hRad.mp hle))
    obtain ⟨aDo, _, haMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (actionKl P₁ P₀)
    have haEq : actionKl P₁ P₀ aDo = maxActionKl P₁ P₀ := haMax.symm
    have hEqSum :
        ∑ o : Obs, (P₁ aDo).w o * Real.log (likelihoodRatio P₁ P₀ aDo o / (1 + η)) =
          actionKl P₁ P₀ aDo - Real.log (1 + η) := by
      have hterm : ∀ o : Obs,
          (P₁ aDo).w o * Real.log (likelihoodRatio P₁ P₀ aDo o / (1 + η)) =
            (P₁ aDo).w o * Real.log (likelihoodRatio P₁ P₀ aDo o) -
              (P₁ aDo).w o * Real.log (1 + η) := by
        intro o
        by_cases h1 : (P₁ aDo).w o = 0
        · simp [h1]
        · have h0 : (P₀ aDo).w o ≠ 0 := fun hz => h1 (hAc aDo o hz)
          have hpos1 : 0 < (P₁ aDo).w o := lt_of_le_of_ne ((P₁ aDo).nonneg o) (Ne.symm h1)
          have hpos0 : 0 < (P₀ aDo).w o := lt_of_le_of_ne ((P₀ aDo).nonneg o) (Ne.symm h0)
          dsimp only [likelihoodRatio]
          rw [Real.log_div (div_pos hpos1 hpos0).ne' h1η.ne']
          ring
      rw [Finset.sum_congr rfl fun o _ => hterm o, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (P₁ aDo).sumEqOne, one_mul, stepLogGrowthLikelihoodRatioEqActionKl P₁ P₀ hAc aDo]
    refine ⟨aDo, ?_⟩
    rw [hEqSum, haEq]
    linarith
  let s := ViabilityConeState.ofFrame Φ hOrtho r reserve floor varDraw hVar
  have hConeBreach :
      (s.reserve - s.floor - s.residualSqErr) / s.varDraw < (s.ambientDim : ℝ) →
        ¬ InViabilityCone (iterMap noiseExpandStep (breachNoiseSteps s) s) ∧
        ¬ ViabilityKernel (detProcess noiseExpandStep) InViabilityCone s := by
    intro hAmb
    have hB := (overExpansionBreaksViabilityCone s).2.2 hAmb
    exact ⟨hB.2.2.1, hB.2.2.2⟩
  have hConeBirth :
      s.varDraw < eucSqNorm (gramSchmidtResidual Φ r) → InViabilityCone s →
        viabilityHeadroom s <
          viabilityHeadroom (gatedBirthStep s (eucSqNorm (gramSchmidtResidual Φ r))) ∧
        InViabilityCone (gatedBirthStep s (eucSqNorm (gramSchmidtResidual Φ r))) := by
    intro hClr hIn
    obtain ⟨_, _, _, _, _, _, _, _, _, hHead, hNextIn⟩ :=
      gatedBirthStrictlyImprovesHeadroom hOrtho r reserve floor varDraw hVar hClr
    exact ⟨hHead, hNextIn hIn⟩
  refine ⟨hTV, ⟨hVille.1, hVille.2.1⟩, ⟨hCrit, hErase, hSurvive⟩, ⟨hConeBreach, hConeBirth⟩⟩

/-! ## 5. Constructive Witnesses & Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- Three-state to two-state coarse-graining map merging `{1, 2}` into `true` and `{0}` into `false`. -/
def epsWitnessProj (i : Fin 3) : Bool := decide (i.val ≠ 0)

/-- Exact deterministic micro transition on `Fin 3` preserving `epsWitnessProj`-fibers. -/
def epsWitnessDetNext (s : Fin 3) (_ : Unit) : Fin 3 := s

/-- Exact micro kernel on `Fin 3` (`K s () = diracDist s`). -/
noncomputable def epsWitnessExactK : Fin 3 → Unit → FinDist (Fin 3) :=
  fun s _ => diracDist s

/-- Macro quotient kernel on `Bool` (`KBar b () = diracDist b`). -/
noncomputable def epsWitnessMacroK : Bool → Unit → FinDist Bool :=
  fun b _ => diracDist b

/-- Perturbed micro kernel on `Fin 3` leaking `1/4` probability mass from state `1` to `0`. -/
noncomputable def epsWitnessPerturbedK : Fin 3 → Unit → FinDist (Fin 3)
  | ⟨1, _⟩, _ =>
      { w := fun i => match i.val with | 0 => (1 / 4 : ℝ) | 1 => (3 / 4 : ℝ) | _ => 0
        nonneg := fun i => by fin_cases i <;> norm_num
        sumEqOne := by rw [Fin.sum_univ_three]; norm_num }
  | s, _ => diracDist s

/-- **Concrete `ε = 0` vs `ε = 1/4` Quotient Witness (`concreteEpsQuotientZeroVsPosWitness`).** -/
theorem concreteEpsQuotientZeroVsPosWitness :
    IsEpsApproxQuotient epsWitnessProj epsWitnessExactK epsWitnessMacroK 0 ∧
    (∀ s a, pushMap epsWitnessProj (epsWitnessExactK s a) = epsWitnessMacroK (epsWitnessProj s) a) ∧
    (∀ k y z,
      quotRel epsWitnessProj (fun u v => v = epsWitnessDetNext u ()) k y →
      quotRel epsWitnessProj (fun u v => v = epsWitnessDetNext u ()) k z →
      y = z) ∧
    tvDist (pushMap epsWitnessProj (epsWitnessPerturbedK 1 ()))
      (epsWitnessMacroK (epsWitnessProj 1) ()) = (1 / 4 : ℝ) ∧
    IsEpsApproxQuotient epsWitnessProj epsWitnessPerturbedK epsWitnessMacroK (1 / 4) ∧
    ¬ IsEpsApproxQuotient epsWitnessProj epsWitnessPerturbedK epsWitnessMacroK 0 := by
  have hExact : IsEpsApproxQuotient epsWitnessProj epsWitnessExactK epsWitnessMacroK 0 := by
    intro s ()
    have hEq : pushMap epsWitnessProj (epsWitnessExactK s ()) =
        epsWitnessMacroK (epsWitnessProj s) () := by
      dsimp only [epsWitnessExactK, epsWitnessMacroK]
      exact pushMapDirac epsWitnessProj s
    change tvDist (pushMap epsWitnessProj (epsWitnessExactK s ()))
      (epsWitnessMacroK (epsWitnessProj s) ()) ≤ 0
    rw [hEq, tvDistSelf]
  have hRec := epsZeroRecoversExactQuotient epsWitnessProj epsWitnessExactK epsWitnessMacroK hExact
  have hPertTV1 : tvDist (pushMap epsWitnessProj (epsWitnessPerturbedK 1 ()))
      (epsWitnessMacroK (epsWitnessProj 1) ()) = (1 / 4 : ℝ) := by
    simp only [tvDist, pushMap, epsWitnessPerturbedK, epsWitnessMacroK, diracDist,
      epsWitnessProj, Fintype.sum_bool, Fin.sum_univ_three]
    norm_num
  have hPertPos : IsEpsApproxQuotient epsWitnessProj epsWitnessPerturbedK epsWitnessMacroK (1 / 4) := by
    intro s ()
    fin_cases s
    · have h0 : pushMap epsWitnessProj (epsWitnessPerturbedK 0 ()) =
          epsWitnessMacroK (epsWitnessProj 0) () := by
        dsimp only [epsWitnessPerturbedK, epsWitnessMacroK]
        exact pushMapDirac epsWitnessProj 0
      change tvDist (pushMap epsWitnessProj (epsWitnessPerturbedK 0 ()))
        (epsWitnessMacroK (epsWitnessProj 0) ()) ≤ 1 / 4
      rw [h0, tvDistSelf]
      norm_num
    · change tvDist (pushMap epsWitnessProj (epsWitnessPerturbedK 1 ()))
        (epsWitnessMacroK (epsWitnessProj 1) ()) ≤ 1 / 4
      rw [hPertTV1]
    · have h2 : pushMap epsWitnessProj (epsWitnessPerturbedK 2 ()) =
          epsWitnessMacroK (epsWitnessProj 2) () := by
        dsimp only [epsWitnessPerturbedK, epsWitnessMacroK]
        exact pushMapDirac epsWitnessProj 2
      change tvDist (pushMap epsWitnessProj (epsWitnessPerturbedK 2 ()))
        (epsWitnessMacroK (epsWitnessProj 2) ()) ≤ 1 / 4
      rw [h2, tvDistSelf]
      norm_num
  have hNotZero (macroLaw : Bool → Unit → FinDist Bool) :
      ¬ IsEpsApproxQuotient epsWitnessProj epsWitnessPerturbedK macroLaw 0 := by
    intro h0
    have hSame := (epsZeroRecoversExactQuotient _ _ _ h0).2.1 1 2 () (by decide)
    have hTwo : pushMap epsWitnessProj (epsWitnessPerturbedK 2 ()) =
        epsWitnessMacroK (epsWitnessProj 1) () := pushMapDirac epsWitnessProj 2
    rw [hSame, hTwo, tvDistSelf] at hPertTV1
    norm_num at hPertTV1
  exact ⟨hExact, hRec.1, hRec.2.2 epsWitnessDetNext (fun _ _ => rfl) (), hPertTV1, hPertPos, hNotZero epsWitnessMacroK⟩

/-- Witness null channel `P₀` (`fairBool`) and active shift channel `P₁` (`diracDist true`)
yielding exact single-step KL `μ = Real.log 2` and critical drift radius `η* = 1`. -/
noncomputable def etaWitnessP0 : Unit → FinDist Bool := fun _ => fairBool

noncomputable def etaWitnessP1 : Unit → FinDist Bool := fun _ => diracDist true

theorem etaWitnessAbsCont : ActionAbsCont etaWitnessP1 etaWitnessP0 := by
  intro () b h0
  exfalso
  cases b <;> simp only [etaWitnessP0, fairBool] at h0 <;> norm_num at h0

theorem etaWitnessMaxKlEqLogTwo :
    maxActionKl etaWitnessP1 etaWitnessP0 = Real.log 2 := by
  have hAct : actionKl etaWitnessP1 etaWitnessP0 () = Real.log 2 := by
    unfold actionKl klDiv klDivFinset
    rw [Fintype.sum_bool]
    simp only [etaWitnessP1, etaWitnessP0, diracDist, fairBool,
      Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul, Real.log_one, zero_sub]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le Finset.univ_nonempty _ fun () _ => le_of_eq hAct
  · exact hAct ▸ actionKlLeMaxActionKl etaWitnessP1 etaWitnessP0 ()

def witnessE0 : Fin 3 → ℝ := fun i => match i.1 with | 0 => 1 | 1 => 0 | _ => 0

def witnessFrame0 : FeatureFrame 1 3 := fun _ => witnessE0

def witnessHiddenR : Fin 3 → ℝ := fun i => match i.1 with | 0 => 1 | 1 => 2 | _ => 0

def witnessResPerp : Fin 3 → ℝ := fun i => match i.1 with | 0 => 0 | 1 => 2 | _ => 0

theorem witnessFrame0Orthonormal : IsOrthonormalFrame witnessFrame0 := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · unfold witnessFrame0 eucDot witnessE0
    rw [Fin.sum_univ_three]
    norm_num
  · exact False.elim (hij (Subsingleton.elim i j))

def witnessConeState : ViabilityConeState :=
  ViabilityConeState.ofFrame witnessFrame0 witnessFrame0Orthonormal witnessHiddenR
    8 2 1 (by norm_num)

theorem witnessFrameProjEq : frameProj witnessFrame0 witnessHiddenR = witnessE0 := by
  funext j
  unfold frameProj witnessFrame0
  have hdot : eucDot witnessE0 witnessHiddenR = 1 := by
    unfold eucDot witnessE0 witnessHiddenR
    rw [Fin.sum_univ_three]
    norm_num
  rw [Fin.sum_univ_one, hdot, one_mul]

theorem witnessGramSchmidtResidualEq :
    gramSchmidtResidual witnessFrame0 witnessHiddenR = witnessResPerp := by
  funext j
  unfold gramSchmidtResidual
  rw [witnessFrameProjEq]
  fin_cases j <;> simp [witnessHiddenR, witnessE0, witnessResPerp]

/-- **Concrete `η* = e^μ - 1` Phase & Fragment Reserve Witness (`concreteEtaStarPhaseWitness`,
P2 obstruction):**
at `μ = Real.log 2` (`η* = 1`), `η = 1/2 < 1` retains positive KL growth while `η = 3/2 ≥ 1`
collapses to `≤ 0`, paired with gated headroom expansion `1 → 4` vs. 2-step noise breach. -/
@[pillar P2 obstruction]
theorem concreteEtaStarPhaseWitness :
    maxActionKl etaWitnessP1 etaWitnessP0 = Real.log 2 ∧
    Real.exp (maxActionKl etaWitnessP1 etaWitnessP0) - 1 = 1 ∧
    (0 < ∑ o : Bool, (etaWitnessP1 ()).w o *
      Real.log (likelihoodRatio etaWitnessP1 etaWitnessP0 () o / (1 + (1 / 2 : ℝ)))) ∧
    (∑ o : Bool, (etaWitnessP1 ()).w o *
      Real.log (likelihoodRatio etaWitnessP1 etaWitnessP0 () o / (1 + (3 / 2 : ℝ))) ≤ 0) ∧
    (let δ := eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR)
     let s₁ := gatedBirthStep witnessConeState δ
     InViabilityCone witnessConeState ∧
     viabilityHeadroom witnessConeState < viabilityHeadroom s₁ ∧
     InViabilityCone s₁ ∧
     ¬ InViabilityCone (iterMap noiseExpandStep 2 witnessConeState)) := by
  have hMax := etaWitnessMaxKlEqLogTwo
  have hStar : Real.exp (maxActionKl etaWitnessP1 etaWitnessP0) - 1 = 1 := by
    rw [hMax, Real.exp_log (by norm_num)]
    norm_num
  have hSub : 0 < ∑ o : Bool, (etaWitnessP1 ()).w o *
      Real.log (likelihoodRatio etaWitnessP1 etaWitnessP0 () o / (1 + (1 / 2 : ℝ))) := by
    rw [Fintype.sum_bool]
    simp only [etaWitnessP1, etaWitnessP0, likelihoodRatio, diracDist,
      fairBool, Bool.false_eq_true, ↓reduceIte, zero_div, zero_mul, one_mul, add_zero]
    have hArg : (1 : ℝ) / (1 / 2 : ℝ) / (1 + (1 / 2 : ℝ)) = 4 / 3 := by norm_num
    rw [hArg]
    exact Real.log_pos (by norm_num)
  have hSup : ∑ o : Bool, (etaWitnessP1 ()).w o *
      Real.log (likelihoodRatio etaWitnessP1 etaWitnessP0 () o / (1 + (3 / 2 : ℝ))) ≤ 0 := by
    rw [Fintype.sum_bool]
    simp only [etaWitnessP1, etaWitnessP0, likelihoodRatio, diracDist,
      fairBool, Bool.false_eq_true, ↓reduceIte, zero_div, zero_mul, one_mul, add_zero]
    have hArg : (1 : ℝ) / (1 / 2 : ℝ) / (1 + (3 / 2 : ℝ)) = 4 / 5 := by norm_num
    rw [hArg]
    exact Real.log_nonpos (by norm_num) (by norm_num)
  have hSq4 : eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR) = 4 := by
    rw [witnessGramSchmidtResidualEq]
    unfold eucSqNorm eucDot witnessResPerp
    rw [Fin.sum_univ_three]
    norm_num
  have hIn0 : InViabilityCone witnessConeState := by
    unfold InViabilityCone witnessConeState ViabilityConeState.ofFrame
    dsimp only
    rw [hSq4]
    norm_num
  have hGate := gatedBirthStrictlyImprovesHeadroom witnessFrame0Orthonormal witnessHiddenR
    8 2 1 (by norm_num) (by rw [hSq4]; norm_num)
  have hHead01 : viabilityHeadroom witnessConeState <
      viabilityHeadroom (gatedBirthStep witnessConeState
        (eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR))) :=
    hGate.2.2.2.2.2.2.2.2.2.1
  have hIn1 : InViabilityCone (gatedBirthStep witnessConeState
      (eucSqNorm (gramSchmidtResidual witnessFrame0 witnessHiddenR))) :=
    hGate.2.2.2.2.2.2.2.2.2.2 hIn0
  have hNot2 : ¬ InViabilityCone (iterMap noiseExpandStep 2 witnessConeState) := by
    have hLe : witnessConeState.dimCount + 2 ≤ witnessConeState.ambientDim := by
      unfold witnessConeState ViabilityConeState.ofFrame; norm_num
    have hIff := (overExpansionBreaksViabilityCone witnessConeState).2.1 2 hLe
    apply hIff.mpr
    unfold witnessConeState ViabilityConeState.ofFrame
    dsimp only
    rw [hSq4]
    norm_num
  exact ⟨hMax, hStar, hSub, hSup, hIn0, hHead01, hIn1, hNot2⟩

/-- Prefix extractor for real-valued quotient residual traces up to horizon `T`. -/
def epsPrefix (T : ℕ) (tr : ℕ → ℝ) : List ℝ := (List.range (T + 1)).map tr

def epsGoodTrace (ε : ℝ) : ℕ → ℝ := fun _ => ε

def epsLateBreakTrace (ε : ℝ) (T : ℕ) : ℕ → ℝ := fun t => if t ≤ T then ε else ε + 1

theorem epsqPrefixLateBreak (ε : ℝ) (T : ℕ) :
    epsPrefix T (epsGoodTrace ε) = epsPrefix T (epsLateBreakTrace ε T) := by
  unfold epsPrefix
  refine List.map_congr_left fun t ht => ?_
  have hlt : t < T + 1 := List.mem_range.mp ht
  have hle : t ≤ T := Nat.lt_succ_iff.mp hlt
  simp [epsGoodTrace, epsLateBreakTrace, hle]

/-- Explicit `Core.FiniteLog.PrefixSplit` witness for eternal `ε`-quotient residual traces. -/
theorem epsPrefixSplit (ε : ℝ) (T : ℕ) :
    Dao.Core.Kernel.FiniteLog.PrefixSplit epsPrefix (fun _ => True) (fun tr => ∀ t, tr t ≤ ε) T := by
  refine ⟨epsGoodTrace ε, epsLateBreakTrace ε T, trivial, trivial, epsqPrefixLateBreak ε T,
    fun _ => le_rfl, fun hall => ?_⟩
  have h := hall (T + 1)
  have hgt : ¬ T + 1 ≤ T := Nat.not_succ_le_self T
  simp [epsLateBreakTrace, hgt] at h
  linarith

/-- **Model-World Boundary (`验 ⊭`, `epsQuotientNeverCertifiesEternal`):**
direct application of `Core.FiniteLog.splitRefutesClosedCert` and `Core.FiniteLog.soundAlarmPassesMate`:
no `T`-prefix-closed certificate can be both sound and complete for eternal `ε`-quotient validity,
and any sound finite-prefix refuter stays undecided (`false`) on `epsLateBreakTrace ε T`. -/
theorem epsQuotientNeverCertifiesEternal (ε : ℝ) (T : ℕ)
    (cert : (ℕ → ℝ) → Prop)
    (hClosed : Closed (fun a b => epsPrefix T a = epsPrefix T b) cert)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr, (∀ t, tr t ≤ ε) → refutes (epsPrefix T tr) = false) :
    ¬ ((∀ tr, (∀ t, tr t ≤ ε) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ ε)) ∧
    refutes (epsPrefix T (epsLateBreakTrace ε T)) = false :=
  ⟨fun h => Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert (epsPrefixSplit ε T) cert hClosed
      ⟨fun x _ => h.1 x, fun x _ => h.2 x⟩,
   Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate (prefixOf := epsPrefix)
      (D := fun _ => True) (Safe := fun tr => ∀ t, tr t ≤ ε)
      trivial (fun _ => le_rfl) (epsqPrefixLateBreak ε T) refutes (fun tr _ => hSound tr)⟩

/-- Exact range of `T`-prefix certification for `ε`-quotient traces via `Core.FiniteLog.exactRange`. -/
theorem epsQuotientExactRange (ε : ℝ) (T : ℕ) :
    Dao.Core.Kernel.FiniteLog.ExactPrefixCert epsPrefix (fun _ => True) (fun tr => ∀ t, tr t ≤ ε) T ↔
      ¬ Dao.Core.Kernel.FiniteLog.PrefixSplit epsPrefix (fun _ => True) (fun tr => ∀ t, tr t ≤ ε) T :=
  Dao.Core.Kernel.FiniteLog.exactRange fun _ _ => Classical.byContradiction

/-- Descriptive stochastic `ε`-quotient and breakdown-radius law bundle (`EpsQuotientLaw`). -/
structure EpsQuotientLaw (d : Unit) : Prop where
  zeroVsPosQuotient :
    IsEpsApproxQuotient epsWitnessProj epsWitnessExactK epsWitnessMacroK 0 ∧
    IsEpsApproxQuotient epsWitnessProj epsWitnessPerturbedK epsWitnessMacroK (1 / 4)
  etaStarBound :
    ActionAbsCont etaWitnessP1 etaWitnessP0 ∧
    Real.exp (maxActionKl etaWitnessP1 etaWitnessP0) - 1 = 1

theorem epsQuotientLawInhabited : EpsQuotientLaw () where
  zeroVsPosQuotient :=
    ⟨concreteEpsQuotientZeroVsPosWitness.1, concreteEpsQuotientZeroVsPosWitness.2.2.2.2.1⟩
  etaStarBound := ⟨etaWitnessAbsCont, concreteEtaStarPhaseWitness.2.1⟩

/-- **Is-Ought Non-Entailment (`独 ⊭`, `epsQuotientNotEntailsNormative`):**
pure descriptive `EpsQuotientLaw` is parameter-independent (`ParamIndep`) and never entails
any evaluative target possessing a counter-parameter `v₀`. -/
theorem epsQuotientNotEntailsNormative {V : Type} (Target : V → Prop)
    {v₀ : V} (hFails : ¬ Target v₀) (v : V) :
    ¬ (∀ d' (v' : V), EpsQuotientLaw d' → Target v') := by
  have hInd : ParamIndep (fun d' (_ : V) => EpsQuotientLaw d') :=
    paramIndepOfDynamics EpsQuotientLaw
  exact hInd.cannotEntail (d := ()) (v := v) epsQuotientLawInhabited hFails

/-- Descriptive Lift 2 law bundle (copy non-naturality and additive composition). -/
structure Lift2Law (d : Unit) : Prop where
  copyBreaks : compKernel fairCoinKernel (copyKernel Bool) ≠
    compKernel (copyKernel Unit) (tensorKernel fairCoinKernel fairCoinKernel)
  massAdds : (compKernel fairCoinKernel unitCollapseKernel ()).w () = 1

theorem lift2LawInhabited : Lift2Law () where
  copyBreaks := stochCopyNotNaturalWitness.2.2
  massAdds := probCompositionNotFuzzyMaxWitness.1

/-- **Boundaries Preserved Across Lift 2 (`liftTwoPreservesBoundariesAndVilleRadius`):**
unites `T · ε` rollout drift, exact `T`-step collapse for commuting Dirac squares, the
annealed Ville breakdown radius `η* = e^μ - 1 = 1` at `μ = log 2`, finite-prefix non-certification
(`验 ⊭`), and descriptive-to-evaluative non-entailment (`独 ⊭`). -/
theorem liftTwoPreservesBoundariesAndVilleRadius
    {S Q Act : Type*} [Fintype S] [Fintype Q]
    (q : S → Q) (next : S → Act → S) (nextBar : Q → Act → Q)
    (hSq : ∀ s a, q (next s a) = nextBar (q s) a)
    (K : S → Act → FinDist S) (KBar : Q → Act → FinDist Q) {ε : ℝ}
    (hEps : IsEpsApproxQuotient q K KBar ε)
    (a : Act) (p₀ : FinDist S) (T : ℕ)
    (cert : (ℕ → ℝ) → Prop)
    (hClosed : Closed (fun x y => epsPrefix T x = epsPrefix T y) cert)
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) (v : V) :
    tvDist (pushMap q (iterKernel (fun s => K s a) T p₀))
        (iterKernel (fun z => KBar z a) T (pushMap q p₀)) ≤ (T : ℝ) * ε ∧
    pushMap q (iterKernel (fun s => diracDist (next s a)) T p₀) =
      iterKernel (fun z => diracDist (nextBar z a)) T (pushMap q p₀) ∧
    Real.exp (maxActionKl etaWitnessP1 etaWitnessP0) - 1 = 1 ∧
    ¬ ((∀ tr : ℕ → ℝ, (∀ t, tr t ≤ ε) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t ≤ ε)) ∧
    ¬ (∀ d' (v' : V), Lift2Law d' → Target v') := by
  have hDrift := epsQuotientTStepTvBound q K KBar hEps a p₀ T
  have hZero := (liftTwoDiracEpsZeroIffCommuting q next nextBar).mpr hSq
  have hDet := epsQuotientTStepTvBound q _ _ hZero a p₀ T
  rw [mul_zero] at hDet
  have hCollapse := (tvDistEqZeroIff _ _).mp (le_antisymm hDet (tvDistNonneg _ _))
  have hRadius := concreteEtaStarPhaseWitness.2.1
  have hNoCert :=
    (epsQuotientNeverCertifiesEternal ε T cert hClosed (fun _ => false) (fun _ _ => rfl)).1
  have hInd : ParamIndep (fun d' (_ : V) => Lift2Law d') := paramIndepOfDynamics Lift2Law
  have hNoNorm := hInd.cannotEntail (d := ()) (v := v) lift2LawInhabited hFails
  exact ⟨hDrift, hCollapse, hRadius, hNoCert, hNoNorm⟩

end LiftTwoStochastic

end Dao.Analysis.QuantitativeLift
