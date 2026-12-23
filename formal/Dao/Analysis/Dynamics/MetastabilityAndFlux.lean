import Dao.Core.Meta
import Dao.Analysis.Probability.Divergences
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Discrete Metastable Escape & Flux Cauchy–Schwarz Floors (`Dao.Analysis.Dynamics.MetastabilityAndFlux`)

Proved inside this model:
**Main theorem.** `metastableEscapeLowerBound`: take a birth-death chain on `{0, ..., N}` with lazy
Metropolis rates for a given potential, and let `ΔV` be the highest edge barrier minus the lowest
value of the potential on `{0, ..., N - 1}`, with the lowest point at or before that barrier. The
value at `N` itself may be lower and does not count. `birthDeathHitTime` is defined by
a closed formula and solves the one-step equations for the time to reach `N`. From `0` it lies
between `2 * exp (β * ΔV)` and `2 * N² * exp (β * ΔV)` for `β ≥ 0`.

- `conductanceSurvivalLower`: started from the stationary weights restricted to a basin, a finite
  chain is still inside after `T` steps with probability at least `1 - T * conductance`.
- `fluxActivityCauchySchwarzFloor` (compat alias `turPositiveEntropyRateFloor`): algebraic
  Cauchy–Schwarz lower bound on edge-flux entropy-production proxy.
- `linearSlackWindowSeparation` (compat alias `threeRazorDissipativeSeparation`): explicit
  parameter separation between linear-slack regimes.

External assumptions & scope (DE-30):
- Split from the former `Dynamics.lean` (§6). Thermodynamic names are informal analogies for the
  finite-graph algebraic inequalities proved here.
- Standard Mathlib axioms only (`0 sorryAx`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Dynamics`).
-/

namespace Dao.Analysis.Dynamics.MetastabilityAndFlux

open scoped BigOperators
open Classical
open Dao.Analysis.Probability.Divergences

/-! ## 6. Discrete Metastable Escape Lower Bound (Zero Itô Axioms) -/

/-- Finite-state discrete-time Markov transition matrix `P` on `S`. -/
structure FiniteChain (S : Type*) [Fintype S] [DecidableEq S] where
  P : S → S → ℝ
  nonneg : ∀ x y : S, 0 ≤ P x y
  rowSum : ∀ x : S, ∑ y : S, P x y = 1

/-- Stationarity of nonnegative weights `π : S → ℝ` under `M : FiniteChain S`. -/
def IsStationary {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) : Prop :=
  (∀ x : S, 0 ≤ π x) ∧ (∀ y : S, ∑ x : S, π x * M.P x y = π y)

/-- Killed sub-probability distribution inside basin `A : Finset S`. -/
def killedDist {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (A : Finset S) (μ₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => fun y => if y ∈ A then μ₀ y else 0
  | t + 1 => fun y => if y ∈ A then ∑ x ∈ A, killedDist M A μ₀ t x * M.P x y else 0

/-- Basin survival probability `∑_{x ∈ A} killedDist M A μ₀ t x`. -/
def survivalProb {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (A : Finset S) (μ₀ : S → ℝ) (t : ℕ) : ℝ :=
  ∑ x ∈ A, killedDist M A μ₀ t x

/-- Quasi-stationary restriction of `π` onto basin `A`. -/
noncomputable def quasiStationary {S : Type*} [Fintype S] [DecidableEq S]
    (π : S → ℝ) (A : Finset S) (x : S) : ℝ :=
  if x ∈ A then π x / (∑ z ∈ A, π z) else 0

/-- Cheeger bottleneck conductance `Φ(A) = (∑_{x ∈ A, y ∈ Aᶜ} π(x) P(x, y)) / (∑_{z ∈ A} π(z))`. -/
noncomputable def conductance {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) (A : Finset S) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z)

theorem killedDistLeQuasiStationary {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) (A : Finset S)
    (hStat : IsStationary M π) (hZA : 0 < ∑ z ∈ A, π z) (t : ℕ) :
    ∀ y : S,
      0 ≤ killedDist M A (quasiStationary π A) t y ∧
      killedDist M A (quasiStationary π A) t y ≤ quasiStationary π A y := by
  induction t with
  | zero =>
    intro y
    simp only [killedDist, quasiStationary]
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      exact ⟨div_nonneg (hStat.1 y) hZA.le, le_rfl⟩
    · simp only [hy, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩
  | succ t ih =>
    intro y
    simp only [killedDist, quasiStationary]
    by_cases hy : y ∈ A
    · simp only [hy, ↓reduceIte]
      refine ⟨Finset.sum_nonneg fun x _ => mul_nonneg (ih x).1 (M.nonneg x y), ?_⟩
      calc ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * M.P x y
          ≤ ∑ x ∈ A, (π x / (∑ z ∈ A, π z)) * M.P x y := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hLe := (ih x).2
            simp only [quasiStationary, hx, ↓reduceIte] at hLe
            exact mul_le_mul_of_nonneg_right hLe (M.nonneg x y)
        _ = (∑ x ∈ A, π x * M.P x y) / (∑ z ∈ A, π z) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ (∑ x : S, π x * M.P x y) / (∑ z ∈ A, π z) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hStat.1 x) (M.nonneg x y))
              hZA.le
        _ = π y / (∑ z ∈ A, π z) := by rw [hStat.2 y]
    · simp only [hy, ↓reduceIte]
      exact ⟨le_rfl, le_rfl⟩

/-- Finite-horizon Cheeger exit bound: `1 - T * Φ(A) ≤ survivalProb M A (quasiStationary π A) T`. -/
theorem conductanceSurvivalLower {S : Type*} [Fintype S] [DecidableEq S]
    (M : FiniteChain S) (π : S → ℝ) (A : Finset S)
    (hStat : IsStationary M π) (hZA : 0 < ∑ z ∈ A, π z) (T : ℕ) :
    1 - (T : ℝ) * conductance M π A ≤ survivalProb M A (quasiStationary π A) T := by
  induction T with
  | zero =>
    unfold survivalProb
    have hSum1 : ∑ x ∈ A, killedDist M A (quasiStationary π A) 0 x = 1 := by
      calc ∑ x ∈ A, killedDist M A (quasiStationary π A) 0 x
          = ∑ x ∈ A, π x / (∑ z ∈ A, π z) :=
            Finset.sum_congr rfl fun x hx => by simp [killedDist, quasiStationary, hx]
        _ = (∑ x ∈ A, π x) / (∑ z ∈ A, π z) := (Finset.sum_div _ _ _).symm
        _ = 1 := div_self hZA.ne'
    simp [hSum1]
  | succ t ih =>
    have hDrop :
        survivalProb M A (quasiStationary π A) t - survivalProb M A (quasiStationary π A) (t + 1) =
          ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y := by
      unfold survivalProb
      have hNext :
          ∑ y ∈ A, killedDist M A (quasiStationary π A) (t + 1) y =
            ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ A, M.P x y := by
        calc ∑ y ∈ A, killedDist M A (quasiStationary π A) (t + 1) y
            = ∑ y ∈ A, ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * M.P x y :=
              Finset.sum_congr rfl fun y hy => by simp [killedDist, hy]
          _ = ∑ x ∈ A, ∑ y ∈ A, killedDist M A (quasiStationary π A) t x * M.P x y := Finset.sum_comm
          _ = ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ A, M.P x y :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      rw [hNext, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hComp : ∑ y ∈ A, M.P x y + ∑ y ∈ Aᶜ, M.P x y = 1 := by
        rw [Finset.sum_add_sum_compl, M.rowSum x]
      have hSub : 1 - ∑ y ∈ A, M.P x y = ∑ y ∈ Aᶜ, M.P x y := by linarith
      calc killedDist M A (quasiStationary π A) t x -
            killedDist M A (quasiStationary π A) t x * ∑ y ∈ A, M.P x y
          = killedDist M A (quasiStationary π A) t x * (1 - ∑ y ∈ A, M.P x y) := by ring
        _ = killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y := by rw [hSub]
    have hFluxLe :
        ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y ≤
          conductance M π A := by
      unfold conductance
      calc ∑ x ∈ A, killedDist M A (quasiStationary π A) t x * ∑ y ∈ Aᶜ, M.P x y
          ≤ ∑ x ∈ A, (π x / (∑ z ∈ A, π z)) * ∑ y ∈ Aᶜ, M.P x y := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hDom := (killedDistLeQuasiStationary M π A hStat hZA t x).2
            simp only [quasiStationary, hx, ↓reduceIte] at hDom
            exact mul_le_mul_of_nonneg_right hDom (Finset.sum_nonneg fun y _ => M.nonneg x y)
        _ = (∑ x ∈ A, ∑ y ∈ Aᶜ, π x * M.P x y) / (∑ z ∈ A, π z) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, mul_div_right_comm]
    push_cast
    linarith

/-- Edge barrier height `max (V k) (V (k + 1))` on the 1D birth–death chain `{0, ..., N}`. -/
def edgeBarrier (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (V k) (V (k + 1))

/-- Lazy Metropolis right-step rate `(1/2) exp(-β (edgeBarrier V k - V k))`. -/
noncomputable def rightStepRate (V : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V k - V k))

/-- Lazy Metropolis left-step rate `(1/2) exp(-β (edgeBarrier V (k - 1) - V k))`. -/
noncomputable def leftStepRate (V : ℕ → ℝ) (β : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V (k - 1) - V k))

/-- Closed formula for the time from state `m` to the target `N`. It solves the one-step equations
(`metastableEscapeLowerBound`) but is not proved here to be an expected hitting time:
`∑_{k=m}^{N-1} 2 exp(β max(V k, V (k+1))) * ∑_{j=0}^k exp(-β V j)`. -/
noncomputable def birthDeathHitTime (N : ℕ) (V : ℕ → ℝ) (β : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico m N,
    (2 * Real.exp (β * edgeBarrier V k)) *
      ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)

/-- **Discrete Metastable Escape Lower Bound & Freidlin–Wentzell Limit (`metastableEscapeLowerBound`, P4 construction):**
on `{0, ..., N}` (`0 < N`) with well `aWell ≤ sSaddle < N` (`∀ j < N, V aWell ≤ V j` and
`∀ k < N, edgeBarrier V k ≤ edgeBarrier V sSaddle`), letting `ΔV := edgeBarrier V sSaddle - V aWell`:
1. `birthDeathHitTime N V β` solves the exact discrete Poisson boundary problem for every `β : ℝ`.
2. Exponential lower bound: `∀ β ≥ 0, 2 * Real.exp (β * ΔV) ≤ birthDeathHitTime N V β 0`.
3. Matching upper bound: `∀ β ≥ 0, birthDeathHitTime N V β 0 ≤ 2 * (N : ℝ)^2 * Real.exp (β * ΔV)`.
4. Sharp large-deviation limit (zero Itô/Brownian axioms):
   `Filter.Tendsto (fun β => Real.log (birthDeathHitTime N V β 0) / β) Filter.atTop (nhds ΔV)`. -/
@[pillar P4 construction]
theorem metastableEscapeLowerBound {N aWell sSaddle : ℕ}
    (V : ℕ → ℝ) (hN : 0 < N) (haLe : aWell ≤ sSaddle) (hsLt : sSaddle < N)
    (hMin : ∀ j : ℕ, j < N → V aWell ≤ V j)
    (hMax : ∀ k : ℕ, k < N → edgeBarrier V k ≤ edgeBarrier V sSaddle) :
    let ΔV : ℝ := edgeBarrier V sSaddle - V aWell
    (∀ β : ℝ,
      birthDeathHitTime N V β N = 0 ∧
      birthDeathHitTime N V β 0 =
        1 + rightStepRate V β 0 * birthDeathHitTime N V β 1 +
          (1 - rightStepRate V β 0) * birthDeathHitTime N V β 0 ∧
      (∀ m : ℕ, 1 ≤ m → m < N →
        birthDeathHitTime N V β m =
          1 + rightStepRate V β m * birthDeathHitTime N V β (m + 1) +
            leftStepRate V β m * birthDeathHitTime N V β (m - 1) +
            (1 - rightStepRate V β m - leftStepRate V β m) * birthDeathHitTime N V β m)) ∧
    (∀ β : ℝ, 0 ≤ β → 2 * Real.exp (β * ΔV) ≤ birthDeathHitTime N V β 0) ∧
    (∀ β : ℝ, 0 ≤ β → birthDeathHitTime N V β 0 ≤ 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV)) ∧
    Filter.Tendsto (fun β : ℝ => Real.log (birthDeathHitTime N V β 0) / β)
      Filter.atTop (nhds ΔV) := by
  intro ΔV
  have hPoisson : ∀ β : ℝ,
      birthDeathHitTime N V β N = 0 ∧
      birthDeathHitTime N V β 0 =
        1 + rightStepRate V β 0 * birthDeathHitTime N V β 1 +
          (1 - rightStepRate V β 0) * birthDeathHitTime N V β 0 ∧
      (∀ m : ℕ, 1 ≤ m → m < N →
        birthDeathHitTime N V β m =
          1 + rightStepRate V β m * birthDeathHitTime N V β (m + 1) +
            leftStepRate V β m * birthDeathHitTime N V β (m - 1) +
            (1 - rightStepRate V β m - leftStepRate V β m) * birthDeathHitTime N V β m) := by
    intro β
    let F : ℕ → ℝ := fun k =>
      (2 * Real.exp (β * edgeBarrier V k)) * ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
    have hStepDiff : ∀ m : ℕ, m < N →
        birthDeathHitTime N V β m - birthDeathHitTime N V β (m + 1) = F m := by
      intro m hm
      unfold birthDeathHitTime
      have hSplit : Finset.Ico m N = insert m (Finset.Ico (m + 1) N) := by
        ext k
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      have hNotMem : m ∉ Finset.Ico (m + 1) N := by simp
      rw [hSplit, Finset.sum_insert hNotMem]
      dsimp only [F]
      ring
    have hRightFlux : ∀ m : ℕ,
        rightStepRate V β m * F m =
          Real.exp (β * V m) * ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by
      intro m
      unfold rightStepRate
      dsimp only [F]
      have hExp :
          Real.exp (-β * (edgeBarrier V m - V m)) * Real.exp (β * edgeBarrier V m) =
            Real.exp (β * V m) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V m - V m)) *
            (2 * Real.exp (β * edgeBarrier V m) *
              ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j))
          = (Real.exp (-β * (edgeBarrier V m - V m)) * Real.exp (β * edgeBarrier V m)) *
              ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by ring
        _ = Real.exp (β * V m) * ∑ j ∈ Finset.range (m + 1), Real.exp (-β * V j) := by rw [hExp]
    have hLeftFlux : ∀ m : ℕ, 1 ≤ m →
        leftStepRate V β m * F (m - 1) =
          Real.exp (β * V m) * ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by
      intro m hm
      unfold leftStepRate
      dsimp only [F]
      have hRangeEq : m - 1 + 1 = m := by omega
      rw [hRangeEq]
      have hExp :
          Real.exp (-β * (edgeBarrier V (m - 1) - V m)) *
              Real.exp (β * edgeBarrier V (m - 1)) =
            Real.exp (β * V m) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc (1 / 2 : ℝ) * Real.exp (-β * (edgeBarrier V (m - 1) - V m)) *
            (2 * Real.exp (β * edgeBarrier V (m - 1)) *
              ∑ j ∈ Finset.range m, Real.exp (-β * V j))
          = (Real.exp (-β * (edgeBarrier V (m - 1) - V m)) *
                Real.exp (β * edgeBarrier V (m - 1))) *
              ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by ring
        _ = Real.exp (β * V m) * ∑ j ∈ Finset.range m, Real.exp (-β * V j) := by rw [hExp]
    refine ⟨by simp [birthDeathHitTime], ?_, fun m hm1 hmN => ?_⟩
    · have hD0 := hStepDiff 0 hN
      have hR0 := hRightFlux 0
      rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hR0
      have hCancel : Real.exp (β * V 0) * Real.exp (-β * V 0) = 1 := by
        rw [← Real.exp_add, show β * V 0 + -β * V 0 = 0 by ring, Real.exp_zero]
      rw [hCancel] at hR0
      have hMul : rightStepRate V β 0 * (birthDeathHitTime N V β 0 - birthDeathHitTime N V β 1) = 1 := by
        rw [hD0, hR0]
      linarith
    · have hDm := hStepDiff m hmN
      have hDm1 : birthDeathHitTime N V β (m - 1) - birthDeathHitTime N V β m = F (m - 1) := by
        have hSub := hStepDiff (m - 1) (by omega)
        rwa [show m - 1 + 1 = m by omega] at hSub
      have hRm := hRightFlux m
      have hLm := hLeftFlux m hm1
      have hDiffFlux : rightStepRate V β m * F m - leftStepRate V β m * F (m - 1) = 1 := by
        rw [hRm, hLm, Finset.sum_range_succ, mul_add]
        have hCancel : Real.exp (β * V m) * Real.exp (-β * V m) = 1 := by
          rw [← Real.exp_add, show β * V m + -β * V m = 0 by ring, Real.exp_zero]
        linarith
      rw [← hDm, ← hDm1] at hDiffFlux
      linarith
  have hLower : ∀ β : ℝ, 0 ≤ β → 2 * Real.exp (β * ΔV) ≤ birthDeathHitTime N V β 0 := by
    intro β _
    unfold birthDeathHitTime
    have hMemOuter : sSaddle ∈ Finset.Ico 0 N := Finset.mem_Ico.mpr ⟨Nat.zero_le _, hsLt⟩
    have hMemInner : aWell ∈ Finset.range (sSaddle + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le haLe)
    have hInnerGe :
        Real.exp (-β * V aWell) ≤ ∑ j ∈ Finset.range (sSaddle + 1), Real.exp (-β * V j) :=
      Finset.single_le_sum (f := fun j => Real.exp (-β * V j))
        (fun j _ => (Real.exp_pos (-β * V j)).le) hMemInner
    have hTermNonneg : ∀ k ∈ Finset.Ico 0 N,
        0 ≤ (2 * Real.exp (β * edgeBarrier V k)) *
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j) := fun k _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
    have hOuterGe := Finset.single_le_sum hTermNonneg hMemOuter
    have hSingleGe :
        2 * Real.exp (β * ΔV) ≤
          (2 * Real.exp (β * edgeBarrier V sSaddle)) *
            ∑ j ∈ Finset.range (sSaddle + 1), Real.exp (-β * V j) := by
      have hMul := mul_le_mul_of_nonneg_left hInnerGe
        (show 0 ≤ 2 * Real.exp (β * edgeBarrier V sSaddle) by positivity)
      have hExpEq :
          2 * Real.exp (β * edgeBarrier V sSaddle) * Real.exp (-β * V aWell) =
            2 * Real.exp (β * ΔV) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp only [ΔV]
        ring
      linarith
    exact le_trans hSingleGe hOuterGe
  have hUpper : ∀ β : ℝ, 0 ≤ β → birthDeathHitTime N V β 0 ≤ 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV) := by
    intro β hβ
    unfold birthDeathHitTime
    have hTermLe : ∀ k ∈ Finset.Ico 0 N,
        (2 * Real.exp (β * edgeBarrier V k)) *
            (∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)) ≤
          2 * (N : ℝ) * Real.exp (β * ΔV) := by
      intro k hk
      have hkLt : k < N := (Finset.mem_Ico.mp hk).2
      have hEdgeLe :
          Real.exp (β * edgeBarrier V k) ≤ Real.exp (β * edgeBarrier V sSaddle) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hMax k hkLt) hβ)
      have hInnerLe :
          ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j) ≤
            (N : ℝ) * Real.exp (-β * V aWell) := by
        have hEach : ∀ j ∈ Finset.range (k + 1),
            Real.exp (-β * V j) ≤ Real.exp (-β * V aWell) := by
          intro j hj
          have hjLt : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hkLt
          apply Real.exp_le_exp.mpr
          nlinarith [hMin j hjLt]
        calc ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
            ≤ ∑ _j ∈ Finset.range (k + 1), Real.exp (-β * V aWell) := Finset.sum_le_sum hEach
          _ = ((k + 1 : ℕ) : ℝ) * Real.exp (-β * V aWell) := by
                simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (N : ℝ) * Real.exp (-β * V aWell) := by
                apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                exact_mod_cast (Nat.succ_le_of_lt hkLt)
      have hProdLe := mul_le_mul (mul_le_mul_of_nonneg_left hEdgeLe (by norm_num : (0 : ℝ) ≤ 2))
        hInnerLe (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le) (by positivity)
      have hExpEq :
          2 * Real.exp (β * edgeBarrier V sSaddle) * ((N : ℝ) * Real.exp (-β * V aWell)) =
            2 * (N : ℝ) * Real.exp (β * ΔV) := by
        have hMul : Real.exp (β * edgeBarrier V sSaddle) * Real.exp (-β * V aWell) =
            Real.exp (β * ΔV) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [ΔV]
          ring
        calc 2 * Real.exp (β * edgeBarrier V sSaddle) * ((N : ℝ) * Real.exp (-β * V aWell))
            = 2 * (N : ℝ) *
                (Real.exp (β * edgeBarrier V sSaddle) * Real.exp (-β * V aWell)) := by ring
          _ = 2 * (N : ℝ) * Real.exp (β * ΔV) := by rw [hMul]
      linarith
    calc ∑ k ∈ Finset.Ico 0 N,
          (2 * Real.exp (β * edgeBarrier V k)) *
            ∑ j ∈ Finset.range (k + 1), Real.exp (-β * V j)
        ≤ ∑ _k ∈ Finset.Ico 0 N, 2 * (N : ℝ) * Real.exp (β * ΔV) := Finset.sum_le_sum hTermLe
      _ = (N : ℝ) * (2 * (N : ℝ) * Real.exp (β * ΔV)) := by
            simp only [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul]
      _ = 2 * (N : ℝ) ^ 2 * Real.exp (β * ΔV) := by ring
  have hLimit :
      Filter.Tendsto (fun β : ℝ => Real.log (birthDeathHitTime N V β 0) / β) Filter.atTop (nhds ΔV) := by
    have hLowEv : ∀ᶠ β : ℝ in Filter.atTop,
        ΔV + Real.log 2 / β ≤ Real.log (birthDeathHitTime N V β 0) / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hL := hLower β hβ.le
      have hPos2 : 0 < 2 * Real.exp (β * ΔV) := by positivity
      have hLog := Real.log_le_log hPos2 hL
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hβ.le
      have hEq : (Real.log 2 + β * ΔV) / β = ΔV + Real.log 2 / β := by
        field_simp [hβ.ne']
        ring
      linarith
    have hUpEv : ∀ᶠ β : ℝ in Filter.atTop,
        Real.log (birthDeathHitTime N V β 0) / β ≤ ΔV + Real.log (2 * (N : ℝ) ^ 2) / β := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
      have hL := hLower β hβ.le
      have hU := hUpper β hβ.le
      have hPosT : 0 < birthDeathHitTime N V β 0 := lt_of_lt_of_le (by positivity) hL
      have hNPos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have h2NPos : 0 < 2 * (N : ℝ) ^ 2 := by positivity
      have hLog := Real.log_le_log hPosT hU
      rw [Real.log_mul h2NPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLog
      have hDiv := div_le_div_of_nonneg_right hLog hβ.le
      have hEq : (Real.log (2 * (N : ℝ) ^ 2) + β * ΔV) / β =
          ΔV + Real.log (2 * (N : ℝ) ^ 2) / β := by
        field_simp [hβ.ne']
        ring
      linarith
    have hLowLim : Filter.Tendsto (fun β : ℝ => ΔV + Real.log 2 / β) Filter.atTop (nhds ΔV) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := ΔV)).add
          ((tendsto_const_nhds (x := Real.log 2)).div_atTop Filter.tendsto_id)
    have hUpLim :
        Filter.Tendsto (fun β : ℝ => ΔV + Real.log (2 * (N : ℝ) ^ 2) / β)
          Filter.atTop (nhds ΔV) := by
      simpa [add_zero] using
        (tendsto_const_nhds (x := ΔV)).add
          ((tendsto_const_nhds (x := Real.log (2 * (N : ℝ) ^ 2))).div_atTop Filter.tendsto_id)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowLim hUpLim hLowEv hUpEv
  exact ⟨hPoisson, hLower, hUpper, hLimit⟩

/-! ## 7. A Cauchy–Schwarz Floor on Static Edge Fluxes & Linear Slack Conditions -/

/-- Exact logarithmic thermodynamic-uncertainty inequality for strictly positive edge fluxes
`a, b > 0`: `2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b)`. -/
theorem turEdgeLogInequality {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hgDeriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have htPos : 0 < t := ht
    have htpPos : 0 < t + 1 := by linarith
    have hLog := Real.hasDerivAt_log htPos.ne'
    have hNum : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
    have hDen : HasDerivAt (fun s => s + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const 1
    have hQuot := hNum.div hDen htpPos.ne'
    have hComb := hLog.sub hQuot
    have hEqDeriv : t⁻¹ - (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 =
        (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp [htPos.ne', htpPos.ne']
      ring
    rwa [hEqDeriv] at hComb
  have hgMono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
    · exact fun t ht => (hgDeriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hgDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htPos : 0 < t := interior_subset ht
      rw [(hgDeriv t htPos).deriv]
      positivity
  have hgOne : g 1 = 0 := by
    dsimp only [g]
    norm_num [Real.log_one]
  let x : ℝ := a / b
  have hxPos : 0 < x := div_pos ha hb
  have hxNonneg : 0 ≤ (x - 1) * g x := by
    rcases le_or_gt 1 x with hGe | hLt
    · have hG : 0 ≤ g x := by
        simpa [hgOne] using hgMono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hxPos hGe
      exact mul_nonneg (sub_nonneg.mpr hGe) hG
    · have hG : g x ≤ 0 := by
        simpa [hgOne] using hgMono hxPos (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) hLt.le
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hLt.le) hG
  have hDiffNonneg : 0 ≤ (a - b) * Real.log (a / b) - 2 * (a - b) ^ 2 / (a + b) := by
    have hScaled : 0 ≤ b * ((x - 1) * g x) := mul_nonneg hb.le hxNonneg
    have hIdentity :
        b * ((x - 1) * g x) = (a - b) * Real.log (a / b) - 2 * (a - b) ^ 2 / (a + b) := by
      dsimp only [g, x]
      have habPos : 0 < a + b := add_pos ha hb
      field_simp [hb.ne', habPos.ne']
    linarith
  linarith

/-- A finite list of edges, each with a strictly positive forward and backward number. There is no
state space and no Markov process here. -/
structure FluxNetwork (ι : Type*) [Fintype ι] where
  fwd : ι → ℝ
  bwd : ι → ℝ
  fwdPos : ∀ e : ι, 0 < fwd e
  bwdPos : ∀ e : ι, 0 < bwd e

/-- Total continuous entropy-production rate `Σ = ∑ e, (fwd e - bwd e) log(fwd e / bwd e)`. -/
noncomputable def networkEntropyRate {ι : Type*} [Fintype ι] (F : FluxNetwork ι) : ℝ :=
  ∑ e : ι, (F.fwd e - F.bwd e) * Real.log (F.fwd e / F.bwd e)

/-- Weighted steady-state probability current `J = ∑ e, wt e * (fwd e - bwd e)`. -/
def networkCurrent {ι : Type*} [Fintype ι] (F : FluxNetwork ι) (wt : ι → ℝ) : ℝ :=
  ∑ e : ι, wt e * (F.fwd e - F.bwd e)

/-- Weighted dynamical activity variance proxy `D = ∑ e, wt e ^ 2 * (fwd e + bwd e) / 2`. -/
noncomputable def networkActivityVar {ι : Type*} [Fintype ι] (F : FluxNetwork ι) (wt : ι → ℝ) : ℝ :=
  ∑ e : ι, (wt e) ^ 2 * (F.fwd e + F.bwd e) / 2

/-- **Static Flux-Network Cauchy–Schwarz Entropy-Rate Bound (`turPositiveEntropyRateFloor`, P2 construction):**
Here `FluxNetwork` is a static finite record of positive edge quantities `(fwd, bwd : ι → ℝ⁺)`
with no state space, Markov generator, or stationary distribution; `networkEntropyRate F` and
`networkActivityVar F wt` are static sums over `ι`. For every `F` and edge weight `wt`:
1. `0 ≤ networkEntropyRate F`;
2. `(networkCurrent F wt) ^ 2 ≤ networkEntropyRate F * networkActivityVar F wt` (Cauchy–Schwarz +
   `turEdgeLogInequality`);
3. Any non-zero edge-weighted sum (`networkCurrent F wt ≠ 0`) forces `0 < networkActivityVar F wt`
   and `0 < J ^ 2 / D ≤ networkEntropyRate F`. -/
@[pillar P2 construction]
theorem fluxActivityCauchySchwarzFloor {ι : Type*} [Fintype ι]
    (F : FluxNetwork ι) (wt : ι → ℝ) :
    0 ≤ networkEntropyRate F ∧
    (networkCurrent F wt) ^ 2 ≤ networkEntropyRate F * networkActivityVar F wt ∧
    (networkCurrent F wt ≠ 0 →
      0 < networkActivityVar F wt ∧
      0 < (networkCurrent F wt) ^ 2 / networkActivityVar F wt ∧
      (networkCurrent F wt) ^ 2 / networkActivityVar F wt ≤ networkEntropyRate F) := by
  have hEdgeNonneg : ∀ e : ι,
      0 ≤ (F.fwd e - F.bwd e) * Real.log (F.fwd e / F.bwd e) := by
    intro e
    have hTur := turEdgeLogInequality (F.fwdPos e) (F.bwdPos e)
    have hDen : 0 < F.fwd e + F.bwd e := add_pos (F.fwdPos e) (F.bwdPos e)
    have hSq : 0 ≤ 2 * (F.fwd e - F.bwd e) ^ 2 / (F.fwd e + F.bwd e) := by positivity
    linarith
  have hSigmaNonneg : 0 ≤ networkEntropyRate F :=
    Finset.sum_nonneg fun e _ => hEdgeNonneg e
  let halfAct : ι → ℝ := fun e => (F.fwd e + F.bwd e) / 2
  have hHalfPos : ∀ e : ι, 0 < halfAct e := fun e => by
    dsimp only [halfAct]
    linarith [F.fwdPos e, F.bwdPos e]
  let u : ι → ℝ := fun e => wt e * Real.sqrt (halfAct e)
  let v : ι → ℝ := fun e => (F.fwd e - F.bwd e) / Real.sqrt (halfAct e)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hSumUV : ∑ e : ι, u e * v e = networkCurrent F wt := by
    unfold networkCurrent
    refine Finset.sum_congr rfl fun e _ => ?_
    have hSqrtNe : Real.sqrt (halfAct e) ≠ 0 := (Real.sqrt_pos.mpr (hHalfPos e)).ne'
    dsimp only [u, v]
    field_simp [hSqrtNe]
  have hSumU : ∑ e : ι, u e ^ 2 = networkActivityVar F wt := by
    unfold networkActivityVar
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [u, halfAct]
    rw [mul_pow, Real.sq_sqrt (by linarith [F.fwdPos e, F.bwdPos e])]
    ring
  have hSumV : ∑ e : ι, v e ^ 2 ≤ networkEntropyRate F := by
    unfold networkEntropyRate
    refine Finset.sum_le_sum fun e _ => ?_
    have hTur := turEdgeLogInequality (F.fwdPos e) (F.bwdPos e)
    have hEqV : v e ^ 2 = 2 * (F.fwd e - F.bwd e) ^ 2 / (F.fwd e + F.bwd e) := by
      dsimp only [v, halfAct]
      rw [div_pow, Real.sq_sqrt (by linarith [F.fwdPos e, F.bwdPos e])]
      have hSumNe : F.fwd e + F.bwd e ≠ 0 := (add_pos (F.fwdPos e) (F.bwdPos e)).ne'
      field_simp [hSumNe]
    linarith
  have hActNonneg : 0 ≤ networkActivityVar F wt := by
    unfold networkActivityVar
    refine Finset.sum_nonneg fun e _ => ?_
    have hSumPos : 0 < F.fwd e + F.bwd e := add_pos (F.fwdPos e) (F.bwdPos e)
    positivity
  have hBound : (networkCurrent F wt) ^ 2 ≤ networkEntropyRate F * networkActivityVar F wt := by
    rw [hSumUV, hSumU] at hCS
    calc (networkCurrent F wt) ^ 2
        ≤ networkActivityVar F wt * ∑ e : ι, v e ^ 2 := hCS
      _ ≤ networkActivityVar F wt * networkEntropyRate F :=
          mul_le_mul_of_nonneg_left hSumV hActNonneg
      _ = networkEntropyRate F * networkActivityVar F wt := mul_comm _ _
  refine ⟨hSigmaNonneg, hBound, ?_⟩
  intro hJNe
  have hJ2Pos : 0 < (networkCurrent F wt) ^ 2 := sq_pos_of_ne_zero hJNe
  have hActPos : 0 < networkActivityVar F wt := by
    by_contra hLe
    have hZero : networkActivityVar F wt = 0 := le_antisymm (not_lt.mp hLe) hActNonneg
    rw [hZero, mul_zero] at hBound
    linarith
  refine ⟨hActPos, div_pos hJ2Pos hActPos, (div_le_iff₀ hActPos).mpr hBound⟩

/-- generalized free-energy viability predicate combining external drive `wExt` and information
feedback margin `infoGain` (`kT * I_fb`) against maintenance dissipation rate `sigmaDiss`. -/
def dissipativeViable (wExt sigmaDiss infoGain : ℝ) : Prop :=
  sigmaDiss ≤ wExt + infoGain

/-- **Three-Regime Static & Escape Parameter Separation (`threeRazorDissipativeSeparation`, P2 construction, refines `Dao.Analysis.Dynamics.metastableEscapeLowerBound`):**
In this statement `tauRelax`, `tauCtrl`, `sigmaDiss`, `infoGain` are free real parameters and
`dissipativeViable wExt sigmaDiss infoGain` is defined directly as `sigmaDiss ≤ wExt + infoGain`
(not derived from an underlying feedback-control dynamics):
1. **Balanced Edge Regime (`fwd = bwd`):** `networkCurrent = 0` and `networkEntropyRate = 0`;
2. **Imbalanced Static Network (`J ≠ 0`):** obeys `0 < J ^ 2 / D ≤ Σ` (`turPositiveEntropyRateFloor`),
   while `dissipativeViable wExt sigmaDiss 0` fails whenever `wExt < sigmaDiss`;
3. **Shifted Threshold Parameter (`infoGain > 0`, `J ≠ 0`, `ΔV > 0`):**
   - Shifts the linear threshold `sigmaDiss ≤ wExt + infoGain` across `[sigmaDiss - infoGain, sigmaDiss)`;
   - Combines `hTauOrder : 0 < tauRelax < tauCtrl` with the `metastableEscapeLowerBound`
     threshold on `birthDeathHitTime N V β 0` for `β ≥ max 1 (Real.log (max 1 tauCtrl) / ΔV)`;
4. **Explicit Concrete Witness** on `Unit` with `N = 2`. -/
@[pillar P2 construction, refines metastableEscapeLowerBound]
theorem linearSlackWindowSeparation {ι : Type*} [Fintype ι]
    (FEq FAct : FluxNetwork ι) (wt : ι → ℝ)
    (hEq : ∀ e : ι, FEq.fwd e = FEq.bwd e) (hActJ : networkCurrent FAct wt ≠ 0)
    {N aWell sSaddle : ℕ} (V : ℕ → ℝ) (hN : 0 < N) (haLe : aWell ≤ sSaddle) (hsLt : sSaddle < N)
    (hMin : ∀ j : ℕ, j < N → V aWell ≤ V j)
    (hMax : ∀ k : ℕ, k < N → edgeBarrier V k ≤ edgeBarrier V sSaddle)
    (hBarrierPos : 0 < edgeBarrier V sSaddle - V aWell)
    (tauRelax tauCtrl sigmaDiss infoGain : ℝ)
    (hTauOrder : 0 < tauRelax ∧ tauRelax < tauCtrl) (hInfoPos : 0 < infoGain) :
    (networkCurrent FEq wt = 0 ∧ networkEntropyRate FEq = 0) ∧
    (0 < (networkCurrent FAct wt) ^ 2 / networkActivityVar FAct wt ∧
     (networkCurrent FAct wt) ^ 2 / networkActivityVar FAct wt ≤ networkEntropyRate FAct) ∧
    (∀ wExt : ℝ, sigmaDiss - infoGain ≤ wExt → wExt < sigmaDiss →
      ¬ dissipativeViable wExt sigmaDiss 0 ∧ dissipativeViable wExt sigmaDiss infoGain) ∧
    (∃ wExt : ℝ, sigmaDiss - infoGain ≤ wExt ∧ wExt < sigmaDiss ∧
      ¬ dissipativeViable wExt sigmaDiss 0 ∧ dissipativeViable wExt sigmaDiss infoGain) ∧
    (let ΔV : ℝ := edgeBarrier V sSaddle - V aWell
     let betaThresh : ℝ := max 1 (Real.log (max 1 tauCtrl) / ΔV)
     ∀ β : ℝ, betaThresh ≤ β →
       tauRelax < tauCtrl ∧ tauCtrl < birthDeathHitTime N V β 0) ∧
    (∃ (f0 f1 : FluxNetwork Unit) (w0 : Unit → ℝ) (v2 : ℕ → ℝ),
      (networkCurrent f0 w0 = 0 ∧ networkEntropyRate f0 = 0) ∧
      (networkCurrent f1 w0 ≠ 0 ∧ 0 < networkEntropyRate f1) ∧
      (¬ dissipativeViable 3 4 0 ∧ dissipativeViable 3 4 2) ∧
      (1 : ℝ) < birthDeathHitTime 2 v2 2 0) := by
  have hTur := fluxActivityCauchySchwarzFloor FAct wt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · unfold networkCurrent
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hEq e, sub_self, mul_zero]
    · unfold networkEntropyRate
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hEq e, sub_self, zero_mul]
  · obtain ⟨_, hFloorPos, hFloorLe⟩ := hTur.2.2 hActJ
    exact ⟨hFloorPos, hFloorLe⟩
  · intro wExt hLow hHigh
    unfold dissipativeViable
    constructor <;> linarith
  · refine ⟨sigmaDiss - infoGain / 2, by linarith, by linarith, ?_, ?_⟩ <;>
      · unfold dissipativeViable; linarith
  · intro ΔV betaThresh β hBeta
    have hTauPos : 0 < tauCtrl := lt_trans hTauOrder.1 hTauOrder.2
    have hBetaNonneg : 0 ≤ β := by
      have h1 : (1 : ℝ) ≤ betaThresh := le_max_left _ _
      linarith
    have hLogBound : Real.log (max 1 tauCtrl) / ΔV ≤ β :=
      le_trans (le_max_right _ _) hBeta
    have hProdBound : Real.log (max 1 tauCtrl) ≤ β * ΔV :=
      (div_le_iff₀ hBarrierPos).mp hLogBound
    have hExpBound : max 1 tauCtrl ≤ Real.exp (β * ΔV) := by
      calc max 1 tauCtrl
          = Real.exp (Real.log (max 1 tauCtrl)) :=
            (Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_left 1 tauCtrl))).symm
        _ ≤ Real.exp (β * ΔV) := Real.exp_le_exp.mpr hProdBound
    have hEsc := (metastableEscapeLowerBound V hN haLe hsLt hMin hMax).2.1 β hBetaNonneg
    have hTauLeExp : tauCtrl ≤ Real.exp (β * ΔV) := le_trans (le_max_right 1 tauCtrl) hExpBound
    refine ⟨hTauOrder.2, ?_⟩
    linarith
  · let f0 : FluxNetwork Unit := ⟨fun _ => 1, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num⟩
    let f1 : FluxNetwork Unit := ⟨fun _ => 2, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num⟩
    let w0 : Unit → ℝ := fun _ => 1
    let v2 : ℕ → ℝ := fun k => if k = 0 then 0 else 1
    have hf1J : networkCurrent f1 w0 ≠ 0 := by
      simp [networkCurrent, f1, w0]
      norm_num
    have hf1Tur := (fluxActivityCauchySchwarzFloor f1 w0).2.2 hf1J
    have hHitGt : (1 : ℝ) < birthDeathHitTime 2 v2 2 0 := by
      have hv0 : v2 0 = 0 := if_pos rfl
      have hvLe : ∀ n : ℕ, v2 n ≤ 1 := fun n => by
        dsimp only [v2]
        split_ifs <;> norm_num
      have hvNonneg : ∀ n : ℕ, 0 ≤ v2 n := fun n => by
        dsimp only [v2]
        split_ifs <;> norm_num
      have hvMin : ∀ j : ℕ, j < 2 → v2 0 ≤ v2 j := fun j _ => by
        rw [hv0]
        exact hvNonneg j
      have hEb1 : edgeBarrier v2 1 = 1 := by
        unfold edgeBarrier
        have h1 : v2 1 = 1 := by dsimp only [v2]; simp
        have h2 : v2 2 = 1 := by dsimp only [v2]; simp
        rw [h1, h2, max_self]
      have hvMax : ∀ k : ℕ, k < 2 → edgeBarrier v2 k ≤ edgeBarrier v2 1 := fun k _ => by
        rw [hEb1]
        exact max_le (hvLe k) (hvLe (k + 1))
      have hEsc := (metastableEscapeLowerBound v2 (by norm_num) (by omega) (by omega) hvMin hvMax).2.1
        2 (by norm_num)
      have hDelta : (0 : ℝ) ≤ 2 * (edgeBarrier v2 1 - v2 0) := by
        rw [hEb1, hv0]
        norm_num
      have hExpGe : (1 : ℝ) ≤ Real.exp (2 * (edgeBarrier v2 1 - v2 0)) := Real.one_le_exp hDelta
      linarith
    refine ⟨f0, f1, w0, v2, ?_, ⟨hf1J, ?_⟩, ?_, hHitGt⟩
    · constructor
      · simp [networkCurrent, f0, w0]
      · simp [networkEntropyRate, f0]
    · exact lt_of_lt_of_le hf1Tur.2.1 hf1Tur.2.2
    · unfold dissipativeViable; constructor <;> norm_num


/-- Compatibility alias for `fluxActivityCauchySchwarzFloor` (former name `turPositiveEntropyRateFloor`). -/
abbrev turPositiveEntropyRateFloor := @fluxActivityCauchySchwarzFloor

/-- Compatibility alias for `linearSlackWindowSeparation` (former name `threeRazorDissipativeSeparation`). -/
abbrev threeRazorDissipativeSeparation := @linearSlackWindowSeparation


end Dao.Analysis.Dynamics.MetastabilityAndFlux
