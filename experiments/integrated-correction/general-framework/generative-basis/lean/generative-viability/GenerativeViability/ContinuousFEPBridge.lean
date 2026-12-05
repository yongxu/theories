import GenerativeViability.Core
import ObservationalChannels.ObservationalFidelity
import FreeEnergyReals
import ExpectedFreeEnergyReals
import ProbabilityCore.DonskerVaradhan
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Continuous & Variational FEP Bridge (`GenerativeViability.ContinuousFEPBridge`)

Stage 2B, 27 November 2026 on branch `feat/generative-viability-core-20261127`.
Layer 2 (`L2`) bridge leaf connecting `GenerativeViability.Core` (`L1`) to
`ObservationalFidelity`, `Becoming.FreeEnergy`, and `Becoming.ExpectedFreeEnergy`:

1. **Concrete Refining Contraction:**
   - `viable_kernel_via_slack_refinement`: wraps `ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim`
     under `ε ≤ (1 - α) * Δ` and `d₀ ≤ Δ`.
   - `refined_macro_kernel_certifies_viability`: concrete `Fin 3` micro Markov kernel `K`
     comparing coarse projection `coarseProj32 : Fin 3 → Fin 2` (proving `rowDefect = 1/4`
     for `coarseMacroKernel`, exact `rowDefect = 1/8` sharpness for `sharpMacroKernel`—which
     meets `ε ≤ (1 - α) * Δ` at `Δ = 1/8, α = 0`—and the universal `α`-quantified impossibility
     wall that *every* macro kernel `M : FinKernel (Fin 2) (Fin 2)` and *every* `α : ℝ` with
     `0 ≤ α` has `∃ u : Fin 3, 1/8 ≤ rowDefect coarseProj32 K M u` and
     `(1 - α) * (1/10) < rowDefect coarseProj32 K M u`, ruling out `Δ = 1/10` or any `Δ < 1/8`)
     against `f₁ = id : Fin 3 → Fin 3` (which achieves `ε₁ = 0 ≤ (1 - 1/2) * Δ` for all `Δ ≥ 0`,
     and specifically at `Δ = 1/10`, honestly by lifting to the micro state space, certifying
     micro `Becoming.Viability.Kernel`).
2. **Dual-Branch Variational Functional `l2Burden` (`J_L2(O, a, q; τ)`):**
   `l2Burden` at `τ = 0` (`min_a sup_q` with `loss = stepDraw`) and `τ = 1` (`inf_q` with
   `loss = -Real.log ∘ lik`) are two specializations of one algebraic expression:
   - `variational_burden_minimax_at_zero` (`τ = 0`): minimax over actions and fiber distributions
     equals `Core.totalBurden` (via Dirac point masses attaining the supremum on a nonempty fiber).
   - `variational_burden_freeEnergy_and_cone_iff` (`τ = 1`): pointwise identity with
     `FreeEnergy.freeEnergy + c_O`, infimum at `FreeEnergy.posterior`, and cone feasibility iff
     `FreeEnergy.divergence S q (posterior S p) ≤ (res - floor - c_O) + Real.log (∑ u ∈ S, p u)`.
   - `expectedFreeEnergy_policy_compatibility`: algebraic identity on shared `c_O` showing
     `risk + ambiguity + c_O = -epistemic - pragmatic + c_O`.
3. **Two-Tier Separation (`C4(a)` & `C4(b)`):**
   - `two_world_exteroceptive_wall`: 2-world `Bool` plant (`R₀ = 6, floor = 1, renewal = 0`,
     constant sensory likelihood `A _ () = 1` with `epistemic = 0`), proving every 5-step
     observation-only action sequence collapses (`≤ 0 < 1`) in one world, while `Core.closedLoopStep`
     probes at `t = 0` (`probeDraw = 1`) and holds `res = 5 ≥ 1` forever in both worlds.
   - `phase_coupled_fixed_partition_wall`: 3-state `Core.phasePlant`, separating `Core.closedLoopStep`
     (with `Core.phaseInv`, switching at `t = 1` and sustaining `res ≥ 1` forever) from the two
     named fixed partitions `O₀ = {p0}|{p1a,p1b}` (drains `4 → 7 → 2 → 0 < 1`) and
     `O_fine = {p0}|{p1a}|{p1b}` (violates at `t = 0`: `5 > 4`), noting that the alternative
     fixed partition `{p0, p1a}|{p1b}` stays viable.
4. **Continuous Donsker–Varadhan Unification (`θ ∈ (0, ∞]`, additive Core Kernel II bridge):**
   - `l2Burden_eq_neg_dvObjective_add_iface` & `donskerVaradhan_supersedes_binary_tau_switch`:
     links `l2Burden` at `τ = 1` to `-ProbabilityCore.DonskerVaradhan.dvObjective` at `θ = 1`
     (exact Bayesian free energy, surprisal, and tilted posterior), links the `τ = 0` minimax
     (`variational_burden_minimax_at_zero` / `totalBurden`) to the continuous `θ → +∞` limit
     (`dv_atTop_min_act_recovers_totalBurden`), and exposes the `θ > 0` risk-neutral expectation
     floor (`expected_le_riskSensitiveValue`), `θ`-monotonicity, and `θ → 0⁺` limit
     (`tendsto_riskSensitiveValue_zero_right`).
-/

namespace GenerativeViability

open Becoming
open ObservationalFidelity
open Becoming.FreeEnergy
open Becoming.ExpectedFreeEnergy

/-! ## 1. Concrete Refining Contraction -/

theorem viable_kernel_via_slack_refinement {U O : Type*} [Fintype U] [Fintype O]
    (f : U → O) (K : FinKernel U U) (L : FinKernel O O) {α ε : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 ≤ ε)
    (hL : ∀ o o', tvDist (L o) (L o') ≤ α)
    (hrow : ∀ u, rowDefect f K L u ≤ ε)
    {guardQ invQ : FinDist O → Prop} {guardS : FinDist U → Prop}
    (cert : Becoming.Viability.Certificate
      (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel L lam)) guardQ invQ)
    (Δ d₀ : ℝ) (hd0 : 0 ≤ d₀) (hd0Le : d₀ ≤ Δ) (hSlack : ε ≤ (1 - α) * Δ)
    (hguard : ∀ lam p, guardQ lam → tvDist (pushforward f p) lam ≤ Δ → guardS p)
    {p₀ : FinDist U} (lam₀ : FinDist O)
    (dist0 : tvDist (pushforward f p₀) lam₀ ≤ d₀) (init : invQ lam₀) :
    Becoming.Viability.Kernel
      (Becoming.Assurance.ofMap (fun p (_ : Unit) => pushKernel K p)) guardS p₀ := by
  have hOneSubPos : 0 < 1 - α := sub_pos.mpr hα1
  have hEpsDiv : ε / (1 - α) ≤ Δ := (div_le_iff₀ hOneSubPos).mpr (by simpa [mul_comm] using hSlack)
  have hMaxLe : max d₀ (ε / (1 - α)) ≤ Δ := max_le hd0Le hEpsDiv
  exact ObservationalFidelity.kernel_contraction_tube_via_metricLaxSim
    f K L hα0 hα1 hε0 hL hrow cert d₀ hd0
    (fun lam p hQ hDist => hguard lam p hQ (le_trans hDist hMaxLe))
    lam₀ dist0 init

noncomputable def refinedMicroKernel : FinKernel (Fin 3) (Fin 3)
  | ⟨0, _⟩ => ⟨![1 / 2, 0, 1 / 2],
      fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num⟩
  | ⟨1, _⟩ => ⟨![1 / 4, 1 / 2, 1 / 4],
      fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num⟩
  | ⟨2, _⟩ => ⟨![1 / 4, 1 / 4, 1 / 2],
      fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; norm_num⟩

def coarseProj32 : Fin 3 → Fin 2
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩

noncomputable def fairFin2Dist : FinDist (Fin 2) where
  w _ := 1 / 2
  nonneg _ := by norm_num
  sum_eq_one := by simp

noncomputable def coarseMacroKernel : FinKernel (Fin 2) (Fin 2) :=
  fun _ => fairFin2Dist

noncomputable def sharpMacroKernel : FinKernel (Fin 2) (Fin 2) :=
  fun _ => ⟨![5 / 8, 3 / 8],
    fun i => by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩

theorem refined_macro_kernel_certifies_viability :
    (rowDefect coarseProj32 refinedMicroKernel coarseMacroKernel ⟨1, by decide⟩ = 1 / 4 ∧
      ∀ u, rowDefect coarseProj32 refinedMicroKernel coarseMacroKernel u ≤ 1 / 4) ∧
    (∀ u : Fin 3, rowDefect coarseProj32 refinedMicroKernel sharpMacroKernel u = 1 / 8) ∧
    (∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
      ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u ∧
        (1 - α) * (1 / 10 : ℝ) < rowDefect coarseProj32 refinedMicroKernel M u) ∧
    (∀ u, rowDefect id refinedMicroKernel refinedMicroKernel u = 0) ∧
    (∀ o o', tvDist (refinedMicroKernel o) (refinedMicroKernel o') ≤ (1 / 2 : ℝ)) ∧
    ((0 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * (1 / 10 : ℝ) ∧
      ∀ Δ : ℝ, 0 ≤ Δ → (0 : ℝ) ≤ (1 - (1 / 2 : ℝ)) * Δ) ∧
    (∀ {guardQ invQ : FinDist (Fin 3) → Prop} {guardS : FinDist (Fin 3) → Prop},
      Becoming.Viability.Certificate
        (Becoming.Assurance.ofMap (fun lam (_ : Unit) => pushKernel refinedMicroKernel lam))
        guardQ invQ →
      ∀ (Δ d₀ : ℝ), 0 ≤ d₀ → d₀ ≤ Δ →
      (∀ lam p, guardQ lam → tvDist p lam ≤ Δ → guardS p) →
      ∀ {p₀ : FinDist (Fin 3)} (lam₀ : FinDist (Fin 3)),
        tvDist p₀ lam₀ ≤ d₀ → invQ lam₀ →
        Becoming.Viability.Kernel
          (Becoming.Assurance.ofMap (fun p (_ : Unit) => pushKernel refinedMicroKernel p))
          guardS p₀) := by
  have hCoarseRow1 : rowDefect coarseProj32 refinedMicroKernel coarseMacroKernel ⟨1, by decide⟩ = 1 / 4 := by
    simp [rowDefect, tvDist, FiniteProb.tvDist, pushforward, FiniteProb.pushforward,
      coarseMacroKernel, fairFin2Dist, refinedMicroKernel, coarseProj32,
      Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hCoarseAll : ∀ u, rowDefect coarseProj32 refinedMicroKernel coarseMacroKernel u ≤ 1 / 4 := by
    intro u
    fin_cases u
    · simp [rowDefect, tvDist, FiniteProb.tvDist, pushforward, FiniteProb.pushforward,
        coarseMacroKernel, fairFin2Dist, refinedMicroKernel, coarseProj32,
        Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [hCoarseRow1]
    · simp [rowDefect, tvDist, FiniteProb.tvDist, pushforward, FiniteProb.pushforward,
        coarseMacroKernel, fairFin2Dist, refinedMicroKernel, coarseProj32,
        Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
  have hSharp : ∀ u : Fin 3, rowDefect coarseProj32 refinedMicroKernel sharpMacroKernel u = 1 / 8 := by
    intro u
    fin_cases u <;>
      · simp [rowDefect, tvDist, FiniteProb.tvDist, pushforward, FiniteProb.pushforward,
          sharpMacroKernel, refinedMicroKernel, coarseProj32,
          Fin.sum_univ_two, Fin.sum_univ_three]
        norm_num
  have hCoarseWall : ∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
      ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u ∧
        (1 - α) * (1 / 10 : ℝ) < rowDefect coarseProj32 refinedMicroKernel M u := by
    intro M α hα
    let u0 : Fin 3 := ⟨0, by decide⟩
    let u1 : Fin 3 := ⟨1, by decide⟩
    let p0 := pushforward coarseProj32 (refinedMicroKernel u0)
    let p1 := pushforward coarseProj32 (refinedMicroKernel u1)
    have hDist01 : tvDist p0 p1 = (1 / 4 : ℝ) := by
      simp [p0, p1, u0, u1, tvDist, FiniteProb.tvDist, FiniteProb.pushforward,
        refinedMicroKernel, coarseProj32, Fin.sum_univ_two, Fin.sum_univ_three]
      norm_num
    have hTri : tvDist p0 p1 ≤
        rowDefect coarseProj32 refinedMicroKernel M u0 +
          rowDefect coarseProj32 refinedMicroKernel M u1 := by
      have h0 := tvDist_triangle p0 (M ⟨0, by decide⟩) p1
      have hSymm : tvDist (M ⟨0, by decide⟩) p1 = tvDist p1 (M ⟨0, by decide⟩) :=
        tvDist_symm (M ⟨0, by decide⟩) p1
      have hDef0 : rowDefect coarseProj32 refinedMicroKernel M u0 = tvDist p0 (M ⟨0, by decide⟩) := rfl
      have hDef1 : rowDefect coarseProj32 refinedMicroKernel M u1 = tvDist p1 (M ⟨0, by decide⟩) := rfl
      linarith
    have hAlphaBound : (1 - α) * (1 / 10 : ℝ) ≤ 1 / 10 := by nlinarith
    by_cases h0 : (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u0
    · exact ⟨u0, h0, by linarith⟩
    · have h1 : (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u1 := by linarith
      exact ⟨u1, h1, by linarith⟩
  have hPushId : ∀ p : FinDist (Fin 3), pushforward id p = p := by
    intro p
    refine FinDist.ext fun y => ?_
    simp only [pushforward, FiniteProb.pushforward, id_eq]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hFineZero : ∀ u, rowDefect id refinedMicroKernel refinedMicroKernel u = 0 := by
    intro u
    unfold rowDefect
    rw [hPushId (refinedMicroKernel u)]
    exact tvDist_self (refinedMicroKernel u)
  have hDobrushin : ∀ o o', tvDist (refinedMicroKernel o) (refinedMicroKernel o') ≤ (1 / 2 : ℝ) := by
    intro o o'
    fin_cases o <;> fin_cases o' <;>
      · simp [tvDist, FiniteProb.tvDist, refinedMicroKernel, Fin.sum_univ_three]
        try norm_num
  refine ⟨⟨hCoarseRow1, hCoarseAll⟩, hSharp, hCoarseWall, hFineZero, hDobrushin,
    ⟨by norm_num, fun Δ hΔ => by linarith⟩, ?_⟩
  intro guardQ invQ guardS cert Δ d₀ hd0 hd0Le hguard p₀ lam₀ hDist0 hInit
  refine viable_kernel_via_slack_refinement id refinedMicroKernel refinedMicroKernel
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (le_refl 0)
    hDobrushin (fun u => le_of_eq (hFineZero u)) cert Δ d₀ hd0 hd0Le
    (by linarith [le_trans hd0 hd0Le])
    (fun lam p hQ hD => hguard lam p hQ (by simpa [hPushId p] using hD))
    lam₀ (by simpa [hPushId p₀] using hDist0) hInit

/-! ## 2. Dual-Branch Variational Functional `J_L2(O, a, q; τ)` -/

noncomputable def l2Burden {U Act : Type} (S : Finset U) (q π : U → ℝ)
    (loss : U → Act → ℝ) (ifaceDraw : Partition U → Nat) (O : Partition U)
    (a : Act) (τ : ℝ) : ℝ :=
  (∑ u ∈ S, q u * loss u a) + τ * Becoming.FreeEnergy.divergence S q π + (ifaceDraw O : ℝ)

def IsDistOn {U : Type*} (F : Finset U) (q : U → ℝ) : Prop :=
  (∀ u ∈ F, 0 ≤ q u) ∧ ∑ u ∈ F, q u = 1

theorem l2Burden_zero_eq_sum {U Act : Type} (F : Finset U) (q π : U → ℝ)
    (loss : U → Act → ℝ) (ifaceDraw : Partition U → Nat) (O : Partition U) (a : Act) :
    l2Burden F q π loss ifaceDraw O a 0 = (∑ u ∈ F, q u * loss u a) + (ifaceDraw O : ℝ) := by
  unfold l2Burden
  ring

theorem sum_mul_le_sup_of_dist {U : Type*} (F : Finset U) (hNe : F.Nonempty)
    (q g : U → ℝ) (hq : IsDistOn F q) :
    ∑ u ∈ F, q u * g u ≤ F.sup' hNe g := by
  calc
    ∑ u ∈ F, q u * g u ≤ ∑ u ∈ F, q u * F.sup' hNe g :=
      Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (Finset.le_sup' g hu) (hq.1 u hu)
    _ = (∑ u ∈ F, q u) * F.sup' hNe g := (Finset.sum_mul F q (F.sup' hNe g)).symm
    _ = F.sup' hNe g := by rw [hq.2, one_mul]

theorem exists_dirac_attains_sup {U : Type*} [DecidableEq U] (F : Finset U) (hNe : F.Nonempty)
    (g : U → ℝ) :
    ∃ q : U → ℝ, IsDistOn F q ∧ ∑ u ∈ F, q u * g u = F.sup' hNe g := by
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_mem_eq_sup' hNe g
  refine ⟨fun u => if u = u₀ then 1 else 0, ⟨fun u _ => by dsimp only; split_ifs <;> norm_num, ?_⟩, ?_⟩
  · rw [Finset.sum_ite_eq', if_pos hu₀]
  · simp [Finset.sum_ite_eq', hu₀, hmax]

theorem l2ListToFinsetNonempty {U : Type*} [DecidableEq U] {l : List U} (hNe : l ≠ []) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => exact absurd rfl hNe
  | cons a _ => exact ⟨a, List.mem_toFinset.mpr (.head _)⟩

theorem l2LeFoldExtMin_of_all {α : Type} {f : α → Becoming.EndogenousHeadroomDP.ExtNat}
    {c : Becoming.EndogenousHeadroomDP.ExtNat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → Becoming.EndogenousHeadroomDP.ExtLe c (f x)) →
      Becoming.EndogenousHeadroomDP.ExtLe c (Becoming.EndogenousHeadroomDP.foldExtMin xs f)
  | [], _ => by cases c <;> rfl
  | x :: xs, hall => by
    unfold Becoming.EndogenousHeadroomDP.foldExtMin
    dsimp only [List.foldr]
    unfold Becoming.EndogenousHeadroomDP.extMin
    split_ifs
    · exact hall x (.head _)
    · exact l2LeFoldExtMin_of_all (fun y hy => hall y (.tail x hy))

theorem l2FoldExtMax_eq_fin_sup' {U : Type} [DecidableEq U]
    (l : List U) (hNe : l ≠ []) (f : U → Nat) :
    Becoming.EndogenousHeadroomDP.foldExtMax l (fun y => .fin (f y)) =
      .fin (l.toFinset.sup' (l2ListToFinsetNonempty hNe) f) := by
  apply extLe_antisymm
  · refine Becoming.EndogenousHeadroomDP.foldExtMax_le_of_all (extLe_fin_zero _) fun y hy => ?_
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
      (Finset.le_sup' f (List.mem_toFinset.mpr hy))
  · obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_mem_eq_sup' (l2ListToFinsetNonempty hNe) f
    rw [hmax]
    exact Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
      (f := fun y => Becoming.EndogenousHeadroomDP.ExtNat.fin (f y))
      (List.mem_toFinset.mp hy₀)

theorem l2FoldExtMin_eq_fin_inf' {Act : Type} [DecidableEq Act]
    (l : List Act) (hNe : l ≠ []) (f : Act → Nat) :
    Becoming.EndogenousHeadroomDP.foldExtMin l (fun a => .fin (f a)) =
      .fin (l.toFinset.inf' (l2ListToFinsetNonempty hNe) f) := by
  apply extLe_antisymm
  · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' (l2ListToFinsetNonempty hNe) f
    rw [hmin]
    exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem
      (f := fun a => Becoming.EndogenousHeadroomDP.ExtNat.fin (f a))
      (List.mem_toFinset.mp ha₀)
  · refine l2LeFoldExtMin_of_all fun a ha => ?_
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
      (Finset.inf'_le f (List.mem_toFinset.mpr ha))

theorem variational_burden_minimax_at_zero {U Act : Type} [DecidableEq U] [DecidableEq Act]
    (xs : List U) (acts : List Act) (hActs : acts ≠ [])
    (stepDraw : U → Act → Nat) (ifaceDraw : Partition U → Nat)
    (O : Partition U) (b : Nat) (hFibNe : fiber xs O b ≠ [])
    (π : U → ℝ) :
    let F := (fiber xs O b).toFinset
    let loss : U → Act → ℝ := fun u a => (stepDraw u a : ℝ)
    let actBurden := fun a : Act =>
      sSup { r : ℝ | ∃ q : U → ℝ, IsDistOn F q ∧ r = l2Burden F q π loss ifaceDraw O a 0 }
    (∀ a : Act, IsLUB { r : ℝ | ∃ q : U → ℝ, IsDistOn F q ∧ r = l2Burden F q π loss ifaceDraw O a 0 }
      (actBurden a)) ∧
    ∃ v : Nat,
      totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O b = .fin v ∧
      acts.toFinset.inf' (l2ListToFinsetNonempty hActs) actBurden = (v : ℝ) := by
  intro F loss actBurden
  have hFNe : F.Nonempty := l2ListToFinsetNonempty hFibNe
  have hSupEq : ∀ a : Act,
      IsLUB { r : ℝ | ∃ q : U → ℝ, IsDistOn F q ∧ r = l2Burden F q π loss ifaceDraw O a 0 }
        ((F.sup' hFNe (fun u => stepDraw u a) : Nat) + (ifaceDraw O : ℝ)) ∧
      actBurden a = (F.sup' hFNe (fun u => stepDraw u a) : Nat) + (ifaceDraw O : ℝ) := by
    intro a
    have hRealSup : (F.sup' hFNe (fun u => (stepDraw u a : ℝ))) =
        ((F.sup' hFNe (fun u => stepDraw u a) : Nat) : ℝ) :=
      (Finset.comp_sup'_eq_sup'_comp hFNe Nat.cast
        (fun a b => by rcases le_total a b with h | h <;> simp [sup_of_le_left, sup_of_le_right, h, Nat.cast_le.mpr h])).symm
    have hLub : IsLUB { r : ℝ | ∃ q : U → ℝ, IsDistOn F q ∧ r = l2Burden F q π loss ifaceDraw O a 0 }
        ((F.sup' hFNe (fun u => stepDraw u a) : Nat) + (ifaceDraw O : ℝ)) := by
      constructor
      · rintro r ⟨q, hq, rfl⟩
        rw [l2Burden_zero_eq_sum]
        have hLe := sum_mul_le_sup_of_dist F hFNe q (fun u => loss u a) hq
        rw [hRealSup] at hLe
        linarith
      · intro B hB
        obtain ⟨q, hq, hAtt⟩ := exists_dirac_attains_sup F hFNe (fun u => loss u a)
        have hMem : l2Burden F q π loss ifaceDraw O a 0 ∈
            { r : ℝ | ∃ q : U → ℝ, IsDistOn F q ∧ r = l2Burden F q π loss ifaceDraw O a 0 } :=
          ⟨q, hq, rfl⟩
        have hLeB := hB hMem
        rw [l2Burden_zero_eq_sum, hAtt, hRealSup] at hLeB
        exact hLeB
    exact ⟨hLub, hLub.csSup_eq (by
      obtain ⟨q, hq, _⟩ := exists_dirac_attains_sup F hFNe (fun u => loss u a)
      exact ⟨_, q, hq, rfl⟩)⟩
  refine ⟨fun a => by rw [(hSupEq a).2]; exact (hSupEq a).1, ?_⟩
  let v0 : Nat := acts.toFinset.inf' (l2ListToFinsetNonempty hActs)
    (fun a => F.sup' hFNe (fun u => stepDraw u a))
  refine ⟨v0 + ifaceDraw O, ?_, ?_⟩
  · unfold totalBurden
    rw [fiberHeadroom_eq_foldExtMin]
    have hInner : ∀ a : Act,
        Becoming.EndogenousHeadroomDP.foldExtMax (fiber xs O b) (fun y => .fin (stepDraw y a)) =
          .fin (F.sup' hFNe (fun u => stepDraw u a)) :=
      fun a => l2FoldExtMax_eq_fin_sup' (fiber xs O b) hFibNe (fun y => stepDraw y a)
    have hCongr : Becoming.EndogenousHeadroomDP.foldExtMin acts
          (fun a => Becoming.EndogenousHeadroomDP.foldExtMax (fiber xs O b) (fun y => .fin (stepDraw y a))) =
        Becoming.EndogenousHeadroomDP.foldExtMin acts (fun a => .fin (F.sup' hFNe (fun u => stepDraw u a))) := by
      apply extLe_antisymm
      · refine l2LeFoldExtMin_of_all fun a ha => ?_
        rw [← hInner a]
        exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem ha
      · refine l2LeFoldExtMin_of_all fun a ha => ?_
        rw [hInner a]
        exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem ha
    rw [hCongr, l2FoldExtMin_eq_fin_inf' acts hActs (fun a => F.sup' hFNe (fun u => stepDraw u a))]
    rfl
  · have hEqFun : ∀ a ∈ acts.toFinset,
        actBurden a = ((F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O : Nat) : ℝ) := by
      intro a _
      rw [(hSupEq a).2, Nat.cast_add]
    have hInfEq : acts.toFinset.inf' (l2ListToFinsetNonempty hActs) actBurden =
        acts.toFinset.inf' (l2ListToFinsetNonempty hActs)
          (fun a => ((F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O : Nat) : ℝ)) :=
      Finset.inf'_congr (l2ListToFinsetNonempty hActs) rfl hEqFun
    rw [hInfEq]
    have hCastInf : (acts.toFinset.inf' (l2ListToFinsetNonempty hActs)
          (fun a => ((F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O : Nat) : ℝ))) =
        ((acts.toFinset.inf' (l2ListToFinsetNonempty hActs)
          (fun a => F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O) : Nat) : ℝ) :=
      (Finset.comp_inf'_eq_inf'_comp (l2ListToFinsetNonempty hActs) Nat.cast
        (fun a b => by rcases le_total a b with h | h <;> simp [inf_of_le_left, inf_of_le_right, h, Nat.cast_le.mpr h])).symm
    rw [hCastInf]
    have hShift : acts.toFinset.inf' (l2ListToFinsetNonempty hActs)
          (fun a => F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O) =
        v0 + ifaceDraw O := by
      refine le_antisymm ?_ ?_
      · obtain ⟨aOpt, haOpt, hEq⟩ := Finset.exists_mem_eq_inf'
          (l2ListToFinsetNonempty hActs) (fun a => F.sup' hFNe (fun u => stepDraw u a))
        rw [show v0 = F.sup' hFNe (fun u => stepDraw u aOpt) from hEq]
        exact Finset.inf'_le (fun a => F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O) haOpt
      · refine Finset.le_inf' _ _ fun a ha => ?_
        exact Nat.add_le_add_right (Finset.inf'_le _ ha) (ifaceDraw O)
    rw [hShift, Nat.cast_add]

theorem variational_burden_freeEnergy_and_cone_iff {U Act : Type}
    (S : Finset U) (q π lik : U → ℝ) (ifaceDraw : Partition U → Nat) (O : Partition U)
    (a : Act) (floor res : ℝ)
    (hπ : ∀ u ∈ S, 0 < π u) (hlik : ∀ u ∈ S, 0 ≤ lik u)
    (hsupp : ∀ u ∈ S, lik u = 0 → q u = 0)
    (hq : ∀ u ∈ S, 0 ≤ q u) (hq1 : ∑ u ∈ S, q u = 1) :
    let loss : U → Act → ℝ := fun u _ => -Real.log (lik u)
    let p : U → ℝ := fun u => π u * lik u
    let cO : ℝ := (ifaceDraw O : ℝ)
    (l2Burden S q π loss ifaceDraw O a 1 = freeEnergy S q p + cO) ∧
    (0 < ∑ u ∈ S, p u) ∧
    (-Real.log (∑ u ∈ S, p u) + cO ≤ l2Burden S q π loss ifaceDraw O a 1) ∧
    (l2Burden S (posterior S p) π loss ifaceDraw O a 1 = -Real.log (∑ u ∈ S, p u) + cO) ∧
    ((∀ q' : U → ℝ, (∀ u ∈ S, 0 ≤ q' u) → ∑ u ∈ S, q' u = 1 →
        (∀ u ∈ S, lik u = 0 → q' u = 0) →
        l2Burden S q π loss ifaceDraw O a 1 ≤ l2Burden S q' π loss ifaceDraw O a 1) ↔
      ∀ u ∈ S, q u = posterior S p u) ∧
    (floor + l2Burden S q π loss ifaceDraw O a 1 ≤ res ↔
      divergence S q (posterior S p) ≤ (res - floor - cO) + Real.log (∑ u ∈ S, p u)) := by
  intro loss p cO
  have hpNonneg : ∀ u ∈ S, 0 ≤ p u := fun u hu => mul_nonneg (hπ u hu).le (hlik u hu)
  have hpSupp : ∀ u ∈ S, p u = 0 → q u = 0 := by
    intro u hu hpu
    rcases mul_eq_zero.mp hpu with hπ0 | hlik0
    · exact absurd hπ0 (hπ u hu).ne'
    · exact hsupp u hu hlik0
  have hPoint : l2Burden S q π loss ifaceDraw O a 1 = freeEnergy S q p + cO := by
    have hComp := freeEnergy_eq_complexity_sub_accuracy S q π lik hpSupp
    unfold l2Burden
    simp only [loss, mul_neg, Finset.sum_neg_distrib, one_mul]
    linarith [hComp]
  have hTotalPos : 0 < ∑ u ∈ S, p u := total_pos S q p hq1 hpNonneg hpSupp
  have hGibbs : -Real.log (∑ u ∈ S, p u) + cO ≤ l2Burden S q π loss ifaceDraw O a 1 := by
    rw [hPoint]
    have hSur := surprisal_le_freeEnergy S q p hq hq1 hpNonneg hpSupp
    unfold surprisal at hSur
    linarith
  have hPostSupp : ∀ u ∈ S, lik u = 0 → posterior S p u = 0 :=
    fun u _ hlik0 => posterior_eq_zero S p (by simp [p, hlik0])
  have hPostVal : l2Burden S (posterior S p) π loss ifaceDraw O a 1 = -Real.log (∑ u ∈ S, p u) + cO := by
    have hPostNonneg : ∀ u ∈ S, 0 ≤ posterior S p u := fun _ hu => posterior_nonneg S p hpNonneg hu
    have hPostSum : ∑ u ∈ S, posterior S p u = 1 := sum_posterior S p hTotalPos.ne'
    have hPostSuppP : ∀ u ∈ S, p u = 0 → posterior S p u = 0 := fun _ _ hz => posterior_eq_zero S p hz
    have hCompPost := freeEnergy_eq_complexity_sub_accuracy S (posterior S p) π lik hPostSuppP
    have hPointPost : l2Burden S (posterior S p) π loss ifaceDraw O a 1 = freeEnergy S (posterior S p) p + cO := by
      unfold l2Burden
      simp only [loss, mul_neg, Finset.sum_neg_distrib, one_mul]
      linarith [hCompPost]
    rw [hPointPost, freeEnergy_posterior S p hpNonneg hTotalPos]
    rfl
  have hMinIff : (∀ q' : U → ℝ, (∀ u ∈ S, 0 ≤ q' u) → ∑ u ∈ S, q' u = 1 →
        (∀ u ∈ S, lik u = 0 → q' u = 0) →
        l2Burden S q π loss ifaceDraw O a 1 ≤ l2Burden S q' π loss ifaceDraw O a 1) ↔
      ∀ u ∈ S, q u = posterior S p u := by
    have hMin := minimizes_iff_posterior S q p hq hq1 hpNonneg hpSupp
    rw [← hMin]
    constructor
    · intro hAll q' hq' hq1' hpSupp'
      have hComp' := freeEnergy_eq_complexity_sub_accuracy S q' π lik hpSupp'
      have hPoint' : l2Burden S q' π loss ifaceDraw O a 1 = freeEnergy S q' p + cO := by
        unfold l2Burden
        simp only [loss, mul_neg, Finset.sum_neg_distrib, one_mul]
        linarith [hComp']
      have hL := hAll q' hq' hq1' (fun u hu hlik0 => hpSupp' u hu (by simp [p, hlik0]))
      linarith [hPoint, hPoint']
    · intro hAll q' hq' hq1' hlikSupp'
      have hpSupp' : ∀ u ∈ S, p u = 0 → q' u = 0 := by
        intro u hu hpu
        rcases mul_eq_zero.mp hpu with hπ0 | hlik0
        · exact absurd hπ0 (hπ u hu).ne'
        · exact hlikSupp' u hu hlik0
      have hComp' := freeEnergy_eq_complexity_sub_accuracy S q' π lik hpSupp'
      have hPoint' : l2Burden S q' π loss ifaceDraw O a 1 = freeEnergy S q' p + cO := by
        unfold l2Burden
        simp only [loss, mul_neg, Finset.sum_neg_distrib, one_mul]
        linarith [hComp']
      have hL := hAll q' hq' hq1' hpSupp'
      linarith [hPoint, hPoint']
  have hCone : floor + l2Burden S q π loss ifaceDraw O a 1 ≤ res ↔
      divergence S q (posterior S p) ≤ (res - floor - cO) + Real.log (∑ u ∈ S, p u) := by
    have hDiv := freeEnergy_eq_divergence_add_surprisal S q p hq1 hpSupp hTotalPos.ne'
    unfold surprisal at hDiv
    rw [hPoint, hDiv]
    constructor <;> intro h <;> linarith
  exact ⟨hPoint, hTotalPos, hGibbs, hPostVal, hMinIff, hCone⟩

theorem expectedFreeEnergy_policy_compatibility {U σ ω : Type}
    (S : Finset σ) (O_out : Finset ω) (Qs : σ → ℝ) (A : σ → ω → ℝ) (P : ω → ℝ)
    (ifaceDraw : Partition U → Nat) (O : Partition U) :
    Becoming.ExpectedFreeEnergy.risk S O_out Qs A P +
        Becoming.ExpectedFreeEnergy.ambiguity S O_out Qs A + (ifaceDraw O : ℝ) =
      -Becoming.ExpectedFreeEnergy.epistemic S O_out Qs A -
        Becoming.ExpectedFreeEnergy.pragmatic S O_out Qs A P + (ifaceDraw O : ℝ) := by
  have hEfe := Becoming.ExpectedFreeEnergy.expectedFreeEnergy_eq_neg_epistemic_sub_pragmatic S O_out Qs A P
  unfold Becoming.ExpectedFreeEnergy.expectedFreeEnergy at hEfe
  linarith

/-! ## 3. Two-Tier Separation Witnesses (`C4(a)` & `C4(b)`) -/

def twoWorldXs : List Bool := [false, true]
def twoWorldActs : List Bool := [false, true]

def twoWorldPlant : Plant Bool Bool where
  next w _ := w
  stepDraw w a := if w == a then 0 else 2
  renewal _ _ := 0
  infeasible _ _ := false
  floor := 1

def twoWorldIface : Partition Bool → Nat := fun _ => 0
def twoWorldO₀ : Partition Bool := ⟨fun _ => 0, 0⟩
def twoWorldProbe : Probe Bool := ⟨fun w => if w then 1 else 0, 1⟩
def twoWorldOFine : Partition Bool := splitBy twoWorldO₀ twoWorldProbe

def exteroceptiveTrace (seq : Fin 5 → Bool) (w : Bool) : ℕ → ℕ
  | 0 => 6
  | t + 1 =>
    if h : t < 5 then
      exteroceptiveTrace seq w t - twoWorldPlant.stepDraw w (seq ⟨t, h⟩)
    else
      exteroceptiveTrace seq w t

theorem exteroceptiveTrace_step_lt (seq : Fin 5 → Bool) (w : Bool) (t : ℕ) (ht : t < 5) :
    exteroceptiveTrace seq w (t + 1) =
      exteroceptiveTrace seq w t - twoWorldPlant.stepDraw w (seq ⟨t, ht⟩) := by
  simp [exteroceptiveTrace, ht]

theorem exteroceptiveTrace_eq_six_sub (seq : Fin 5 → Bool) (w : Bool) :
    ∀ k : ℕ, k ≤ 5 →
      exteroceptiveTrace seq w k =
        6 - ∑ i ∈ (Finset.univ : Finset (Fin 5)).filter (fun i => i.val < k),
          twoWorldPlant.stepDraw w (seq i)
  | 0, _ => by simp [exteroceptiveTrace]
  | k + 1, hk => by
    have hk5 : k < 5 := hk
    have ih := exteroceptiveTrace_eq_six_sub seq w k (Nat.le_of_lt hk5)
    rw [exteroceptiveTrace_step_lt seq w k hk5, ih, Nat.sub_sub]
    have hSplit :
        (Finset.univ : Finset (Fin 5)).filter (fun i => i.val < k + 1) =
          insert ⟨k, hk5⟩ ((Finset.univ : Finset (Fin 5)).filter (fun i => i.val < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hNotMem : (⟨k, hk5⟩ : Fin 5) ∉
        (Finset.univ : Finset (Fin 5)).filter (fun i => i.val < k) := by
      simp
    rw [hSplit, Finset.sum_insert hNotMem, Nat.add_comm]

theorem twoWorld_pigeonhole_collapse (seq : Fin 5 → Bool) :
    ∃ w : Bool, exteroceptiveTrace seq w 5 = 0 ∧ exteroceptiveTrace seq w 5 < twoWorldPlant.floor := by
  let sFalse := (Finset.univ : Finset (Fin 5)).filter (fun i => seq i = false)
  let sTrue := (Finset.univ : Finset (Fin 5)).filter (fun i => seq i = true)
  have hPart : sTrue.card + sFalse.card = 5 := by
    have hEq : sFalse = (Finset.univ : Finset (Fin 5)).filter (fun i => ¬ seq i = true) := by
      ext i
      simp [sFalse]
    rw [hEq, Finset.card_filter_add_card_filter_not]
    simp
  have hEx5 : ∀ w : Bool,
      exteroceptiveTrace seq w 5 = 6 - ∑ i : Fin 5, twoWorldPlant.stepDraw w (seq i) := by
    intro w
    have h5 := exteroceptiveTrace_eq_six_sub seq w 5 (le_refl 5)
    have hAll : (Finset.univ : Finset (Fin 5)).filter (fun i => i.val < 5) = Finset.univ := by
      ext i
      simp
    rwa [hAll] at h5
  by_cases hT : 3 ≤ sTrue.card
  · refine ⟨false, ?_⟩
    have hSum : 6 ≤ ∑ i : Fin 5, twoWorldPlant.stepDraw false (seq i) := by
      have hSub : sTrue ⊆ (Finset.univ : Finset (Fin 5)) := Finset.filter_subset _ _
      have hLe : (∑ i ∈ sTrue, twoWorldPlant.stepDraw false (seq i)) ≤
          ∑ i : Fin 5, twoWorldPlant.stepDraw false (seq i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => twoWorldPlant.stepDraw false (seq i)) hSub (fun _ _ _ => Nat.zero_le _)
      have hOn : ∑ i ∈ sTrue, twoWorldPlant.stepDraw false (seq i) = 2 * sTrue.card := by
        have hEach : ∀ i ∈ sTrue, twoWorldPlant.stepDraw false (seq i) = 2 := by
          intro i hi
          have hiT := (Finset.mem_filter.mp hi).2
          simp [twoWorldPlant, hiT]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
      calc
        6 ≤ 2 * sTrue.card := by omega
        _ = ∑ i ∈ sTrue, twoWorldPlant.stepDraw false (seq i) := hOn.symm
        _ ≤ ∑ i : Fin 5, twoWorldPlant.stepDraw false (seq i) := hLe
    rw [hEx5 false, Nat.sub_eq_zero_of_le hSum]
    exact ⟨rfl, by decide⟩
  · have hF : 3 ≤ sFalse.card := by omega
    refine ⟨true, ?_⟩
    have hSum : 6 ≤ ∑ i : Fin 5, twoWorldPlant.stepDraw true (seq i) := by
      have hSub : sFalse ⊆ (Finset.univ : Finset (Fin 5)) := Finset.filter_subset _ _
      have hLe : (∑ i ∈ sFalse, twoWorldPlant.stepDraw true (seq i)) ≤
          ∑ i : Fin 5, twoWorldPlant.stepDraw true (seq i) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i => twoWorldPlant.stepDraw true (seq i)) hSub (fun _ _ _ => Nat.zero_le _)
      have hOn : ∑ i ∈ sFalse, twoWorldPlant.stepDraw true (seq i) = 2 * sFalse.card := by
        have hEach : ∀ i ∈ sFalse, twoWorldPlant.stepDraw true (seq i) = 2 := by
          intro i hi
          have hiF := (Finset.mem_filter.mp hi).2
          simp [twoWorldPlant, hiF]
        rw [Finset.sum_congr rfl hEach, Finset.sum_const, smul_eq_mul, mul_comm]
      calc
        6 ≤ 2 * sFalse.card := by omega
        _ = ∑ i ∈ sFalse, twoWorldPlant.stepDraw true (seq i) := hOn.symm
        _ ≤ ∑ i : Fin 5, twoWorldPlant.stepDraw true (seq i) := hLe
    rw [hEx5 true, Nat.sub_eq_zero_of_le hSum]
    exact ⟨rfl, by decide⟩

def twoWorldInv (st : ClosedState Bool) : Prop :=
  (st.O = twoWorldO₀ ∧ 6 ≤ st.res ∧ st.hist = [⟨0, st.res, none⟩]) ∨
  (st.O = twoWorldOFine ∧ 5 ≤ st.res ∧
    ∃ tail, st.hist = ⟨twoWorldOFine.obs st.x, st.res, none⟩ :: tail)

theorem twoWorld_probe_some_at_0 (r : Nat) (hr : 2 ≤ r) :
    selectProbe twoWorldXs twoWorldActs twoWorldPlant.stepDebit twoWorldIface twoWorldPlant.floor
      twoWorldO₀ [twoWorldProbe] [⟨0, r, none⟩] = some (0, twoWorldProbe) := by
  have hBle : Nat.ble 2 r = true := (Becoming.CoreHelpers.natBle_true_iff 2 r).mpr hr
  change (if true && true && Nat.ble 2 r then some (0, twoWorldProbe) else none) = some (0, twoWorldProbe)
  rw [hBle]
  rfl

theorem twoWorld_probe_none_at_fine (w : Bool) (r : Nat) (tail : ReceiptHistory) :
    selectProbe twoWorldXs twoWorldActs twoWorldPlant.stepDebit twoWorldIface twoWorldPlant.floor
      twoWorldOFine [twoWorldProbe] (⟨twoWorldOFine.obs w, r, none⟩ :: tail) = none := by
  cases w <;> rfl

theorem twoWorldInv_inductive :
    InductiveRenewSafe twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
      [twoWorldProbe] false twoWorldInv := by
  have hSplit : splitBy twoWorldO₀ twoWorldProbe = twoWorldOFine := rfl
  have hCodeF : pairCode 0 (twoWorldProbe.read false) = twoWorldOFine.obs false := rfl
  have hCodeT : pairCode 0 (twoWorldProbe.read true) = twoWorldOFine.obs true := rfl
  have hActF : selectAction twoWorldXs twoWorldActs twoWorldPlant.stepDebit
      twoWorldOFine (twoWorldOFine.obs false) false = false := rfl
  have hActT : selectAction twoWorldXs twoWorldActs twoWorldPlant.stepDebit
      twoWorldOFine (twoWorldOFine.obs true) false = true := rfl
  refine ⟨fun st hInv => ?_, fun st hInv => ?_, fun st hInv => ?_⟩
  · rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      cases st.x
      · exact ⟨.head _, rfl, rfl, (Becoming.CoreHelpers.natBle_true_iff 3 st.res).mpr (by omega)⟩
      · exact ⟨.tail _ (.head _), rfl, rfl, (Becoming.CoreHelpers.natBle_true_iff 3 st.res).mpr (by omega)⟩
    · unfold SafeConfigSet
      rw [hO, hH]
      cases st.x
      · exact ⟨.head _, rfl, rfl, (Becoming.CoreHelpers.natBle_true_iff 1 st.res).mpr (by omega)⟩
      · exact ⟨.tail _ (.head _), rfl, rfl, (Becoming.CoreHelpers.natBle_true_iff 1 st.res).mpr (by omega)⟩
  · rcases st with ⟨x, res, O, hist, splits⟩
    rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := twoWorld_probe_some_at_0 res (by omega)
      rw [hSel]
      dsimp only [latestObsClass, probeDebitOf]
      cases x
      · rw [hSplit, hCodeF, hActF]
        exact ⟨rfl, by simp [twoWorldPlant, twoWorldIface, twoWorldProbe]; omega⟩
      · rw [hSplit, hCodeT, hActT]
        exact ⟨rfl, by simp [twoWorldPlant, twoWorldIface, twoWorldProbe]; omega⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := twoWorld_probe_none_at_fine x res tail
      rw [hSel]
      dsimp only [latestObsClass, probeDebitOf]
      cases x
      · rw [hActF]
        exact ⟨rfl, by simp [twoWorldPlant, twoWorldIface]; omega⟩
      · rw [hActT]
        exact ⟨rfl, by simp [twoWorldPlant, twoWorldIface]; omega⟩
  · rcases st with ⟨x, res, O, hist, splits⟩
    rcases hInv with ⟨hO, hRes, hH⟩ | ⟨hO, hRes, tail, hH⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := twoWorld_probe_some_at_0 res (by omega)
      unfold closedLoopStep
      dsimp only
      rw [hSel]
      dsimp only [latestObsClass]
      cases x
      · rw [hSplit, hCodeF, hActF]
        exact .inr ⟨rfl, by simp [stepReserve, twoWorldPlant, twoWorldIface, twoWorldProbe]; omega, _, rfl⟩
      · rw [hSplit, hCodeT, hActT]
        exact .inr ⟨rfl, by simp [stepReserve, twoWorldPlant, twoWorldIface, twoWorldProbe]; omega, _, rfl⟩
    · dsimp only at hO hRes hH ⊢
      subst hO hH
      have hSel := twoWorld_probe_none_at_fine x res tail
      unfold closedLoopStep
      dsimp only
      rw [hSel]
      dsimp only [latestObsClass]
      cases x
      · rw [hActF]
        exact .inr ⟨rfl, by simp [stepReserve, twoWorldPlant, twoWorldIface]; omega, _, rfl⟩
      · rw [hActT]
        exact .inr ⟨rfl, by simp [stepReserve, twoWorldPlant, twoWorldIface]; omega, _, rfl⟩

theorem two_world_exteroceptive_wall :
    let S : Finset Bool := Finset.univ
    let O_out : Finset Unit := Finset.univ
    let A : Bool → Unit → ℝ := fun _ _ => 1
    (∀ Qs : Bool → ℝ, ∑ w ∈ S, Qs w = 1 →
      Becoming.ExpectedFreeEnergy.epistemic S O_out Qs A = 0) ∧
    (∀ (Qs Qs' : Bool → ℝ) (P : Unit → ℝ),
      ∑ w ∈ S, Qs w = ∑ w ∈ S, Qs' w →
      Becoming.ExpectedFreeEnergy.expectedFreeEnergy S O_out Qs A P =
        Becoming.ExpectedFreeEnergy.expectedFreeEnergy S O_out Qs' A P) ∧
    (∀ seq : Fin 5 → Bool,
      ∃ w : Bool, exteroceptiveTrace seq w 5 = 0 ∧ exteroceptiveTrace seq w 5 < twoWorldPlant.floor) ∧
    (∀ w₀ : Bool,
      Becoming.Viability.Kernel
        (closedLoopProcess twoWorldPlant twoWorldXs twoWorldActs twoWorldIface [twoWorldProbe] false)
        (fun st => twoWorldPlant.floor ≤ st.res)
        (initClosedState twoWorldO₀ w₀ 6) ∧
      (∀ t : ℕ, 1 ≤ t →
        (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).res = 5) ∧
      (∀ t : ℕ, twoWorldPlant.floor ≤
        (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).res)) := by
  refine ⟨?_, ?_, twoWorld_pigeonhole_collapse, ?_⟩
  · intro Qs hQ1
    exact Becoming.ExpectedFreeEnergy.epistemic_eq_zero_of_lumped
      Finset.univ Finset.univ Qs (fun _ _ => (1 : ℝ)) (fun _ => 1) hQ1 (fun _ _ _ _ _ => rfl)
  · intro Qs Qs' P hSum
    refine Becoming.ExpectedFreeEnergy.expectedFreeEnergy_same_of_coarse
      Finset.univ Finset.univ (fun _ : Bool => ()) (fun _ _ => (1 : ℝ)) P (fun k => ?_)
    cases k
    simpa [Becoming.ExpectedFreeEnergy.coarse] using hSum
  · intro w₀
    have hInit : twoWorldInv (initClosedState twoWorldO₀ w₀ 6) := by
      cases w₀ <;> exact .inl ⟨rfl, le_refl 6, rfl⟩
    have hMain := headroom_gated_refinement_bound_and_kernel twoWorldPlant twoWorldXs
      twoWorldActs twoWorldIface [twoWorldProbe] twoWorldO₀ w₀ 6 false
      twoWorldInv twoWorldInv_inductive hInit
    have hTrace5 : ∀ t : ℕ, 1 ≤ t →
        (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).res = 5 ∧
        (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).O = twoWorldOFine ∧
        (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).x = w₀ ∧
        ∃ tail, (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).hist =
          ⟨twoWorldOFine.obs w₀, 5, none⟩ :: tail := by
      have hSplit : splitBy twoWorldO₀ twoWorldProbe = twoWorldOFine := rfl
      have hCodeF : pairCode 0 (twoWorldProbe.read false) = twoWorldOFine.obs false := rfl
      have hCodeT : pairCode 0 (twoWorldProbe.read true) = twoWorldOFine.obs true := rfl
      have hActF : selectAction twoWorldXs twoWorldActs twoWorldPlant.stepDebit
          twoWorldOFine (twoWorldOFine.obs false) false = false := rfl
      have hActT : selectAction twoWorldXs twoWorldActs twoWorldPlant.stepDebit
          twoWorldOFine (twoWorldOFine.obs true) false = true := rfl
      intro t ht
      induction t with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          have hObs0 : twoWorldO₀.obs w₀ = 0 := by cases w₀ <;> rfl
          have hStep0 : closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
              [twoWorldProbe] false twoWorldO₀ w₀ 6 (0 + 1) =
              closedLoopStep twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
                [twoWorldProbe] false (initClosedState twoWorldO₀ w₀ 6) := rfl
          rw [hStep0]
          unfold closedLoopStep
          dsimp only [initClosedState]
          rw [hObs0]
          dsimp only [latestObsClass]
          rw [twoWorld_probe_some_at_0 6 (by decide)]
          dsimp only
          cases w₀
          · rw [hSplit, hCodeF, hActF]
            exact ⟨by simp [stepReserve, twoWorldPlant, twoWorldIface, twoWorldProbe], rfl, rfl, _, rfl⟩
          · rw [hSplit, hCodeT, hActT]
            exact ⟨by simp [stepReserve, twoWorldPlant, twoWorldIface, twoWorldProbe], rfl, rfl, _, rfl⟩
        | succ m =>
          obtain ⟨hRes, hO, hX, tail, hH⟩ := ih (Nat.succ_le_succ (Nat.zero_le m))
          have hSel := twoWorld_probe_none_at_fine w₀ 5 tail
          have hStepM : closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
              [twoWorldProbe] false twoWorldO₀ w₀ 6 (m + 1 + 1) =
              closedLoopStep twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
                [twoWorldProbe] false
                (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
                  [twoWorldProbe] false twoWorldO₀ w₀ 6 (m + 1)) := rfl
          rw [hStepM]
          unfold closedLoopStep
          dsimp only
          rw [hO, hX, hRes, hH, hSel]
          dsimp only [latestObsClass]
          cases w₀
          · rw [hActF]
            exact ⟨by simp [stepReserve, twoWorldPlant, twoWorldIface], rfl, rfl, _, rfl⟩
          · rw [hActT]
            exact ⟨by simp [stepReserve, twoWorldPlant, twoWorldIface], rfl, rfl, _, rfl⟩
    have hAllFloor : ∀ t : ℕ, twoWorldPlant.floor ≤
        (closedLoopTrace twoWorldPlant twoWorldXs twoWorldActs twoWorldIface
          [twoWorldProbe] false twoWorldO₀ w₀ 6 t).res := by
      intro t
      cases t with
      | zero => cases w₀ <;> decide
      | succ k =>
        rw [(hTrace5 (k + 1) (Nat.succ_le_succ (Nat.zero_le k))).1]
        decide
    exact ⟨hMain.2.2, fun t ht => (hTrace5 t ht).1, hAllFloor⟩

theorem phase_coupled_fixed_partition_wall :
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 0).res = 4 ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 1).res = 7 ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 2).res = 2 ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 3).res = 0 ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [] false phaseO₀ f3_0 4 3).res < phasePlant.floor ∧
    ExtLt (.fin 4)
      (Becoming.EndogenousHeadroomDP.extAdd (.fin phasePlant.floor)
        (totalBurden xs3 acts2 phasePlant.stepDebit phaseIface phaseOFine (phaseOFine.obs f3_0))) ∧
    Becoming.Viability.Kernel
      (closedLoopProcess phasePlant xs3 acts2 phaseIface [phaseProbe] false)
      (fun st => phasePlant.floor ≤ st.res)
      (initClosedState phaseO₀ f3_0 4) ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseO₀ f3_0 4 1).res = 7 ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseO₀ f3_0 4 2).res = 6 ∧
    (closedLoopTrace phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseO₀ f3_0 4 2).O = phaseOFine ∧
    (∀ t : ℕ, phasePlant.floor ≤
      (closedLoopTrace phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseO₀ f3_0 4 t).res) := by
  have hLaw := closedLoopKeepsFloorAndSplits_phaseSys.1
  have hKernel := hLaw.2.2.2.2.2.2.1
  have hInvAll : ∀ t : ℕ, phaseInv
      (closedLoopTrace phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseO₀ f3_0 4 t) := by
    intro t
    induction t with
    | zero => exact .inl ⟨rfl, rfl, le_refl 4, rfl⟩
    | succ k ih => exact phaseInv_inductive.preserve _ ih
  have hFloorAll : ∀ t : ℕ, phasePlant.floor ≤
      (closedLoopTrace phasePlant xs3 acts2 phaseIface [phaseProbe] false phaseO₀ f3_0 4 t).res := by
    intro t
    have hSafe := (phaseInv_inductive.inSafe _ (hInvAll t)).2.2.2
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mp
      (Becoming.EndogenousHeadroomDP.extLe_trans (extLe_add_left phasePlant.floor _) hSafe)
  exact ⟨rfl, rfl, rfl, rfl, by decide, rfl, hKernel, rfl, rfl, rfl, hFloorAll⟩

/-! ## 4. Continuous Donsker–Varadhan Unification (`θ ∈ (0, ∞]`) -/

/-- Helper: a nonempty list converts to a nonempty `Finset`. -/
theorem listToFinset_nonempty {α : Type*} [DecidableEq α] {l : List α} (hNe : l ≠ []) :
    l.toFinset.Nonempty := by
  cases l with
  | nil => exact absurd rfl hNe
  | cons a _ => exact ⟨a, List.mem_toFinset.mpr (.head _)⟩

/-- Helper: lower bound for `Becoming.EndogenousHeadroomDP.foldExtMin`. -/
theorem le_foldExtMin_of_all {α : Type} {f : α → Becoming.EndogenousHeadroomDP.ExtNat}
    {c : Becoming.EndogenousHeadroomDP.ExtNat} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → Becoming.EndogenousHeadroomDP.ExtLe c (f x)) →
      Becoming.EndogenousHeadroomDP.ExtLe c (Becoming.EndogenousHeadroomDP.foldExtMin xs f)
  | [], _ => by cases c <;> rfl
  | x :: xs, hall => by
    unfold Becoming.EndogenousHeadroomDP.foldExtMin
    dsimp only [List.foldr]
    unfold Becoming.EndogenousHeadroomDP.extMin
    split_ifs
    · exact hall x (.head _)
    · exact le_foldExtMin_of_all (fun y hy => hall y (.tail x hy))

/-- Helper: `foldExtMax` of finite natural values over a nonempty list equals `Finset.sup'`. -/
theorem foldExtMax_eq_fin_sup' {U : Type} [DecidableEq U]
    (l : List U) (hNe : l ≠ []) (f : U → Nat) :
    Becoming.EndogenousHeadroomDP.foldExtMax l (fun y => .fin (f y)) =
      .fin (l.toFinset.sup' (listToFinset_nonempty hNe) f) := by
  apply GenerativeViability.extLe_antisymm
  · refine Becoming.EndogenousHeadroomDP.foldExtMax_le_of_all
      (GenerativeViability.extLe_fin_zero _) fun y hy => ?_
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
      (Finset.le_sup' f (List.mem_toFinset.mpr hy))
  · obtain ⟨y₀, hy₀, hmax⟩ := Finset.exists_mem_eq_sup' (listToFinset_nonempty hNe) f
    rw [hmax]
    exact Becoming.EndogenousHeadroomDP.le_foldExtMax_of_mem
      (f := fun y => Becoming.EndogenousHeadroomDP.ExtNat.fin (f y))
      (List.mem_toFinset.mp hy₀)

/-- Helper: `foldExtMin` of finite natural values over a nonempty list equals `Finset.inf'`. -/
theorem foldExtMin_eq_fin_inf' {Act : Type} [DecidableEq Act]
    (l : List Act) (hNe : l ≠ []) (f : Act → Nat) :
    Becoming.EndogenousHeadroomDP.foldExtMin l (fun a => .fin (f a)) =
      .fin (l.toFinset.inf' (listToFinset_nonempty hNe) f) := by
  apply GenerativeViability.extLe_antisymm
  · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' (listToFinset_nonempty hNe) f
    rw [hmin]
    exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem
      (f := fun a => Becoming.EndogenousHeadroomDP.ExtNat.fin (f a))
      (List.mem_toFinset.mp ha₀)
  · refine le_foldExtMin_of_all fun a ha => ?_
    exact (Becoming.CoreHelpers.natBle_true_iff _ _).mpr
      (Finset.inf'_le f (List.mem_toFinset.mpr ha))

/-- Finite `Finset.inf'` of real-valued functions commutes with limits along any filter. -/
theorem tendsto_finset_inf' {α β : Type*} {l : Filter α}
    (s : Finset β) (hs : s.Nonempty) (f : β → α → ℝ) (g : β → ℝ)
    (hf : ∀ b ∈ s, Filter.Tendsto (f b) l (nhds (g b))) :
    Filter.Tendsto (fun x => s.inf' hs (fun b => f b x)) l (nhds (s.inf' hs g)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa [Finset.inf'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have haT : Filter.Tendsto (f a) l (nhds (g a)) := hf a (Finset.mem_cons_self a t)
    have htT : Filter.Tendsto (fun x => t.inf' ht (fun b => f b x)) l (nhds (t.inf' ht g)) :=
      ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    simpa [Finset.inf'_cons ht] using haT.min htT

/-- **Endpoint B (`θ → +∞` + Outer Finite Action Min recovers `L1` `GenerativeViability.Core.totalBurden`)**:
on any inhabited fiber `F := (GenerativeViability.fiber xs O b).toFinset`, inhabited finite action
list `acts ≠ []`, finite step draws `stepDraw : U → Act → Nat`, interface draw `ifaceDraw`, and
full-support prior `π` on `F`, minimizing `ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => (stepDraw u a : ℝ)) θ + (ifaceDraw O : ℝ)`
over `a ∈ acts` converges as `θ → +∞` to the exact `L1` `GenerativeViability.totalBurden`. -/
theorem dv_atTop_min_act_recovers_totalBurden {U Act : Type} [DecidableEq U] [DecidableEq Act]
    (xs : List U) (acts : List Act) (hActs : acts ≠ [])
    (stepDraw : U → Act → Nat) (ifaceDraw : GenerativeViability.Partition U → Nat)
    (O : GenerativeViability.Partition U) (b : Nat)
    (hFibNe : GenerativeViability.fiber xs O b ≠ [])
    (π : U → ℝ) (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior (GenerativeViability.fiber xs O b).toFinset π) :
    let F := (GenerativeViability.fiber xs O b).toFinset
    let hActsNe : acts.toFinset.Nonempty := listToFinset_nonempty hActs
    let actValue : ℝ → Act → ℝ := fun θ a =>
      ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => (stepDraw u a : ℝ)) θ + (ifaceDraw O : ℝ)
    ∃ v : Nat,
      GenerativeViability.totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O b =
        .fin v ∧
      Filter.Tendsto (fun θ => acts.toFinset.inf' hActsNe (actValue θ))
        Filter.atTop (nhds (v : ℝ)) := by
  intro F hActsNe actValue
  have hFNe : F.Nonempty := listToFinset_nonempty hFibNe
  let v0 : Nat := acts.toFinset.inf' hActsNe (fun a => F.sup' hFNe (fun u => stepDraw u a))
  refine ⟨v0 + ifaceDraw O, ?_, ?_⟩
  · unfold GenerativeViability.totalBurden
    rw [GenerativeViability.fiberHeadroom_eq_foldExtMin]
    have hInner : ∀ a : Act,
        Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber xs O b)
            (fun y => .fin (stepDraw y a)) =
          .fin (F.sup' hFNe (fun u => stepDraw u a)) :=
      fun a => foldExtMax_eq_fin_sup' (GenerativeViability.fiber xs O b) hFibNe (fun y => stepDraw y a)
    have hCongr : Becoming.EndogenousHeadroomDP.foldExtMin acts
          (fun a => Becoming.EndogenousHeadroomDP.foldExtMax (GenerativeViability.fiber xs O b)
            (fun y => .fin (stepDraw y a))) =
        Becoming.EndogenousHeadroomDP.foldExtMin acts
          (fun a => .fin (F.sup' hFNe (fun u => stepDraw u a))) := by
      apply GenerativeViability.extLe_antisymm
      · refine le_foldExtMin_of_all fun a ha => ?_
        rw [← hInner a]
        exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem ha
      · refine le_foldExtMin_of_all fun a ha => ?_
        rw [hInner a]
        exact Becoming.EndogenousHeadroomDP.foldExtMin_le_of_mem ha
    rw [hCongr, foldExtMin_eq_fin_inf' acts hActs (fun a => F.sup' hFNe (fun u => stepDraw u a))]
    rfl
  · let g : Act → ℝ := fun a =>
      F.sup' hFNe (fun u => (stepDraw u a : ℝ)) + (ifaceDraw O : ℝ)
    have hPointwise : ∀ a ∈ acts.toFinset,
        Filter.Tendsto (fun θ => actValue θ a) Filter.atTop (nhds (g a)) := by
      intro a _
      exact (ProbabilityCore.DonskerVaradhan.tendsto_riskSensitiveValue_atTop F hFNe π (fun u => (stepDraw u a : ℝ)) hπ).add
        tendsto_const_nhds
    have hLim := tendsto_finset_inf' acts.toFinset hActsNe (fun a θ => actValue θ a) g hPointwise
    have hTargetEq : acts.toFinset.inf' hActsNe g = ((v0 + ifaceDraw O : Nat) : ℝ) := by
      have hGeq : ∀ a ∈ acts.toFinset,
          g a = ((F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O : Nat) : ℝ) := by
        intro a _
        have hRealSup : F.sup' hFNe (fun u => (stepDraw u a : ℝ)) =
            ((F.sup' hFNe (fun u => stepDraw u a) : Nat) : ℝ) :=
          (Finset.comp_sup'_eq_sup'_comp hFNe Nat.cast
            (fun x y => by
              rcases le_total x y with h | h <;>
                simp [sup_of_le_left, sup_of_le_right, h, Nat.cast_le.mpr h])).symm
        simp only [g, hRealSup, Nat.cast_add]
      rw [Finset.inf'_congr hActsNe rfl hGeq]
      have hCastInf : acts.toFinset.inf' hActsNe
            (fun a => ((F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O : Nat) : ℝ)) =
          ((acts.toFinset.inf' hActsNe
            (fun a => F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O) : Nat) : ℝ) :=
        (Finset.comp_inf'_eq_inf'_comp hActsNe Nat.cast
          (fun x y => by
            rcases le_total x y with h | h <;>
              simp [inf_of_le_left, inf_of_le_right, h, Nat.cast_le.mpr h])).symm
      rw [hCastInf]
      have hShift : acts.toFinset.inf' hActsNe
            (fun a => F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O) =
          v0 + ifaceDraw O := by
        refine le_antisymm ?_ ?_
        · obtain ⟨aOpt, haOpt, hEq⟩ := Finset.exists_mem_eq_inf' hActsNe
            (fun a => F.sup' hFNe (fun u => stepDraw u a))
          rw [show v0 = F.sup' hFNe (fun u => stepDraw u aOpt) from hEq]
          exact Finset.inf'_le
            (fun a => F.sup' hFNe (fun u => stepDraw u a) + ifaceDraw O) haOpt
        · refine Finset.le_inf' _ _ fun a ha => ?_
          exact Nat.add_le_add_right (Finset.inf'_le _ ha) (ifaceDraw O)
      rw [hShift]
    rwa [hTargetEq] at hLim

/-- Exact pointwise duality between `l2Burden` at `τ = 1 / θ` with negated observable `-ℓ`
and `-ProbabilityCore.DonskerVaradhan.dvObjective` plus interface draw `ifaceDraw O`. -/
theorem l2Burden_eq_neg_dvObjective_add_iface {U Act : Type}
    (S : Finset U) (q π ℓ : U → ℝ) (ifaceDraw : Partition U → Nat) (O : Partition U)
    (a : Act) (θ : ℝ) :
    l2Burden S q π (fun u _ => -ℓ u) ifaceDraw O a (1 / θ) =
      -ProbabilityCore.DonskerVaradhan.dvObjective S π ℓ θ q + (ifaceDraw O : ℝ) := by
  unfold l2Burden ProbabilityCore.DonskerVaradhan.dvObjective
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

/-- **Continuous Donsker–Varadhan Unification (`donskerVaradhan_supersedes_binary_tau_switch`):**
The single-parameter risk-sensitive family `ProbabilityCore.DonskerVaradhan` (`θ ∈ (0, ∞]`)
continuously supersedes the binary `τ ∈ {0, 1}` switch of `l2Burden` on any inhabited fiber
`F := (fiber xs O b).toFinset` with full-support prior `π`:
1. **Bayesian Endpoint (`τ = 1` ↔ `θ = 1`):** `l2Burden` at `τ = 1` with `-Real.log ∘ lik`
   equals `-dvObjective` at `θ = 1` plus `cO` (exact `freeEnergy + cO`), with exact infimum
   `-riskSensitiveValue (θ = 1) + cO = surprisal + cO` attained at `tiltedLaw (θ = 1) = posterior`.
2. **Worst-Case Viability Endpoint (`τ = 0` ↔ `θ → +∞`):** the `τ = 0` minimax value of
   `l2Burden` (`variational_burden_minimax_at_zero`) equals the continuous `θ → +∞` limit of
   `min_a (riskSensitiveValue + cO)` (`dv_atTop_min_act_recovers_totalBurden`), both recovering
   exact `L1` `Core.totalBurden`.
3. **Risk-Neutral Floor & High-Temperature Limit (`θ → 0⁺`):** for every action `a`,
   `riskSensitiveValue` dominates the prior expectation `∑ u ∈ F, π u * stepDraw u a` for all
   `θ > 0` (`expected_le_riskSensitiveValue`), increases monotonically in `θ`
   (`riskSensitiveValue_mono_theta`), and converges to the prior expectation as `θ → 0⁺`
   (`tendsto_riskSensitiveValue_zero_right`). -/
theorem donskerVaradhan_supersedes_binary_tau_switch {U Act : Type}
    [DecidableEq U] [DecidableEq Act]
    (xs : List U) (acts : List Act) (hActs : acts ≠ [])
    (stepDraw : U → Act → Nat) (ifaceDraw : Partition U → Nat)
    (O : Partition U) (b : Nat) (hFibNe : fiber xs O b ≠ [])
    (π lik q : U → ℝ)
    (hπ : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior (fiber xs O b).toFinset π)
    (hlik : ∀ u ∈ (fiber xs O b).toFinset, 0 < lik u)
    (hq : IsDistOn (fiber xs O b).toFinset q)
    (a₀ : Act) :
    let F := (fiber xs O b).toFinset
    let cO : ℝ := (ifaceDraw O : ℝ)
    let logLik : U → ℝ := fun u => Real.log (lik u)
    let negLogLik : U → Act → ℝ := fun u _ => -Real.log (lik u)
    let p : U → ℝ := fun u => π u * lik u
    let stepLoss : U → Act → ℝ := fun u a => (stepDraw u a : ℝ)
    let actBurdenZero : Act → ℝ := fun a =>
      sSup { r : ℝ | ∃ q' : U → ℝ, IsDistOn F q' ∧ r = l2Burden F q' π stepLoss ifaceDraw O a 0 }
    let actRiskSensitive : ℝ → Act → ℝ := fun θ a =>
      ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => stepLoss u a) θ + cO
    (l2Burden F q π negLogLik ifaceDraw O a₀ 1 =
        -ProbabilityCore.DonskerVaradhan.dvObjective F π logLik 1 q + cO ∧
      l2Burden F q π negLogLik ifaceDraw O a₀ 1 = freeEnergy F q p + cO ∧
      -ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π logLik 1 =
        surprisal (∑ u ∈ F, p u) ∧
      l2Burden F (ProbabilityCore.DonskerVaradhan.tiltedLaw F π logLik 1) π negLogLik
          ifaceDraw O a₀ 1 =
        -ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π logLik 1 + cO ∧
      (∀ u ∈ F, ProbabilityCore.DonskerVaradhan.tiltedLaw F π logLik 1 u = posterior F p u)) ∧
    (∃ v : Nat,
      totalBurden xs acts (fun u a => .fin (stepDraw u a)) ifaceDraw O b = .fin v ∧
      acts.toFinset.inf' (l2ListToFinsetNonempty hActs) actBurdenZero = (v : ℝ) ∧
      Filter.Tendsto
        (fun θ => acts.toFinset.inf' (l2ListToFinsetNonempty hActs) (actRiskSensitive θ))
        Filter.atTop (nhds (v : ℝ))) ∧
    (∀ (a : Act) {θ : ℝ}, 0 < θ →
      (∑ u ∈ F, π u * stepLoss u a) ≤
        ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => stepLoss u a) θ) ∧
    (∀ (a : Act) {θ₁ θ₂ : ℝ}, 0 < θ₁ → θ₁ ≤ θ₂ →
      ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => stepLoss u a) θ₁ ≤
        ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => stepLoss u a) θ₂) ∧
    (∀ a : Act,
      Filter.Tendsto
        (fun θ => ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π (fun u => stepLoss u a) θ)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ u ∈ F, π u * stepLoss u a))) := by
  intro F cO logLik negLogLik p stepLoss actBurdenZero actRiskSensitive
  have hPointDv :
      l2Burden F q π negLogLik ifaceDraw O a₀ 1 =
        -ProbabilityCore.DonskerVaradhan.dvObjective F π logLik 1 q + cO := by
    simpa [negLogLik, logLik, cO] using
      l2Burden_eq_neg_dvObjective_add_iface F q π logLik ifaceDraw O a₀ 1
  have hDvOne := Becoming.FreeEnergy.dv_at_one_recovers_freeEnergy F π lik q hπ hlik
  have hFep := variational_burden_freeEnergy_and_cone_iff F q π lik ifaceDraw O a₀ 0 0
    hπ.1 (fun u hu => (hlik u hu).le) (fun u hu hz => absurd hz (hlik u hu).ne') hq.1 hq.2
  have hTiltVal :
      l2Burden F (ProbabilityCore.DonskerVaradhan.tiltedLaw F π logLik 1) π negLogLik
          ifaceDraw O a₀ 1 =
        -ProbabilityCore.DonskerVaradhan.riskSensitiveValue F π logLik 1 + cO := by
    have hTiltPt := l2Burden_eq_neg_dvObjective_add_iface F
      (ProbabilityCore.DonskerVaradhan.tiltedLaw F π logLik 1) π logLik ifaceDraw O a₀ 1
    have hTiltDv := ProbabilityCore.DonskerVaradhan.dvObjective_tiltedLaw F π logLik hπ zero_lt_one
    simpa [negLogLik, logLik, cO, hTiltDv] using hTiltPt
  obtain ⟨_, v0, hTot0, hInf0⟩ :=
    variational_burden_minimax_at_zero xs acts hActs stepDraw ifaceDraw O b hFibNe π
  obtain ⟨v1, hTot1, hLim1⟩ :=
    dv_atTop_min_act_recovers_totalBurden
      xs acts hActs stepDraw ifaceDraw O b hFibNe π hπ
  have hvEq : v0 = v1 := by
    injection hTot0.symm.trans hTot1
  subst hvEq
  refine ⟨⟨hPointDv, hFep.1, hDvOne.2.1, hTiltVal, hDvOne.2.2⟩,
    ⟨v0, hTot0, hInf0, hLim1⟩,
    fun a _ hθ =>
      ProbabilityCore.DonskerVaradhan.expected_le_riskSensitiveValue F π (fun u => stepLoss u a) hπ hθ,
    fun a _ _ hθ₁ hle =>
      ProbabilityCore.DonskerVaradhan.riskSensitiveValue_mono_theta F π (fun u => stepLoss u a) hπ hθ₁ hle,
    fun a =>
      ProbabilityCore.DonskerVaradhan.tendsto_riskSensitiveValue_zero_right F π (fun u => stepLoss u a) hπ⟩

end GenerativeViability
