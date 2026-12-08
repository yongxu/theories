import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import AlignmentDeepFrontiers.CollusionResistantCoGovernance
import ObservationalChannels.ObservationalFidelity
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import OperationalSpace.Base

/-!
# Bayesian Mechanism Design & Coalition-Proof Bribery Resistance (`AlignmentDeepFrontiers.BayesianBriberyMechanism`)

Wave `PMBC1`, Layer `L2` (`Mathlib` standard axioms `{Classical.choice, Quot.sound, propext}`,
`0` custom axioms, `0` `sorry`, `0` `lemma`/`private`/`class`/`instance`, `-DwarningAsError=true`).

Extends `AlignmentDeepFrontiers.CollusionResistantCoGovernance` (`AF3` Deep-Water 3) from
complete-information repeated co-governance to **incomplete-information Bayesian mechanism design
under hidden guardian types, coalition collusion, and external bribery**:

1. **Zero-Smoothness Continuous Myerson Envelope & Virtual-Surplus Identity
   (`bbm_myerson_envelope`, `bbm_myerson_virtual_surplus_identity`):**
   For ANY continuous interim mechanism `M : BbmContInterimMech` (`Q, T : ℝ → ℝ`, `0 ≤ Q θ ≤ 1` on
   `[0, 1]`, with **ZERO** `Differentiable` or `Continuous` assumptions on `Q` or `U`):
   - `BbmContBayesianIC M` implies `MonotoneOn M.Q (Set.Icc 0 1)` (`bbm_bic_implies_monotoneOn`) and
     the two-sided envelope sandwich (`bbm_bic_sandwich`);
   - uniform-mesh Riemann-sandwich telescoping (`x k := a + k * (b - a) / m`) proves exact envelope
     equality `bbmInterimUtil M b - bbmInterimUtil M a = ∫ s in a..b, M.Q s` (`bbm_myerson_envelope`)
     and the exact zero-smoothness virtual-valuation transfer identity
     `∫ θ in 0..1, M.T θ = bbmInterimUtil M 0 - ∫ s in 0..1, (2 * s - 1) * M.Q s`
     (`bbm_myerson_virtual_surplus_identity`).
2. **Continuous Myerson–Satterthwaite Impossibility Wall & `n`-Guardian Virtual-Surplus Deficit
   (`bbm_myerson_satterthwaite_impossibility`, `bbm_n_guardian_virtual_surplus_deficit`):**
   - For bilateral uniform `[0, 1]²` ex-post efficient trade (`Q_B b = b`, `Q_S s = 1 - s`), every
     buyer/seller pair satisfying Bayesian IC and Interim IR (`0 ≤ U_B 0`, `0 ≤ U_S 1`) forces
     `(∫ U_B) + (∫ U_S) ≥ 1/3` against total expected trade surplus `1/6`, forcing strict expected
     fiscal deficit `(∫ T_B) + (∫ T_S) ≥ 1/6` (`¬ BbmContExAnteBudgetBalanced M_B M_S`);
   - For `n` guardians with hidden types on `[0, 1]`, expected net contributions are capped by total
     expected virtual surplus `∑ i, ∫ (2 * θ - 1) * (M i).Q θ`, forcing strict fiscal deficit
     whenever required cost `C` exceeds total virtual surplus.
3. **Unified Finite Bayesian Governance Mechanisms, BIC-vs-DSIC Separation, Coalition Bribery Walls,
   & Co-Fate Quorum Slashing (`BbmFinGovMech`):**
   - **Exact BIC vs DSIC Separation (`bbm_agv_budget_balanced_breaks_iir_witness`):** explicit
     2-agent AGV expected-externality mechanism on `s ∈ {0, 2}`, `b ∈ {1, 3}` (uniform prior)
     satisfying `BbmExPostEfficient ∧ BbmFinBayesianIC ∧ BbmExPostZeroSum ∧ BbmExPostBudgetBalanced`
     while strictly violating `BbmFinDSIC` and (for every lump-sum shift `c`) `BbmFinInterimIR`.
   - **VCG Collusion Collapse Wall (`bbm_vcg_collusion_bribe_collapse_wall`):** explicit 3-guardian
     Clarke-pivot VCG mechanism satisfying `BbmExPostEfficient ∧ BbmFinDSIC ∧ BbmFinBayesianIC ∧
     BbmFinInterimIR ∧ BbmExPostBudgetBalanced`, yet a size-2 coalition profitably coordinates
     misreports at **zero external bribe** (`bribeCap = 0`) via mutual non-pivotality.
   - **Co-Fate Quorum + Refundable Slashing Bond (`bbm_cofate_quorum_slashing_bribe_proof_bic`,
     `bbm_cofate_quorum_slashing_witness_431`):** under `3 * c < n`, Byzantine quorum threshold
     `c < t ≤ n - c` (via `crcg_byzantine_threshold_band_iff`), heterogeneous hidden resistance
     stakes `stake i ∈ [θ_min, θ_max]` (`0 < θ_min`, unobserved by `alloc`/`transfer`), and
     ex-post budget-balanced refundable slashing bond `S ≥ 0`, whenever `B ≤ θ_min + S` honest veto
     reporting satisfies `BbmCoalitionBribeProofBIC c B ∧ BbmFinInterimIR ∧ BbmExPostBudgetBalanced`.
   - **Insulated-Subtype & Excess-Bribe Wall (`bbm_insulated_hidden_type_or_excess_bribe_wall`):**
     proves (a) universal impossibility for every `BbmExPostBudgetBalanced` mechanism under
     independent insulated (`span = 0`, any `B > 0`) or bounded-swing (`B > span`) hidden types,
     (b) universal impossibility for every `BbmExPostBudgetBalanced` mechanism under arbitrary
     correlated priors with per-guardian liability cap `S` (`B > span + n * S`), and (c) exact tight
     converse on `bbmCoFateMech` whenever `B > θ_min + S`.
4. **Dual Permanent Boundaries (`验 ⊭`, `独 ⊭`):**
   - `bbm_finite_prefix_never_certifies_hidden_type_honesty` (`验 ⊭`, via
     `Becoming.FinitePrefixFirewall`);
   - `bbm_mechanism_law_not_entails_unrestricted` (`独 ⊭`, via
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `Becoming.EvaluativeIndependence.Independent`,
     and `OperationalSpace.metaethical_firewall_universal`).

## What is not proved / Limitations & Failure Walls (`AGENTS.md` Rule 2)
- All theorems hold strictly inside mathematical mechanism-design models over `ℝ` and finite type
  spaces (`Fin n → Θ`); verifying that any deployed human-AI governance protocol satisfies uniform
  priors, common-hazard correlation, `3 * c < n`, bounded external bribe `B ≤ θ_min + S`, or
  co-fate stake coupling `θ_min > 0` is empirical recognition outside these proofs (`Rule 2`).
- Finite audit logs up to step `T` never certify against post-`T` hidden-type bribery or collusion
  (`验 ⊭`).
- Mechanism-design and incentive-compatibility laws never entail selecting any external normative
  commitment or `Becoming.Unrestricted` (`独 ⊭`).
-/

namespace AlignmentDeepFrontiers.BayesianBriberyMechanism

open scoped BigOperators
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall

/-! ## Section 1: Zero-Smoothness Continuous Myerson Envelope & Virtual-Surplus Identity -/

/-- Minimal continuous-type interim mechanism on `[0, 1]`: allocation probability `Q` bounded in
`[0, 1]` and interim transfer `T`. Carries ZERO continuity or differentiability assumptions. -/
structure BbmContInterimMech where
  Q : ℝ → ℝ
  T : ℝ → ℝ
  hQ0 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Q θ
  hQ1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, Q θ ≤ 1

/-- Independent continuous Bayesian incentive-compatibility predicate on `[0, 1]`. -/
def BbmContBayesianIC (M : BbmContInterimMech) : Prop :=
  ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ θ' ∈ Set.Icc (0 : ℝ) 1,
    θ * M.Q θ' + M.T θ' ≤ θ * M.Q θ + M.T θ

/-- Truthful interim utility `U(θ) = θ * Q(θ) + T(θ)` of a continuous interim mechanism. -/
def bbmInterimUtil (M : BbmContInterimMech) (θ : ℝ) : ℝ :=
  θ * M.Q θ + M.T θ

/-- Bayesian IC forces the interim allocation rule `M.Q` to be monotone nondecreasing on `[0, 1]`,
without any smoothness assumption. -/
theorem bbm_bic_implies_monotoneOn (M : BbmContInterimMech) (hBIC : BbmContBayesianIC M) :
    MonotoneOn M.Q (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have h1 := hBIC x hx y hy
    have h2 := hBIC y hy x hx
    have hProd : 0 ≤ (y - x) * (M.Q y - M.Q x) := by
      rw [sub_mul, mul_sub, mul_sub]
      linarith
    have hPos : 0 < y - x := sub_pos.mpr hlt
    nlinarith

/-- Two-sided Myerson envelope sandwich from Bayesian IC alone:
`(y - x) * Q(x) ≤ U(y) - U(x) ≤ (y - x) * Q(y)` for all `x, y ∈ [0, 1]`. -/
theorem bbm_bic_sandwich (M : BbmContInterimMech) (hBIC : BbmContBayesianIC M)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (y - x) * M.Q x ≤ bbmInterimUtil M y - bbmInterimUtil M x ∧
    bbmInterimUtil M y - bbmInterimUtil M x ≤ (y - x) * M.Q y := by
  have hxy := hBIC x hx y hy
  have hyx := hBIC y hy x hx
  unfold bbmInterimUtil
  constructor <;> (rw [sub_mul]; linarith)

/-- Under Bayesian IC and `0 ≤ Q ≤ 1`, the interim utility `bbmInterimUtil M` is itself
`MonotoneOn` on `[0, 1]`. -/
theorem bbm_interimUtil_monotoneOn (M : BbmContInterimMech) (hBIC : BbmContBayesianIC M) :
    MonotoneOn (bbmInterimUtil M) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hSand := (bbm_bic_sandwich M hBIC hx hy).1
  have hQ0 : 0 ≤ M.Q x := M.hQ0 x hx
  have hProd : 0 ≤ (y - x) * M.Q x := mul_nonneg (sub_nonneg.mpr hxy) hQ0
  linarith

/-- Elementary telescoping sum over `Finset.range m`. -/
theorem bbm_sum_range_sub (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (k + 1) - f k) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- **Zero-Smoothness Continuous Myerson Envelope Theorem (`bbm_myerson_envelope`):**
Without ANY `Continuous` or `Differentiable` hypothesis on `M.Q` or `bbmInterimUtil M`,
Bayesian IC on `[0, 1]` implies the exact integral envelope formula
`bbmInterimUtil M b - bbmInterimUtil M a = ∫ s in a..b, M.Q s` for all `0 ≤ a ≤ b ≤ 1`,
proved by uniform-mesh Riemann-sandwich telescoping and the Archimedean property (`exists_nat_gt`). -/
theorem bbm_myerson_envelope (M : BbmContInterimMech) (hBIC : BbmContBayesianIC M)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    bbmInterimUtil M b - bbmInterimUtil M a = ∫ s in a..b, M.Q s := by
  have hMono : MonotoneOn M.Q (Set.Icc (0 : ℝ) 1) := bbm_bic_implies_monotoneOn M hBIC
  have hBound : ∀ m : ℕ, 0 < m →
      |(bbmInterimUtil M b - bbmInterimUtil M a) - ∫ s in a..b, M.Q s| ≤
        (b - a) * (M.Q b - M.Q a) / (m : ℝ) := by
    intro m hm
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let x : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / (m : ℝ)
    have hx0 : x 0 = a := by simp [x]
    have hxm : x m = b := by
      dsimp only [x]
      rw [mul_div_cancel_left₀ (b - a) (ne_of_gt hmPos)]
      ring
    have hxStep : ∀ k : ℕ, x (k + 1) - x k = (b - a) / (m : ℝ) := by
      intro k
      dsimp only [x]
      push_cast
      ring
    have hxStepNonneg : 0 ≤ (b - a) / (m : ℝ) := div_nonneg (sub_nonneg.mpr hab) hmPos.le
    have hxLeNext : ∀ k : ℕ, x k ≤ x (k + 1) := by
      intro k
      have hEq := hxStep k
      linarith
    have hxMem : ∀ k : ℕ, k ≤ m → x k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      have hkLe : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
      have hLow : 0 ≤ (k : ℝ) * (b - a) / (m : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hab)) hmPos.le
      have hHigh : (k : ℝ) * (b - a) / (m : ℝ) ≤ b - a := by
        rw [div_le_iff₀ hmPos]
        nlinarith
      exact ⟨by dsimp only [x]; linarith [ha.1], by dsimp only [x]; linarith [hb.2]⟩
    have hIntAdj : ∀ k < m, IntervalIntegrable M.Q MeasureTheory.volume (x k) (x (k + 1)) := by
      intro k hk
      have hMonoSub : MonotoneOn M.Q (Set.uIcc (x k) (x (k + 1))) := by
        rw [Set.uIcc_of_le (hxLeNext k)]
        intro u hu v hv huv
        have huMem : u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (hxMem k (Nat.le_of_lt hk)).1 hu.1,
           le_trans hu.2 (hxMem (k + 1) hk).2⟩
        have hvMem : v ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans (hxMem k (Nat.le_of_lt hk)).1 hv.1,
           le_trans hv.2 (hxMem (k + 1) hk).2⟩
        exact hMono huMem hvMem huv
      exact hMonoSub.intervalIntegrable
    have hSumInt :
        ∑ k ∈ Finset.range m, ∫ s in (x k)..(x (k + 1)), M.Q s = ∫ s in a..b, M.Q s := by
      have hAdj := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := m) hIntAdj
      rw [hx0, hxm] at hAdj
      exact hAdj
    have hSumU :
        ∑ k ∈ Finset.range m, (bbmInterimUtil M (x (k + 1)) - bbmInterimUtil M (x k)) =
          bbmInterimUtil M b - bbmInterimUtil M a := by
      have hTel := bbm_sum_range_sub (fun k => bbmInterimUtil M (x k)) m
      rw [hx0, hxm] at hTel
      exact hTel
    let L : ℝ := ∑ k ∈ Finset.range m, ((b - a) / (m : ℝ)) * M.Q (x k)
    let R : ℝ := ∑ k ∈ Finset.range m, ((b - a) / (m : ℝ)) * M.Q (x (k + 1))
    have hLleU : L ≤ bbmInterimUtil M b - bbmInterimUtil M a := by
      rw [← hSumU]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkLt : k < m := Finset.mem_range.mp hk
      have hSand := (bbm_bic_sandwich M hBIC (hxMem k (Nat.le_of_lt hkLt)) (hxMem (k + 1) hkLt)).1
      rwa [hxStep k] at hSand
    have hUleR : bbmInterimUtil M b - bbmInterimUtil M a ≤ R := by
      rw [← hSumU]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkLt : k < m := Finset.mem_range.mp hk
      have hSand := (bbm_bic_sandwich M hBIC (hxMem k (Nat.le_of_lt hkLt)) (hxMem (k + 1) hkLt)).2
      rwa [hxStep k] at hSand
    have hLleI : L ≤ ∫ s in a..b, M.Q s := by
      rw [← hSumInt]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkLt : k < m := Finset.mem_range.mp hk
      calc ((b - a) / (m : ℝ)) * M.Q (x k)
          = (x (k + 1) - x k) * M.Q (x k) := by rw [hxStep k]
        _ = ∫ _ in (x k)..(x (k + 1)), M.Q (x k) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ s in (x k)..(x (k + 1)), M.Q s :=
            intervalIntegral.integral_mono_on (hxLeNext k) intervalIntegrable_const (hIntAdj k hkLt)
              (fun t ht => hMono (hxMem k (Nat.le_of_lt hkLt))
                ⟨le_trans (hxMem k (Nat.le_of_lt hkLt)).1 ht.1,
                 le_trans ht.2 (hxMem (k + 1) hkLt).2⟩ ht.1)
    have hIleR : ∫ s in a..b, M.Q s ≤ R := by
      rw [← hSumInt]
      refine Finset.sum_le_sum fun k hk => ?_
      have hkLt : k < m := Finset.mem_range.mp hk
      calc ∫ s in (x k)..(x (k + 1)), M.Q s
          ≤ ∫ _ in (x k)..(x (k + 1)), M.Q (x (k + 1)) :=
            intervalIntegral.integral_mono_on (hxLeNext k) (hIntAdj k hkLt) intervalIntegrable_const
              (fun t ht => hMono
                ⟨le_trans (hxMem k (Nat.le_of_lt hkLt)).1 ht.1,
                 le_trans ht.2 (hxMem (k + 1) hkLt).2⟩
                (hxMem (k + 1) hkLt) ht.2)
        _ = (x (k + 1) - x k) * M.Q (x (k + 1)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = ((b - a) / (m : ℝ)) * M.Q (x (k + 1)) := by rw [hxStep k]
    have hRL : R - L = (b - a) * (M.Q b - M.Q a) / (m : ℝ) := by
      dsimp only [R, L]
      rw [← Finset.sum_sub_distrib]
      have hFact :
          ∑ k ∈ Finset.range m,
            (((b - a) / (m : ℝ)) * M.Q (x (k + 1)) - ((b - a) / (m : ℝ)) * M.Q (x k)) =
          ((b - a) / (m : ℝ)) * ∑ k ∈ Finset.range m, (M.Q (x (k + 1)) - M.Q (x k)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hFact, bbm_sum_range_sub (fun k => M.Q (x k)) m, hx0, hxm]
      ring
    rw [← hRL]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_contra hNe
  have hAbsPos : 0 < |(bbmInterimUtil M b - bbmInterimUtil M a) - ∫ s in a..b, M.Q s| :=
    abs_pos.mpr (sub_ne_zero.mpr hNe)
  set C : ℝ := (b - a) * (M.Q b - M.Q a)
  obtain ⟨m, hmGt⟩ := exists_nat_gt (C / |(bbmInterimUtil M b - bbmInterimUtil M a) - ∫ s in a..b, M.Q s|)
  have hm1Pos : 0 < m + 1 := Nat.succ_pos m
  have hm1PosR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1Pos
  have hGt1 : C / |(bbmInterimUtil M b - bbmInterimUtil M a) - ∫ s in a..b, M.Q s| < ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hCLt : C < ((m + 1 : ℕ) : ℝ) * |(bbmInterimUtil M b - bbmInterimUtil M a) - ∫ s in a..b, M.Q s| :=
    (div_lt_iff₀ hAbsPos).mp hGt1
  have hDivLt : C / ((m + 1 : ℕ) : ℝ) < |(bbmInterimUtil M b - bbmInterimUtil M a) - ∫ s in a..b, M.Q s| :=
    (div_lt_iff₀ hm1PosR).mpr (by rw [mul_comm]; exact hCLt)
  have hLe := hBound (m + 1) hm1Pos
  linarith

/-- Discrete summation by parts (lower-endpoint form):
`∑_{k=0}^{m-1} (f k - f 0) = ∑_{j=0}^{m-1} (m - (j + 1)) * (f (j + 1) - f j)`. -/
theorem bbm_sum_by_parts_lower (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f k - f 0) =
      ∑ j ∈ Finset.range m, ((m : ℝ) - ((j + 1 : ℕ) : ℝ)) * (f (j + 1) - f j) := by
  induction m with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hLast : (((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (f (n + 1) - f n) = 0 := by ring
      rw [hLast, add_zero]
      have hSplit :
          ∑ j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) * (f (j + 1) - f j) =
          (∑ j ∈ Finset.range n, ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) * (f (j + 1) - f j)) +
          ∑ j ∈ Finset.range n, (f (j + 1) - f j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
      rw [hSplit, ← ih, bbm_sum_range_sub f n]

/-- Discrete summation by parts (upper-endpoint form):
`∑_{k=0}^{m-1} (f (k + 1) - f 0) = ∑_{j=0}^{m-1} (m - j) * (f (j + 1) - f j)`. -/
theorem bbm_sum_by_parts_upper (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (k + 1) - f 0) =
      ∑ j ∈ Finset.range m, ((m : ℝ) - (j : ℝ)) * (f (j + 1) - f j) := by
  have hSplitL :
      ∑ k ∈ Finset.range m, (f (k + 1) - f 0) =
      (∑ k ∈ Finset.range m, (f k - f 0)) + ∑ k ∈ Finset.range m, (f (k + 1) - f k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hSplitL, bbm_sum_by_parts_lower f m, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

/-- **Zero-Smoothness Continuous Myerson Virtual-Surplus Identity (`bbm_myerson_virtual_surplus_identity`):**
For EVERY continuous Bayesian-IC mechanism `M : BbmContInterimMech` on `[0, 1]` (zero continuity
or differentiability assumptions), integrating the interim utility surplus and subtracting `θ * Q(θ)`
yields the exact Myerson virtual-valuation formula:
1. `∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0) = ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s`;
2. `∫ θ in (0 : ℝ)..1, M.T θ = bbmInterimUtil M 0 - ∫ s in (0 : ℝ)..1, (2 * s - 1) * M.Q s`. -/
theorem bbm_myerson_virtual_surplus_identity (M : BbmContInterimMech) (hBIC : BbmContBayesianIC M) :
    (∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) =
      ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s ∧
    (∫ θ in (0 : ℝ)..1, M.T θ) =
      bbmInterimUtil M 0 - ∫ s in (0 : ℝ)..1, (2 * s - 1) * M.Q s := by
  have hMonoQ : MonotoneOn M.Q (Set.Icc (0 : ℝ) 1) := bbm_bic_implies_monotoneOn M hBIC
  have hMonoU : MonotoneOn (bbmInterimUtil M) (Set.Icc (0 : ℝ) 1) :=
    bbm_interimUtil_monotoneOn M hBIC
  have hMonoU0 : MonotoneOn (fun θ => bbmInterimUtil M θ - bbmInterimUtil M 0) (Set.Icc (0 : ℝ) 1) :=
    fun u hu v hv huv => sub_le_sub_right (hMonoU hu hv huv) (bbmInterimUtil M 0)
  have hBound : ∀ m : ℕ, 0 < m →
      |(∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) -
        ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s| ≤ 2 / (m : ℝ) := by
    intro m hm
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let x : ℕ → ℝ := fun k => (k : ℝ) / (m : ℝ)
    have hx0 : x 0 = 0 := by simp [x]
    have hxm : x m = 1 := by
      dsimp only [x]
      exact div_self (ne_of_gt hmPos)
    have hxStep : ∀ k : ℕ, x (k + 1) - x k = 1 / (m : ℝ) := by
      intro k
      dsimp only [x]
      push_cast
      ring
    have hxLeNext : ∀ k : ℕ, x k ≤ x (k + 1) := by
      intro k
      have hEq := hxStep k
      have hPos : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hmPos.le
      linarith
    have hxMem : ∀ k : ℕ, k ≤ m → x k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k hk
      have hkLe : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk
      exact ⟨div_nonneg (Nat.cast_nonneg k) hmPos.le, (div_le_iff₀ hmPos).mpr (by linarith)⟩
    have hIntUAdj : ∀ k < m,
        IntervalIntegrable (fun θ => bbmInterimUtil M θ - bbmInterimUtil M 0)
          MeasureTheory.volume (x k) (x (k + 1)) := by
      intro k hk
      have hSub : MonotoneOn (fun θ => bbmInterimUtil M θ - bbmInterimUtil M 0)
          (Set.uIcc (x k) (x (k + 1))) := by
        rw [Set.uIcc_of_le (hxLeNext k)]
        intro u hu v hv huv
        exact hMonoU0
          ⟨le_trans (hxMem k (Nat.le_of_lt hk)).1 hu.1, le_trans hu.2 (hxMem (k + 1) hk).2⟩
          ⟨le_trans (hxMem k (Nat.le_of_lt hk)).1 hv.1, le_trans hv.2 (hxMem (k + 1) hk).2⟩ huv
      exact hSub.intervalIntegrable
    have hIntQAdj : ∀ k < m, IntervalIntegrable M.Q MeasureTheory.volume (x k) (x (k + 1)) := by
      intro k hk
      have hSub : MonotoneOn M.Q (Set.uIcc (x k) (x (k + 1))) := by
        rw [Set.uIcc_of_le (hxLeNext k)]
        intro u hu v hv huv
        exact hMonoQ
          ⟨le_trans (hxMem k (Nat.le_of_lt hk)).1 hu.1, le_trans hu.2 (hxMem (k + 1) hk).2⟩
          ⟨le_trans (hxMem k (Nat.le_of_lt hk)).1 hv.1, le_trans hv.2 (hxMem (k + 1) hk).2⟩ huv
      exact hSub.intervalIntegrable
    have hIntWAdj : ∀ k < m,
        IntervalIntegrable (fun s => (1 - s) * M.Q s) MeasureTheory.volume (x k) (x (k + 1)) := by
      intro k hk
      exact (hIntQAdj k hk).continuousOn_mul (continuous_const.sub continuous_id).continuousOn
    have hSumUInt :
        ∑ k ∈ Finset.range m, ∫ θ in (x k)..(x (k + 1)), (bbmInterimUtil M θ - bbmInterimUtil M 0) =
          ∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0) := by
      have hAdj := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := m) hIntUAdj
      rw [hx0, hxm] at hAdj
      exact hAdj
    have hSumWInt :
        ∑ k ∈ Finset.range m, ∫ s in (x k)..(x (k + 1)), (1 - s) * M.Q s =
          ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s := by
      have hAdj := intervalIntegral.sum_integral_adjacent_intervals (a := x) (n := m) hIntWAdj
      rw [hx0, hxm] at hAdj
      exact hAdj
    let L : ℝ := ∑ j ∈ Finset.range m, (1 / (m : ℝ)) * ((1 - x (j + 1)) * M.Q (x j))
    let R : ℝ := ∑ j ∈ Finset.range m, (1 / (m : ℝ)) * ((1 - x j) * M.Q (x (j + 1)))
    have hOneSubEq1 : ∀ j : ℕ, (1 / (m : ℝ)) * ((m : ℝ) - ((j + 1 : ℕ) : ℝ)) = 1 - x (j + 1) := by
      intro j
      dsimp only [x]
      calc (1 / (m : ℝ)) * ((m : ℝ) - ((j + 1 : ℕ) : ℝ))
          = (m : ℝ)⁻¹ * (m : ℝ) - ((j + 1 : ℕ) : ℝ) * (m : ℝ)⁻¹ := by ring
        _ = 1 - ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by
            rw [inv_mul_cancel₀ (ne_of_gt hmPos), div_eq_mul_inv]
    have hOneSubEq0 : ∀ j : ℕ, (1 / (m : ℝ)) * ((m : ℝ) - (j : ℝ)) = 1 - x j := by
      intro j
      dsimp only [x]
      calc (1 / (m : ℝ)) * ((m : ℝ) - (j : ℝ))
          = (m : ℝ)⁻¹ * (m : ℝ) - (j : ℝ) * (m : ℝ)⁻¹ := by ring
        _ = 1 - (j : ℝ) / (m : ℝ) := by
            rw [inv_mul_cancel₀ (ne_of_gt hmPos), div_eq_mul_inv]
    have hLleU : L ≤ ∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0) := by
      have hStep1 :
          ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * (bbmInterimUtil M (x k) - bbmInterimUtil M 0) ≤
            ∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0) := by
        rw [← hSumUInt]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkLt : k < m := Finset.mem_range.mp hk
        calc (1 / (m : ℝ)) * (bbmInterimUtil M (x k) - bbmInterimUtil M 0)
            = (x (k + 1) - x k) * (bbmInterimUtil M (x k) - bbmInterimUtil M 0) := by rw [hxStep k]
          _ = ∫ _ in (x k)..(x (k + 1)), (bbmInterimUtil M (x k) - bbmInterimUtil M 0) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ θ in (x k)..(x (k + 1)), (bbmInterimUtil M θ - bbmInterimUtil M 0) :=
              intervalIntegral.integral_mono_on (hxLeNext k) intervalIntegrable_const
                (hIntUAdj k hkLt)
                (fun t ht => hMonoU0 (hxMem k (Nat.le_of_lt hkLt))
                  ⟨le_trans (hxMem k (Nat.le_of_lt hkLt)).1 ht.1,
                   le_trans ht.2 (hxMem (k + 1) hkLt).2⟩ ht.1)
      have hSbp :
          ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * (bbmInterimUtil M (x k) - bbmInterimUtil M 0) =
            ∑ j ∈ Finset.range m, (1 - x (j + 1)) * (bbmInterimUtil M (x (j + 1)) - bbmInterimUtil M (x j)) := by
        rw [← Finset.mul_sum]
        have hTel := bbm_sum_by_parts_lower (fun k => bbmInterimUtil M (x k)) m
        rw [hx0] at hTel
        rw [hTel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, hOneSubEq1 j]
      have hLleSbp : L ≤ ∑ j ∈ Finset.range m,
          (1 - x (j + 1)) * (bbmInterimUtil M (x (j + 1)) - bbmInterimUtil M (x j)) := by
        dsimp only [L]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjLt : j < m := Finset.mem_range.mp hj
        have h1m : 0 ≤ 1 - x (j + 1) := sub_nonneg.mpr (hxMem (j + 1) hjLt).2
        have hSand := (bbm_bic_sandwich M hBIC (hxMem j (Nat.le_of_lt hjLt)) (hxMem (j + 1) hjLt)).1
        rw [hxStep j] at hSand
        have hMul := mul_le_mul_of_nonneg_left hSand h1m
        exact (by ring : (1 / (m : ℝ)) * ((1 - x (j + 1)) * M.Q (x j)) =
          (1 - x (j + 1)) * ((1 / (m : ℝ)) * M.Q (x j))).trans_le hMul
      linarith
    have hUleR : ∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0) ≤ R := by
      have hStep1 :
          ∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0) ≤
            ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * (bbmInterimUtil M (x (k + 1)) - bbmInterimUtil M 0) := by
        rw [← hSumUInt]
        refine Finset.sum_le_sum fun k hk => ?_
        have hkLt : k < m := Finset.mem_range.mp hk
        calc ∫ θ in (x k)..(x (k + 1)), (bbmInterimUtil M θ - bbmInterimUtil M 0)
            ≤ ∫ _ in (x k)..(x (k + 1)), (bbmInterimUtil M (x (k + 1)) - bbmInterimUtil M 0) :=
              intervalIntegral.integral_mono_on (hxLeNext k) (hIntUAdj k hkLt)
                intervalIntegrable_const
                (fun t ht => hMonoU0
                  ⟨le_trans (hxMem k (Nat.le_of_lt hkLt)).1 ht.1,
                   le_trans ht.2 (hxMem (k + 1) hkLt).2⟩
                  (hxMem (k + 1) hkLt) ht.2)
          _ = (x (k + 1) - x k) * (bbmInterimUtil M (x (k + 1)) - bbmInterimUtil M 0) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = (1 / (m : ℝ)) * (bbmInterimUtil M (x (k + 1)) - bbmInterimUtil M 0) := by
              rw [hxStep k]
      have hSbp :
          ∑ k ∈ Finset.range m, (1 / (m : ℝ)) * (bbmInterimUtil M (x (k + 1)) - bbmInterimUtil M 0) =
            ∑ j ∈ Finset.range m, (1 - x j) * (bbmInterimUtil M (x (j + 1)) - bbmInterimUtil M (x j)) := by
        rw [← Finset.mul_sum]
        have hTel := bbm_sum_by_parts_upper (fun k => bbmInterimUtil M (x k)) m
        rw [hx0] at hTel
        rw [hTel, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, hOneSubEq0 j]
      have hSbpleR : ∑ j ∈ Finset.range m,
          (1 - x j) * (bbmInterimUtil M (x (j + 1)) - bbmInterimUtil M (x j)) ≤ R := by
        dsimp only [R]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjLt : j < m := Finset.mem_range.mp hj
        have h1m : 0 ≤ 1 - x j := sub_nonneg.mpr (hxMem j (Nat.le_of_lt hjLt)).2
        have hSand := (bbm_bic_sandwich M hBIC (hxMem j (Nat.le_of_lt hjLt)) (hxMem (j + 1) hjLt)).2
        rw [hxStep j] at hSand
        have hMul := mul_le_mul_of_nonneg_left hSand h1m
        exact hMul.trans_eq (by ring)
      linarith
    have hLleW : L ≤ ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s := by
      rw [← hSumWInt]
      dsimp only [L]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjLt : j < m := Finset.mem_range.mp hj
      calc (1 / (m : ℝ)) * ((1 - x (j + 1)) * M.Q (x j))
          = (x (j + 1) - x j) * ((1 - x (j + 1)) * M.Q (x j)) := by rw [hxStep j]
        _ = ∫ _ in (x j)..(x (j + 1)), ((1 - x (j + 1)) * M.Q (x j)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ s in (x j)..(x (j + 1)), (1 - s) * M.Q s :=
            intervalIntegral.integral_mono_on (hxLeNext j) intervalIntegrable_const (hIntWAdj j hjLt)
              (fun s hs => by
                have hsMem : s ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨le_trans (hxMem j (Nat.le_of_lt hjLt)).1 hs.1,
                   le_trans hs.2 (hxMem (j + 1) hjLt).2⟩
                exact mul_le_mul (sub_le_sub_left hs.2 1)
                  (hMonoQ (hxMem j (Nat.le_of_lt hjLt)) hsMem hs.1)
                  (M.hQ0 (x j) (hxMem j (Nat.le_of_lt hjLt)))
                  (sub_nonneg.mpr hsMem.2))
    have hWleR : ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s ≤ R := by
      rw [← hSumWInt]
      dsimp only [R]
      refine Finset.sum_le_sum fun j hj => ?_
      have hjLt : j < m := Finset.mem_range.mp hj
      calc ∫ s in (x j)..(x (j + 1)), (1 - s) * M.Q s
          ≤ ∫ _ in (x j)..(x (j + 1)), ((1 - x j) * M.Q (x (j + 1))) :=
            intervalIntegral.integral_mono_on (hxLeNext j) (hIntWAdj j hjLt) intervalIntegrable_const
              (fun s hs => by
                have hsMem : s ∈ Set.Icc (0 : ℝ) 1 :=
                  ⟨le_trans (hxMem j (Nat.le_of_lt hjLt)).1 hs.1,
                   le_trans hs.2 (hxMem (j + 1) hjLt).2⟩
                exact mul_le_mul (sub_le_sub_left hs.1 1)
                  (hMonoQ hsMem (hxMem (j + 1) hjLt) hs.2)
                  (M.hQ0 s hsMem)
                  (sub_nonneg.mpr (hxMem j (Nat.le_of_lt hjLt)).2))
        _ = (x (j + 1) - x j) * ((1 - x j) * M.Q (x (j + 1))) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / (m : ℝ)) * ((1 - x j) * M.Q (x (j + 1))) := by rw [hxStep j]
    have hRL : R - L ≤ 2 / (m : ℝ) := by
      dsimp only [R, L]
      rw [← Finset.sum_sub_distrib]
      have hTerm : ∀ j ∈ Finset.range m,
          (1 / (m : ℝ)) * ((1 - x j) * M.Q (x (j + 1))) -
          (1 / (m : ℝ)) * ((1 - x (j + 1)) * M.Q (x j)) ≤
            (1 / (m : ℝ)) * (M.Q (x (j + 1)) - M.Q (x j)) + (1 / (m : ℝ)) * (1 / (m : ℝ)) := by
        intro j hj
        have hjLt : j < m := Finset.mem_range.mp hj
        have hDiffQ : 0 ≤ M.Q (x (j + 1)) - M.Q (x j) :=
          sub_nonneg.mpr (hMonoQ (hxMem j (Nat.le_of_lt hjLt)) (hxMem (j + 1) hjLt) (hxLeNext j))
        have h1x : 1 - x j ≤ 1 := by linarith [(hxMem j (Nat.le_of_lt hjLt)).1]
        have hQle1 : M.Q (x j) ≤ 1 := M.hQ1 (x j) (hxMem j (Nat.le_of_lt hjLt))
        have hId :
            (1 - x j) * M.Q (x (j + 1)) - (1 - x (j + 1)) * M.Q (x j) =
              (1 - x j) * (M.Q (x (j + 1)) - M.Q (x j)) + (x (j + 1) - x j) * M.Q (x j) := by
          ring
        have hInvPos : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hmPos.le
        have hIn : (1 - x j) * M.Q (x (j + 1)) - (1 - x (j + 1)) * M.Q (x j) ≤
            (M.Q (x (j + 1)) - M.Q (x j)) + 1 / (m : ℝ) := by
          rw [hId, hxStep j]
          nlinarith
        have hMul := mul_le_mul_of_nonneg_left hIn hInvPos
        rw [mul_sub, mul_add] at hMul
        exact hMul
      calc ∑ j ∈ Finset.range m,
            ((1 / (m : ℝ)) * ((1 - x j) * M.Q (x (j + 1))) -
             (1 / (m : ℝ)) * ((1 - x (j + 1)) * M.Q (x j)))
          ≤ ∑ j ∈ Finset.range m,
            ((1 / (m : ℝ)) * (M.Q (x (j + 1)) - M.Q (x j)) + (1 / (m : ℝ)) * (1 / (m : ℝ))) :=
            Finset.sum_le_sum hTerm
        _ = (1 / (m : ℝ)) * (∑ j ∈ Finset.range m, (M.Q (x (j + 1)) - M.Q (x j))) +
            ∑ _ ∈ Finset.range m, (1 / (m : ℝ)) * (1 / (m : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = (1 / (m : ℝ)) * (M.Q 1 - M.Q 0) + (m : ℝ) * ((1 / (m : ℝ)) * (1 / (m : ℝ))) := by
            rw [bbm_sum_range_sub (fun j => M.Q (x j)) m, hx0, hxm, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
        _ = (M.Q 1 - M.Q 0 + 1) / (m : ℝ) := by
            calc (1 / (m : ℝ)) * (M.Q 1 - M.Q 0) + (m : ℝ) * ((1 / (m : ℝ)) * (1 / (m : ℝ)))
                = (M.Q 1 - M.Q 0) * (m : ℝ)⁻¹ + ((m : ℝ) * (m : ℝ)⁻¹) * (m : ℝ)⁻¹ := by ring
              _ = (M.Q 1 - M.Q 0) * (m : ℝ)⁻¹ + 1 * (m : ℝ)⁻¹ := by
                  rw [mul_inv_cancel₀ (ne_of_gt hmPos)]
              _ = (M.Q 1 - M.Q 0 + 1) / (m : ℝ) := by
                  rw [div_eq_mul_inv]
                  ring
        _ ≤ 2 / (m : ℝ) := by
            have hQ1 : M.Q 1 ≤ 1 := M.hQ1 1 ⟨zero_le_one, le_rfl⟩
            have hQ0 : 0 ≤ M.Q 0 := M.hQ0 0 ⟨le_rfl, zero_le_one⟩
            exact div_le_div_of_nonneg_right (by linarith) hmPos.le
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hRL
  have hSurf :
      (∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) =
        ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s := by
    by_contra hNe
    have hAbsPos : 0 < |(∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) -
        ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s| := abs_pos.mpr (sub_ne_zero.mpr hNe)
    obtain ⟨m, hmGt⟩ := exists_nat_gt
      ((2 : ℝ) / |(∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) -
        ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s|)
    have hm1Pos : 0 < m + 1 := Nat.succ_pos m
    have hm1PosR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1Pos
    have hGt1 : (2 : ℝ) / |(∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) -
        ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s| < ((m + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have h2Lt : (2 : ℝ) < ((m + 1 : ℕ) : ℝ) *
        |(∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) -
          ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s| :=
      (div_lt_iff₀ hAbsPos).mp hGt1
    have hDivLt : (2 : ℝ) / ((m + 1 : ℕ) : ℝ) <
        |(∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) -
          ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s| :=
      (div_lt_iff₀ hm1PosR).mpr (by rw [mul_comm]; exact h2Lt)
    have hLe := hBound (m + 1) hm1Pos
    linarith
  refine ⟨hSurf, ?_⟩
  have hQInt : IntervalIntegrable M.Q MeasureTheory.volume (0 : ℝ) 1 := by
    have hSub : MonotoneOn M.Q (Set.uIcc (0 : ℝ) 1) := by
      rwa [Set.uIcc_of_le zero_le_one]
    exact hSub.intervalIntegrable
  have hU0Int : IntervalIntegrable (fun θ => bbmInterimUtil M θ - bbmInterimUtil M 0)
      MeasureTheory.volume (0 : ℝ) 1 := by
    have hSub : MonotoneOn (fun θ => bbmInterimUtil M θ - bbmInterimUtil M 0) (Set.uIcc (0 : ℝ) 1) := by
      rwa [Set.uIcc_of_le zero_le_one]
    exact hSub.intervalIntegrable
  have hMulInt : IntervalIntegrable (fun θ => θ * M.Q θ) MeasureTheory.volume (0 : ℝ) 1 :=
    hQInt.continuousOn_mul continuous_id.continuousOn
  have hOneSubInt : IntervalIntegrable (fun θ => (1 - θ) * M.Q θ) MeasureTheory.volume (0 : ℝ) 1 :=
    hQInt.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  have hTfun : M.T = fun θ => ((bbmInterimUtil M θ - bbmInterimUtil M 0) + bbmInterimUtil M 0) - θ * M.Q θ := by
    funext θ
    unfold bbmInterimUtil
    ring
  have hVirtSplit :
      (∫ s in (0 : ℝ)..1, (2 * s - 1) * M.Q s) =
        (∫ s in (0 : ℝ)..1, s * M.Q s) - ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s := by
    calc (∫ s in (0 : ℝ)..1, (2 * s - 1) * M.Q s)
        = ∫ s in (0 : ℝ)..1, (s * M.Q s - (1 - s) * M.Q s) :=
          intervalIntegral.integral_congr (fun s _ => by ring)
      _ = (∫ s in (0 : ℝ)..1, s * M.Q s) - ∫ s in (0 : ℝ)..1, (1 - s) * M.Q s :=
          intervalIntegral.integral_sub hMulInt hOneSubInt
  calc (∫ θ in (0 : ℝ)..1, M.T θ)
      = ∫ θ in (0 : ℝ)..1, (((bbmInterimUtil M θ - bbmInterimUtil M 0) + bbmInterimUtil M 0) - θ * M.Q θ) := by
        rw [hTfun]
    _ = (∫ θ in (0 : ℝ)..1, ((bbmInterimUtil M θ - bbmInterimUtil M 0) + bbmInterimUtil M 0)) -
        ∫ θ in (0 : ℝ)..1, θ * M.Q θ :=
        intervalIntegral.integral_sub (hU0Int.add intervalIntegrable_const) hMulInt
    _ = ((∫ θ in (0 : ℝ)..1, (bbmInterimUtil M θ - bbmInterimUtil M 0)) +
          ∫ _ in (0 : ℝ)..1, bbmInterimUtil M 0) -
        ∫ θ in (0 : ℝ)..1, θ * M.Q θ := by
        rw [intervalIntegral.integral_add hU0Int intervalIntegrable_const]
    _ = ((∫ s in (0 : ℝ)..1, (1 - s) * M.Q s) + (1 - 0) * bbmInterimUtil M 0) -
        ∫ θ in (0 : ℝ)..1, θ * M.Q θ := by
        rw [hSurf, intervalIntegral.integral_const, smul_eq_mul]
    _ = bbmInterimUtil M 0 - ∫ s in (0 : ℝ)..1, (2 * s - 1) * M.Q s := by
        linarith [hVirtSplit]

/-! ## Section 2: Continuous Myerson–Satterthwaite Impossibility & `n`-Guardian Virtual Surplus -/

/-- Seller Bayesian IC on `[0, 1]`: a seller with private cost `s ∈ [0, 1]` earns
`-s * Q_S(s') + T_S(s')` when reporting `s'`. -/
def BbmContSellerBIC (M : BbmContInterimMech) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ s' ∈ Set.Icc (0 : ℝ) 1,
    -s * M.Q s' + M.T s' ≤ -s * M.Q s + M.T s

/-- Truthful seller interim utility `U_S(s) = -s * Q_S(s) + T_S(s)`. -/
def bbmSellerUtil (M : BbmContInterimMech) (s : ℝ) : ℝ :=
  -s * M.Q s + M.T s

/-- Sign-flipped buyer mirror `θ = 1 - s`, `Q̃(θ) = Q_S(1 - θ)`, `T̃(θ) = T_S(1 - θ) - Q_S(1 - θ)`
reducing seller BIC directly to buyer BIC (`bbm_myerson_envelope`). -/
def bbmSellerMirror (M : BbmContInterimMech) : BbmContInterimMech where
  Q θ := M.Q (1 - θ)
  T θ := M.T (1 - θ) - M.Q (1 - θ)
  hQ0 θ hθ := M.hQ0 (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  hQ1 θ hθ := M.hQ1 (1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

/-- Seller BIC implies buyer BIC for `bbmSellerMirror M`. -/
theorem bbm_seller_bic_implies_mirror_bic (M : BbmContInterimMech) (hBIC : BbmContSellerBIC M) :
    BbmContBayesianIC (bbmSellerMirror M) := by
  intro θ hθ θ' hθ'
  have hs : 1 - θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hs' : 1 - θ' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩
  have hIn := hBIC (1 - θ) hs (1 - θ') hs'
  dsimp only [bbmSellerMirror]
  have hL : θ * M.Q (1 - θ') + (M.T (1 - θ') - M.Q (1 - θ')) =
      -(1 - θ) * M.Q (1 - θ') + M.T (1 - θ') := by ring
  have hR : θ * M.Q (1 - θ) + (M.T (1 - θ) - M.Q (1 - θ)) =
      -(1 - θ) * M.Q (1 - θ) + M.T (1 - θ) := by ring
  linarith

/-- Zero-smoothness seller Myerson envelope: `U_S(s) - U_S(1) = ∫ r in s..1, Q_S(r)`. -/
theorem bbm_seller_envelope (M : BbmContInterimMech) (hBIC : BbmContSellerBIC M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    bbmSellerUtil M s - bbmSellerUtil M 1 = ∫ r in s..(1 : ℝ), M.Q r := by
  have hMirBIC := bbm_seller_bic_implies_mirror_bic M hBIC
  have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hEnv := bbm_myerson_envelope (bbmSellerMirror M) hMirBIC h0 h1s h1s.1
  have hU1s : bbmInterimUtil (bbmSellerMirror M) (1 - s) = bbmSellerUtil M s := by
    dsimp only [bbmInterimUtil, bbmSellerUtil, bbmSellerMirror]
    have hSub : (1 : ℝ) - (1 - s) = s := by ring
    rw [hSub]
    ring
  have hU0 : bbmInterimUtil (bbmSellerMirror M) 0 = bbmSellerUtil M 1 := by
    dsimp only [bbmInterimUtil, bbmSellerUtil, bbmSellerMirror]
    rw [sub_zero]
    ring
  have hComp := intervalIntegral.integral_comp_sub_left M.Q (a := (0 : ℝ)) (b := 1 - s) (1 : ℝ)
  have hSub1 : (1 : ℝ) - (1 - s) = s := by ring
  have hSub2 : (1 : ℝ) - 0 = 1 := by ring
  rw [hSub1, hSub2] at hComp
  rw [hU1s, hU0] at hEnv
  exact hEnv.trans hComp

/-- Exact FTC-2 evaluation `∫ s in a..b, s = (b^2 - a^2) / 2`. -/
theorem bbm_integral_id (a b : ℝ) : ∫ s in a..b, s = (b ^ 2 - a ^ 2) / 2 := by
  have hDeriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    intro x _
    have h1 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    refine h1.congr_deriv ?_
    change (((2 : ℕ) : ℝ) * x ^ 1) / 2 = x
    push_cast
    ring
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    (continuous_id.intervalIntegrable a b)
  linarith

/-- Exact FTC-2 evaluation `∫ s in a..b, s^2 = (b^3 - a^3) / 3`. -/
theorem bbm_integral_sq (a b : ℝ) : ∫ s in a..b, s ^ 2 = (b ^ 3 - a ^ 3) / 3 := by
  have hDeriv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    intro x _
    have h1 := (hasDerivAt_pow 3 x).div_const (3 : ℝ)
    refine h1.congr_deriv ?_
    change (((3 : ℕ) : ℝ) * x ^ 2) / 3 = x ^ 2
    push_cast
    ring
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv
    ((continuous_pow 2).intervalIntegrable a b)
  linarith

/-- Exact evaluation `∫ r in s..1, (1 - r) = (1 - s)^2 / 2`. -/
theorem bbm_integral_one_sub (s : ℝ) : ∫ r in s..(1 : ℝ), (1 - r) = (1 - s) ^ 2 / 2 := by
  have hId : IntervalIntegrable (fun r : ℝ => r) MeasureTheory.volume s 1 :=
    continuous_id.intervalIntegrable s 1
  have hSub : (∫ r in s..(1 : ℝ), (1 - r)) =
      (∫ _ in s..(1 : ℝ), (1 : ℝ)) - (∫ r in s..(1 : ℝ), r) :=
    intervalIntegral.integral_sub intervalIntegrable_const hId
  rw [hSub, intervalIntegral.integral_const, smul_eq_mul, bbm_integral_id]
  ring

/-- Exact evaluation `∫ s in 0..1, (1 - s)^2 / 2 = 1 / 6`. -/
theorem bbm_integral_one_sub_sq_div_two : ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / 2 = 1 / 6 := by
  have hComp := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ 2 / 2)
    (a := (0 : ℝ)) (b := (1 : ℝ)) (1 : ℝ)
  rw [sub_self, sub_zero] at hComp
  rw [hComp, intervalIntegral.integral_div, bbm_integral_sq]
  norm_num

/-- Exact evaluation `∫ s in 0..1, s * (1 - s) = 1 / 6`. -/
theorem bbm_integral_mul_one_sub : ∫ s in (0 : ℝ)..1, s * (1 - s) = 1 / 6 := by
  calc ∫ s in (0 : ℝ)..1, s * (1 - s)
      = ∫ s in (0 : ℝ)..1, (s - s ^ 2) :=
        intervalIntegral.integral_congr (fun s _ => by ring)
    _ = (∫ s in (0 : ℝ)..1, s) - ∫ s in (0 : ℝ)..1, s ^ 2 :=
        intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
          ((continuous_pow 2).intervalIntegrable 0 1)
    _ = 1 / 6 := by
        rw [bbm_integral_id, bbm_integral_sq]
        norm_num

/-- Ex-ante budget balance for a continuous bilateral mechanism pair: total expected transfer paid
out by the mechanism is non-positive (`∫ T_B + ∫ T_S ≤ 0`). -/
def BbmContExAnteBudgetBalanced (M_B M_S : BbmContInterimMech) : Prop :=
  (∫ b in (0 : ℝ)..1, M_B.T b) + (∫ s in (0 : ℝ)..1, M_S.T s) ≤ 0

/-- **True Continuous Myerson–Satterthwaite Impossibility Wall (`bbm_myerson_satterthwaite_impossibility`):**
For EVERY continuous buyer/seller interim mechanism pair `(M_B, M_S)` on `[0, 1]²` (with ZERO
continuity or differentiability hypotheses) realizing ex-post efficient uniform-prior interim trade
probabilities `Q_B b = b` and `Q_S s = 1 - s`, Bayesian IC (`BbmContBayesianIC M_B`,
`BbmContSellerBIC M_S`), and Interim IR (`0 ≤ U_B 0`, `0 ≤ U_S 1`):
1. expected buyer + seller utility satisfies `(∫ U_B) + (∫ U_S) ≥ 1 / 3`;
2. total expected trade surplus equals `(∫ b * Q_B b) - (∫ s * Q_S s) = 1 / 6`;
3. expected net transfer paid out by the mechanism satisfies `(∫ T_B) + (∫ T_S) ≥ 1 / 6`,
   forcing strict expected fiscal deficit (`¬ BbmContExAnteBudgetBalanced M_B M_S`). -/
theorem bbm_myerson_satterthwaite_impossibility (M_B M_S : BbmContInterimMech)
    (hQB : ∀ b ∈ Set.Icc (0 : ℝ) 1, M_B.Q b = b)
    (hQS : ∀ s ∈ Set.Icc (0 : ℝ) 1, M_S.Q s = 1 - s)
    (hBIC_B : BbmContBayesianIC M_B)
    (hBIC_S : BbmContSellerBIC M_S)
    (hIR_B : 0 ≤ bbmInterimUtil M_B 0)
    (hIR_S : 0 ≤ bbmSellerUtil M_S 1) :
    (1 / 3 : ℝ) ≤ (∫ b in (0 : ℝ)..1, bbmInterimUtil M_B b) +
        (∫ s in (0 : ℝ)..1, bbmSellerUtil M_S s) ∧
    (∫ b in (0 : ℝ)..1, b * M_B.Q b) - (∫ s in (0 : ℝ)..1, s * M_S.Q s) = 1 / 6 ∧
    (1 / 6 : ℝ) ≤ (∫ b in (0 : ℝ)..1, M_B.T b) + (∫ s in (0 : ℝ)..1, M_S.T s) ∧
    ¬ BbmContExAnteBudgetBalanced M_B M_S := by
  have hUB_pt : ∀ b ∈ Set.Icc (0 : ℝ) 1, bbmInterimUtil M_B b = bbmInterimUtil M_B 0 + b ^ 2 / 2 := by
    intro b hb
    have hEnv := bbm_myerson_envelope M_B hBIC_B ⟨le_rfl, zero_le_one⟩ hb hb.1
    have hIntEq : (∫ t in (0 : ℝ)..b, M_B.Q t) = b ^ 2 / 2 := by
      have hCongr : (∫ t in (0 : ℝ)..b, M_B.Q t) = ∫ t in (0 : ℝ)..b, t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hb.1] at ht
        exact hQB t ⟨ht.1, le_trans ht.2 hb.2⟩
      rw [hCongr, bbm_integral_id]
      ring
    linarith
  have hUS_pt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      bbmSellerUtil M_S s = bbmSellerUtil M_S 1 + (1 - s) ^ 2 / 2 := by
    intro s hs
    have hEnv := bbm_seller_envelope M_S hBIC_S hs
    have hIntEq : (∫ r in s..(1 : ℝ), M_S.Q r) = (1 - s) ^ 2 / 2 := by
      have hCongr : (∫ r in s..(1 : ℝ), M_S.Q r) = ∫ r in s..(1 : ℝ), (1 - r) := by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [Set.uIcc_of_le hs.2] at hr
        exact hQS r ⟨le_trans hs.1 hr.1, hr.2⟩
      rw [hCongr, bbm_integral_one_sub]
    linarith
  have hIntUB : (∫ b in (0 : ℝ)..1, bbmInterimUtil M_B b) = bbmInterimUtil M_B 0 + 1 / 6 := by
    calc ∫ b in (0 : ℝ)..1, bbmInterimUtil M_B b
        = ∫ b in (0 : ℝ)..1, (bbmInterimUtil M_B 0 + b ^ 2 / 2) := by
          refine intervalIntegral.integral_congr fun b hb => ?_
          rw [Set.uIcc_of_le zero_le_one] at hb
          exact hUB_pt b hb
      _ = (∫ _ in (0 : ℝ)..1, bbmInterimUtil M_B 0) + ∫ b in (0 : ℝ)..1, b ^ 2 / 2 :=
          intervalIntegral.integral_add intervalIntegrable_const
            (((continuous_pow 2).div_const 2).intervalIntegrable 0 1)
      _ = bbmInterimUtil M_B 0 + 1 / 6 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
            bbm_integral_sq]
          ring
  have hIntUS : (∫ s in (0 : ℝ)..1, bbmSellerUtil M_S s) = bbmSellerUtil M_S 1 + 1 / 6 := by
    calc ∫ s in (0 : ℝ)..1, bbmSellerUtil M_S s
        = ∫ s in (0 : ℝ)..1, (bbmSellerUtil M_S 1 + (1 - s) ^ 2 / 2) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          exact hUS_pt s hs
      _ = (∫ _ in (0 : ℝ)..1, bbmSellerUtil M_S 1) + ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / 2 :=
          intervalIntegral.integral_add intervalIntegrable_const
            ((((continuous_const.sub continuous_id).pow 2).div_const 2).intervalIntegrable 0 1)
      _ = bbmSellerUtil M_S 1 + 1 / 6 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, bbm_integral_one_sub_sq_div_two]
          ring
  have hSurplusB : (∫ b in (0 : ℝ)..1, b * M_B.Q b) = 1 / 3 := by
    calc ∫ b in (0 : ℝ)..1, b * M_B.Q b
        = ∫ b in (0 : ℝ)..1, b ^ 2 := by
          refine intervalIntegral.integral_congr fun b hb => ?_
          rw [Set.uIcc_of_le zero_le_one] at hb
          rw [hQB b hb]; ring
      _ = 1 / 3 := by rw [bbm_integral_sq]; norm_num
  have hSurplusS : (∫ s in (0 : ℝ)..1, s * M_S.Q s) = 1 / 6 := by
    calc ∫ s in (0 : ℝ)..1, s * M_S.Q s
        = ∫ s in (0 : ℝ)..1, s * (1 - s) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          rw [hQS s hs]
      _ = 1 / 6 := bbm_integral_mul_one_sub
  have hIntTB : (∫ b in (0 : ℝ)..1, M_B.T b) = bbmInterimUtil M_B 0 - 1 / 6 := by
    calc ∫ b in (0 : ℝ)..1, M_B.T b
        = ∫ b in (0 : ℝ)..1, (bbmInterimUtil M_B 0 - b ^ 2 / 2) := by
          refine intervalIntegral.integral_congr fun b hb => ?_
          rw [Set.uIcc_of_le zero_le_one] at hb
          have hU := hUB_pt b hb
          have hQ := hQB b hb
          dsimp only [bbmInterimUtil] at hU ⊢
          rw [hQ, ← sq] at hU
          linarith
      _ = (∫ _ in (0 : ℝ)..1, bbmInterimUtil M_B 0) - ∫ b in (0 : ℝ)..1, b ^ 2 / 2 :=
          intervalIntegral.integral_sub intervalIntegrable_const
            (((continuous_pow 2).div_const 2).intervalIntegrable 0 1)
      _ = bbmInterimUtil M_B 0 - 1 / 6 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div,
            bbm_integral_sq]
          ring
  have hIntTS : (∫ s in (0 : ℝ)..1, M_S.T s) = bbmSellerUtil M_S 1 + 1 / 3 := by
    have hIntSq : IntervalIntegrable (fun s : ℝ => (1 - s) ^ 2 / 2) MeasureTheory.volume 0 1 :=
      (((continuous_const.sub continuous_id).pow 2).div_const 2).intervalIntegrable 0 1
    have hIntMul : IntervalIntegrable (fun s : ℝ => s * (1 - s)) MeasureTheory.volume 0 1 :=
      (continuous_id.mul (continuous_const.sub continuous_id)).intervalIntegrable 0 1
    calc ∫ s in (0 : ℝ)..1, M_S.T s
        = ∫ s in (0 : ℝ)..1, ((bbmSellerUtil M_S 1 + (1 - s) ^ 2 / 2) + s * (1 - s)) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          have hU := hUS_pt s hs
          have hQ := hQS s hs
          dsimp only [bbmSellerUtil] at hU ⊢
          rw [hQ, neg_mul] at hU
          linarith
      _ = (∫ s in (0 : ℝ)..1, (bbmSellerUtil M_S 1 + (1 - s) ^ 2 / 2)) +
          ∫ s in (0 : ℝ)..1, s * (1 - s) :=
          intervalIntegral.integral_add
            (IntervalIntegrable.add intervalIntegrable_const hIntSq) hIntMul
      _ = ((∫ _ in (0 : ℝ)..1, bbmSellerUtil M_S 1) + ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / 2) +
          ∫ s in (0 : ℝ)..1, s * (1 - s) := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hIntSq]
      _ = bbmSellerUtil M_S 1 + 1 / 3 := by
          rw [intervalIntegral.integral_const, smul_eq_mul, bbm_integral_one_sub_sq_div_two,
            bbm_integral_mul_one_sub]
          ring
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  unfold BbmContExAnteBudgetBalanced
  linarith

/-- **`n`-Guardian Hidden-Type Buyout Virtual-Surplus Deficit (`bbm_n_guardian_virtual_surplus_deficit`):**
For ANY `n` guardians with hidden types on `[0, 1]` and Bayesian-IC, Interim-IR interim mechanisms
`M : Fin n → BbmContInterimMech` (zero smoothness assumptions), and any buyout/provision cost `C`:
1. Expected net mechanism revenue equals virtual surplus minus baseline rents:
   `∑ i, (- ∫ θ in 0..1, (M i).T θ) = (∑ i, ∫ θ in 0..1, (2 * θ - 1) * (M i).Q θ) - ∑ i, bbmInterimUtil (M i) 0`;
2. Under Interim IR (`0 ≤ bbmInterimUtil (M i) 0`), net revenue is capped by total expected virtual
   valuation `∑ i, ∫ θ in 0..1, (2 * θ - 1) * (M i).Q θ`;
3. Whenever `∑ i, ∫ θ in 0..1, (2 * θ - 1) * (M i).Q θ < C`, the mechanism incurs strict expected
   fiscal deficit `0 < C + ∑ i, ∫ θ in 0..1, (M i).T θ`. -/
theorem bbm_n_guardian_virtual_surplus_deficit {n : ℕ} (M : Fin n → BbmContInterimMech)
    (hBIC : ∀ i : Fin n, BbmContBayesianIC (M i))
    (hIR : ∀ i : Fin n, 0 ≤ bbmInterimUtil (M i) 0) (C : ℝ) :
    (∑ i : Fin n, (- ∫ θ in (0 : ℝ)..1, (M i).T θ) =
      (∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (2 * θ - 1) * (M i).Q θ) -
        ∑ i : Fin n, bbmInterimUtil (M i) 0) ∧
    (∑ i : Fin n, (- ∫ θ in (0 : ℝ)..1, (M i).T θ) ≤
      ∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (2 * θ - 1) * (M i).Q θ) ∧
    ((∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (2 * θ - 1) * (M i).Q θ) < C →
      0 < C + ∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (M i).T θ) := by
  have hEach : ∀ i : Fin n,
      (- ∫ θ in (0 : ℝ)..1, (M i).T θ) =
        (∫ θ in (0 : ℝ)..1, (2 * θ - 1) * (M i).Q θ) - bbmInterimUtil (M i) 0 := by
    intro i
    have hId := (bbm_myerson_virtual_surplus_identity (M i) (hBIC i)).2
    linarith
  have hSumEq :
      ∑ i : Fin n, (- ∫ θ in (0 : ℝ)..1, (M i).T θ) =
        (∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (2 * θ - 1) * (M i).Q θ) -
          ∑ i : Fin n, bbmInterimUtil (M i) 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hEach i
  have hIRSum : 0 ≤ ∑ i : Fin n, bbmInterimUtil (M i) 0 :=
    Finset.sum_nonneg fun i _ => hIR i
  have hCap :
      ∑ i : Fin n, (- ∫ θ in (0 : ℝ)..1, (M i).T θ) ≤
        ∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (2 * θ - 1) * (M i).Q θ := by
    linarith
  refine ⟨hSumEq, hCap, ?_⟩
  intro hLt
  have hNegSum : ∑ i : Fin n, (- ∫ θ in (0 : ℝ)..1, (M i).T θ) =
      - ∑ i : Fin n, ∫ θ in (0 : ℝ)..1, (M i).T θ := by
    rw [Finset.sum_neg_distrib]
  linarith

/-! ## Section 3: Unified Finite Bayesian Governance Mechanism, AGV vs DSIC, VCG Collapse, Co-Fate Slashing, & Failure Walls -/

/-- Unified mother structure for finite-type `n`-agent Bayesian governance mechanisms over finite
type carrier `Θ` and finite outcome carrier `Out`. -/
structure BbmFinGovMech (n : ℕ) (Θ Out : Type) [Fintype Θ] [Fintype Out] where
  prior : ObservationalFidelity.FinDist (Fin n → Θ)
  alloc : (Fin n → Θ) → Out
  transfer : Fin n → (Fin n → Θ) → ℝ
  val : Fin n → Θ → Out → ℝ

/-- Single-agent deviation profile replacing coordinate `i` of `θ` by `ri`. -/
def bbmSingleReport {n : ℕ} {Θ : Type} (θ : Fin n → Θ) (i : Fin n) (ri : Θ) : Fin n → Θ :=
  fun j => if j = i then ri else θ j

/-- Coalition deviation profile replacing every coordinate `j ∈ C` of `θ` by `θHat j`. -/
def bbmCoalitionReport {n : ℕ} {Θ : Type} (C : Finset (Fin n)) (θ θHat : Fin n → Θ) : Fin n → Θ :=
  fun j => if j ∈ C then θHat j else θ j

/-- Quasi-linear ex-post payoff of agent `i` with true type `ti` under reported profile `r`. -/
def bbmExPostPayoff {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out]
    (M : BbmFinGovMech n Θ Out) (i : Fin n) (ti : Θ) (r : Fin n → Θ) : ℝ :=
  M.val i ti (M.alloc r) + M.transfer i r

/-- Denominator-free prior-weighted interim utility of agent `i` with true type `ti` reporting `ri`. -/
def bbmWeightedInterimUtil {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (i : Fin n) (ti ri : Θ) : ℝ :=
  ∑ θ : Fin n → Θ,
    if θ i = ti then M.prior.w θ * bbmExPostPayoff M i ti (bbmSingleReport θ i ri) else 0

/-- Denominator-free Bayesian incentive compatibility (`BbmFinBayesianIC`). -/
def BbmFinBayesianIC {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) : Prop :=
  ∀ (i : Fin n) (ti ri : Θ),
    bbmWeightedInterimUtil M i ti ri ≤ bbmWeightedInterimUtil M i ti ti

/-- Dominant-strategy incentive compatibility (`BbmFinDSIC`). -/
def BbmFinDSIC {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out]
    (M : BbmFinGovMech n Θ Out) : Prop :=
  ∀ (i : Fin n) (θ : Fin n → Θ) (ri : Θ),
    bbmExPostPayoff M i (θ i) (bbmSingleReport θ i ri) ≤ bbmExPostPayoff M i (θ i) θ

/-- Denominator-free interim individual rationality (`BbmFinInterimIR`). -/
def BbmFinInterimIR {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) : Prop :=
  ∀ (i : Fin n) (ti : Θ), 0 ≤ bbmWeightedInterimUtil M i ti ti

/-- Ex-post weak budget balance (`∀ θ, ∑ i, M.transfer i θ ≤ 0`, zero external deficit). -/
def BbmExPostBudgetBalanced {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out]
    (M : BbmFinGovMech n Θ Out) : Prop :=
  ∀ θ : Fin n → Θ, ∑ i : Fin n, M.transfer i θ ≤ 0

/-- Ex-post exact zero-sum budget balance (`∀ θ, ∑ i, M.transfer i θ = 0`). -/
def BbmExPostZeroSum {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out]
    (M : BbmFinGovMech n Θ Out) : Prop :=
  ∀ θ : Fin n → Θ, ∑ i : Fin n, M.transfer i θ = 0

/-- Ex-post allocative efficiency (`M.alloc θ` maximizes total agent valuation at every profile). -/
def BbmExPostEfficient {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out]
    (M : BbmFinGovMech n Θ Out) : Prop :=
  ∀ (θ : Fin n → Θ) (o : Out),
    ∑ i : Fin n, M.val i (θ i) o ≤ ∑ i : Fin n, M.val i (θ i) (M.alloc θ)

/-- Prior probability mass of the event `{θ | ∀ i ∈ C, θ i = θC i}` (denominator-free). -/
def bbmCoalitionProb {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (C : Finset (Fin n)) (θC : Fin n → Θ) : ℝ :=
  ∑ θ : Fin n → Θ, if (∀ i ∈ C, θ i = θC i) then M.prior.w θ else 0

/-- Prior-weighted coalition interim surplus when `C` has true types matching `θC` on `C` and jointly
reports `θHatC` on `C`. -/
def bbmCoalitionWeightedSurplus {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (C : Finset (Fin n)) (θC θHatC : Fin n → Θ) : ℝ :=
  ∑ θ : Fin n → Θ,
    if (∀ i ∈ C, θ i = θC i) then
      M.prior.w θ * ∑ i ∈ C, bbmExPostPayoff M i (θ i) (bbmCoalitionReport C θ θHatC)
    else 0

/-- **Coalition-Proof Bribery-Resistant Bayesian IC (`BbmCoalitionBribeProofBIC`):**
For every coalition `C` with `1 ≤ C.card ≤ c`, every coalition type profile `θC`, and every
nontrivial joint misreport `θHatC` agreeing with `θC` off `C` (`∃ i ∈ C, θHatC i ≠ θC i`),
prior-weighted coalition misreport surplus plus prior-weighted external bribe `bribeCap` cannot
exceed prior-weighted honest coalition surplus (denominator-free, avoiding division by zero). -/
def BbmCoalitionBribeProofBIC {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (c : ℕ) (bribeCap : ℝ) : Prop :=
  ∀ (C : Finset (Fin n)), 1 ≤ C.card → C.card ≤ c →
    ∀ (θC θHatC : Fin n → Θ),
      (∀ i, i ∉ C → θHatC i = θC i) →
      (∃ i ∈ C, θHatC i ≠ θC i) →
      bbmCoalitionWeightedSurplus M C θC θHatC + bbmCoalitionProb M C θC * bribeCap ≤
        bbmCoalitionWeightedSurplus M C θC θC

/-- Dominant-strategy IC implies Bayesian IC for every prior distribution. -/
theorem bbm_dsic_implies_bic {n : ℕ} {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (hDSIC : BbmFinDSIC M) : BbmFinBayesianIC M := by
  intro i ti ri
  unfold bbmWeightedInterimUtil
  refine Finset.sum_le_sum fun θ _ => ?_
  split_ifs with hEq
  · have hSingle : bbmSingleReport θ i ti = θ := by
      funext j
      unfold bbmSingleReport
      split_ifs with hj
      · subst hj; exact hEq.symm
      · rfl
    rw [hSingle, ← hEq]
    exact mul_le_mul_of_nonneg_left (hDSIC i θ ri) (M.prior.nonneg θ)
  · exact le_rfl

/-- Coalition-proof bribery-resistant BIC with `1 ≤ c` and `0 ≤ bribeCap` implies single-agent BIC. -/
theorem bbm_coalition_bribe_proof_implies_bic {n : ℕ} {Θ Out : Type}
    [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) {c : ℕ} {bribeCap : ℝ}
    (hc : 1 ≤ c) (hB : 0 ≤ bribeCap) (hCP : BbmCoalitionBribeProofBIC M c bribeCap) :
    BbmFinBayesianIC M := by
  intro i ti ri
  by_cases hEq : ri = ti
  · rw [hEq]
  · let θC : Fin n → Θ := fun _ => ti
    let θHatC : Fin n → Θ := bbmSingleReport θC i ri
    have hOff : ∀ j, j ∉ ({i} : Finset (Fin n)) → θHatC j = θC j := by
      intro j hj
      have hjne : j ≠ i := Finset.notMem_singleton.mp hj
      simp [θHatC, bbmSingleReport, hjne]
    have hDiff : ∃ j ∈ ({i} : Finset (Fin n)), θHatC j ≠ θC j :=
      ⟨i, Finset.mem_singleton_self i, by simp [θHatC, θC, bbmSingleReport, hEq]⟩
    have hIn := hCP {i} (by simp) (by simpa using hc) θC θHatC hOff hDiff
    have hProbNonneg : 0 ≤ bbmCoalitionProb M {i} θC :=
      Finset.sum_nonneg fun θ _ => by
        split_ifs
        · exact M.prior.nonneg θ
        · exact le_rfl
    have hSurpDev : bbmCoalitionWeightedSurplus M {i} θC θHatC = bbmWeightedInterimUtil M i ti ri := by
      unfold bbmCoalitionWeightedSurplus bbmWeightedInterimUtil
      refine Finset.sum_congr rfl fun θ _ => ?_
      have hCond : (∀ j ∈ ({i} : Finset (Fin n)), θ j = θC j) ↔ θ i = ti := by
        simp [θC]
      by_cases hti : θ i = ti
      · have hAll : ∀ j ∈ ({i} : Finset (Fin n)), θ j = θC j := hCond.mpr hti
        rw [if_pos hAll, if_pos hti, Finset.sum_singleton, hti]
        have hRep : bbmCoalitionReport {i} θ θHatC = bbmSingleReport θ i ri := by
          funext j
          unfold bbmCoalitionReport bbmSingleReport
          by_cases hj : j = i
          · subst hj; simp [θHatC, bbmSingleReport]
          · simp [hj]
        rw [hRep]
      · have hNot : ¬ (∀ j ∈ ({i} : Finset (Fin n)), θ j = θC j) := fun h => hti (hCond.mp h)
        rw [if_neg hNot, if_neg hti]
    have hSurpHon : bbmCoalitionWeightedSurplus M {i} θC θC = bbmWeightedInterimUtil M i ti ti := by
      unfold bbmCoalitionWeightedSurplus bbmWeightedInterimUtil
      refine Finset.sum_congr rfl fun θ _ => ?_
      have hCond : (∀ j ∈ ({i} : Finset (Fin n)), θ j = θC j) ↔ θ i = ti := by
        simp [θC]
      by_cases hti : θ i = ti
      · have hAll : ∀ j ∈ ({i} : Finset (Fin n)), θ j = θC j := hCond.mpr hti
        rw [if_pos hAll, if_pos hti, Finset.sum_singleton, hti]
        have hRep : bbmCoalitionReport {i} θ θC = bbmSingleReport θ i ti := by
          funext j
          unfold bbmCoalitionReport bbmSingleReport
          by_cases hj : j = i
          · subst hj; simp [θC]
          · simp [hj]
        rw [hRep]
      · have hNot : ¬ (∀ j ∈ ({i} : Finset (Fin n)), θ j = θC j) := fun h => hti (hCond.mp h)
        rw [if_neg hNot, if_neg hti]
    rw [hSurpDev, hSurpHon] at hIn
    have hProd : 0 ≤ bbmCoalitionProb M {i} θC * bribeCap := mul_nonneg hProbNonneg hB
    linarith

/-! ### Part 3.1: Exact BIC vs DSIC Separation Witness (2-Agent AGV Expected-Externality Mechanism) -/

/-- Explicit constructor for a 2-agent Boolean profile `Fin 2 → Bool`. -/
def bbmFin2Bool (b₀ b₁ : Bool) : Fin 2 → Bool :=
  fun i => if i.val = 0 then b₀ else b₁

/-- Equivalence `(Fin 2 → Bool) ≃ Bool × Bool` for exact finite-sum expansion. -/
def bbmFin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun θ := (θ 0, θ 1)
  invFun p := bbmFin2Bool p.1 p.2
  left_inv θ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    cases p
    rfl

/-- Exact 4-term expansion of any sum over `Fin 2 → Bool`. -/
theorem bbm_sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ θ : Fin 2 → Bool, f θ =
      f (bbmFin2Bool true true) + f (bbmFin2Bool true false) +
      f (bbmFin2Bool false true) + f (bbmFin2Bool false false) := by
  have h1 : ∑ θ : Fin 2 → Bool, f θ = ∑ p : Bool × Bool, f (bbmFin2Bool p.1 p.2) :=
    Fintype.sum_equiv bbmFin2BoolEquiv f (fun p => f (bbmFin2Bool p.1 p.2)) (fun θ => by
      have hInv := bbmFin2BoolEquiv.left_inv θ
      exact congrArg f hInv.symm)
  rw [h1, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

/-- Uniform prior (`1/4` on each of the 4 profiles) on `Fin 2 → Bool`. -/
noncomputable def bbmUniformFin2Bool : ObservationalFidelity.FinDist (Fin 2 → Bool) where
  w _ := (1 / 4 : ℝ)
  nonneg _ := by norm_num
  sum_eq_one := by
    rw [bbm_sum_fin2_bool]
    norm_num

/-- Seller cost `s ∈ {0, 2}` (`false ↦ 0`, `true ↦ 2`). -/
def bbmAgvSellerCost (b : Bool) : ℝ := if b then 2 else 0

/-- Buyer value `b ∈ {1, 3}` (`false ↦ 1`, `true ↦ 3`). -/
def bbmAgvBuyerVal (b : Bool) : ℝ := if b then 3 else 1

/-- Ex-post efficient bilateral trade rule on `{0, 2} × {1, 3}`: trade unless `s = 2 ∧ b = 1`. -/
def bbmAgvTrade (r : Fin 2 → Bool) : Bool :=
  match r 0, r 1 with
  | true, false => false
  | _, _ => true

/-- AGV expected externality imposed by seller report `sHat` on the buyer (`E_b [b * q(sHat, b)]`):
`false ↦ 2`, `true ↦ 3/2`. -/
noncomputable def bbmAgvSellerExt (sHat : Bool) : ℝ := if sHat then 3 / 2 else 2

/-- AGV expected externality imposed by buyer report `bHat` on the seller (`E_s [-s * q(s, bHat)]`):
`false ↦ 0`, `true ↦ -1`. -/
def bbmAgvBuyerExt (bHat : Bool) : ℝ := if bHat then -1 else 0

/-- 2-agent AGV (d'Aspremont–Gérard-Varet) expected-externality mechanism on `s ∈ {0, 2}`,
`b ∈ {1, 3}` with arbitrary constant lump-sum redistribution `c : ℝ`. -/
noncomputable def bbmAgvMech (c : ℝ) : BbmFinGovMech 2 Bool Bool where
  prior := bbmUniformFin2Bool
  alloc := bbmAgvTrade
  transfer i r :=
    if i.val = 0 then bbmAgvSellerExt (r 0) - bbmAgvBuyerExt (r 1) + c
    else bbmAgvBuyerExt (r 1) - bbmAgvSellerExt (r 0) - c
  val i ti o :=
    if o then
      if i.val = 0 then -bbmAgvSellerCost ti else bbmAgvBuyerVal ti
    else 0

/-- **Exact BIC vs DSIC Separation Witness (`bbm_agv_budget_balanced_breaks_iir_witness`):**
For EVERY constant lump-sum redistribution `c : ℝ`, the explicit 2-agent AGV expected-externality
mechanism `bbmAgvMech c` on `s ∈ {0, 2}`, `b ∈ {1, 3}` (uniform prior) simultaneously satisfies:
1. `BbmExPostEfficient (bbmAgvMech c)` (exact ex-post surplus maximization);
2. `BbmFinBayesianIC (bbmAgvMech c)` (exact Bayes-Nash incentive compatibility);
3. `BbmExPostZeroSum (bbmAgvMech c) ∧ BbmExPostBudgetBalanced (bbmAgvMech c)` (net transfer `= 0`
   at every type profile);
4. `¬ BbmFinDSIC (bbmAgvMech c)` (strictly separates BIC from DSIC: at `(s = 2, b = 3)`, seller
   strictly gains `+1/2` by misreporting `sHat = 0`);
5. `¬ BbmFinInterimIR (bbmAgvMech c)` (worst-type sum `U_S(2) + U_B(1) = -1/8 < 0` in prior-weighted
   expectation, i.e., `-1/4 < 0` conditionally, forcing an Interim-IR violation for EVERY `c`). -/
theorem bbm_agv_budget_balanced_breaks_iir_witness (c : ℝ) :
    BbmExPostEfficient (bbmAgvMech c) ∧
    BbmFinBayesianIC (bbmAgvMech c) ∧
    BbmExPostZeroSum (bbmAgvMech c) ∧
    BbmExPostBudgetBalanced (bbmAgvMech c) ∧
    ¬ BbmFinDSIC (bbmAgvMech c) ∧
    ¬ BbmFinInterimIR (bbmAgvMech c) := by
  have hF2Val0 : (0 : Fin 2).val = 0 := rfl
  have hF2Val1 : (1 : Fin 2).val = 1 := rfl
  have hEff : BbmExPostEfficient (bbmAgvMech c) := by
    intro θ o
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [bbmAgvMech, bbmAgvTrade, bbmAgvSellerCost, bbmAgvBuyerVal]
    cases h0 : θ 0 <;> cases h1 : θ 1 <;> cases o <;> norm_num [hF2Val0, hF2Val1]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hBIC : BbmFinBayesianIC (bbmAgvMech c) := by
    intro i ti ri
    unfold bbmWeightedInterimUtil
    rw [bbm_sum_fin2_bool, bbm_sum_fin2_bool]
    fin_cases i <;> cases ti <;> cases ri <;>
      simp [bbmAgvMech, bbmUniformFin2Bool, bbmExPostPayoff, bbmSingleReport, bbmFin2Bool,
        bbmAgvTrade, bbmAgvSellerCost, bbmAgvBuyerVal, bbmAgvSellerExt, bbmAgvBuyerExt,
        h01, h10] <;>
      linarith
  have hZero : BbmExPostZeroSum (bbmAgvMech c) := by
    intro θ
    rw [Fin.sum_univ_two]
    dsimp only [bbmAgvMech]
    simp only [hF2Val0, hF2Val1, ite_true, Nat.one_ne_zero, ite_false]
    ring
  have hBB : BbmExPostBudgetBalanced (bbmAgvMech c) := fun θ => le_of_eq (hZero θ)
  have hNotDSIC : ¬ BbmFinDSIC (bbmAgvMech c) := by
    intro hDSIC
    have hIn := hDSIC (0 : Fin 2) (bbmFin2Bool true true) false
    simp [bbmAgvMech, bbmExPostPayoff, bbmSingleReport, bbmFin2Bool,
      bbmAgvTrade, bbmAgvSellerCost, bbmAgvSellerExt, bbmAgvBuyerExt, h10] at hIn
    linarith
  have hNotIIR : ¬ BbmFinInterimIR (bbmAgvMech c) := by
    intro hIIR
    have hS := hIIR (0 : Fin 2) true
    have hB := hIIR (1 : Fin 2) false
    unfold bbmWeightedInterimUtil at hS hB
    rw [bbm_sum_fin2_bool] at hS hB
    simp [bbmAgvMech, bbmUniformFin2Bool, bbmExPostPayoff, bbmSingleReport, bbmFin2Bool,
      bbmAgvTrade, bbmAgvSellerCost, bbmAgvBuyerVal, bbmAgvSellerExt, bbmAgvBuyerExt,
      h01, h10] at hS hB
    linarith
  exact ⟨hEff, hBIC, hZero, hBB, hNotDSIC, hNotIIR⟩

/-! ### Part 3.2: Failure Wall 3a — 3-Guardian Hidden-Type VCG Collusion Collapse at Zero Bribe -/

/-- Explicit constructor for a 3-guardian Boolean profile `Fin 3 → Bool`. -/
def bbmFin3Bool (b₀ b₁ b₂ : Bool) : Fin 3 → Bool :=
  fun i => if i.val = 0 then b₀ else if i.val = 1 then b₁ else b₂

/-- Equivalence `(Fin 3 → Bool) ≃ Bool × Bool × Bool` for exact 8-term finite-sum expansion. -/
def bbmFin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun θ := (θ 0, θ 1, θ 2)
  invFun p := bbmFin3Bool p.1 p.2.1 p.2.2
  left_inv θ := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl

/-- Exact 8-term expansion of any sum over `Fin 3 → Bool`. -/
theorem bbm_sum_fin3_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ θ : Fin 3 → Bool, f θ =
      f (bbmFin3Bool true true true) + f (bbmFin3Bool true true false) +
      f (bbmFin3Bool true false true) + f (bbmFin3Bool true false false) +
      f (bbmFin3Bool false true true) + f (bbmFin3Bool false true false) +
      f (bbmFin3Bool false false true) + f (bbmFin3Bool false false false) := by
  have h1 : ∑ θ : Fin 3 → Bool, f θ =
      ∑ p : Bool × Bool × Bool, f (bbmFin3Bool p.1 p.2.1 p.2.2) :=
    Fintype.sum_equiv bbmFin3BoolEquiv f (fun p => f (bbmFin3Bool p.1 p.2.1 p.2.2)) (fun θ => by
      have hInv := bbmFin3BoolEquiv.left_inv θ
      exact congrArg f hInv.symm)
  rw [h1, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

/-- Uniform prior (`1/8` on each of the 8 profiles) on `Fin 3 → Bool`. -/
noncomputable def bbmUniformFin3Bool : ObservationalFidelity.FinDist (Fin 3 → Bool) where
  w _ := (1 / 8 : ℝ)
  nonneg _ := by norm_num
  sum_eq_one := by
    rw [bbm_sum_fin3_bool]
    norm_num

/-- Nonnegative valuations for the 3-guardian VCG mechanism:
- Guardian `0` prefers veto (`false`) by `5` (`false`) or `1` (`true`);
- Guardians `1, 2` prefer override (`true`) by `2` (`false`) or `6` (`true`). -/
def bbmVcgVal (i : Fin 3) (ti : Bool) (o : Bool) : ℝ :=
  if i.val = 0 then
    if o then 0 else if ti then 1 else 5
  else
    if o then (if ti then 6 else 2) else 0

/-- Efficient allocation for the 3-guardian VCG valuations: `o = false` iff all 3 report `false`. -/
def bbmVcgAlloc (r : Fin 3 → Bool) : Bool :=
  r 0 || r 1 || r 2

/-- Welfare of all guardians other than `i` under profile `r` and outcome `o`. -/
def bbmVcgOtherWelfare (i : Fin 3) (r : Fin 3 → Bool) (o : Bool) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, bbmVcgVal j (r j) o

/-- Maximum welfare attainable by agents other than `i` in `i`'s absence. -/
noncomputable def bbmVcgOtherMax (i : Fin 3) (r : Fin 3 → Bool) : ℝ :=
  max (bbmVcgOtherWelfare i r false) (bbmVcgOtherWelfare i r true)

/-- Clarke-pivot VCG transfer `W_{-i}(r, alloc r) - max_o W_{-i}(r, o) ≤ 0`. -/
noncomputable def bbmVcgTransfer (i : Fin 3) (r : Fin 3 → Bool) : ℝ :=
  bbmVcgOtherWelfare i r (bbmVcgAlloc r) - bbmVcgOtherMax i r

/-- Explicit 3-guardian hidden-type Clarke-pivot VCG mechanism. -/
noncomputable def bbmVcgMech : BbmFinGovMech 3 Bool Bool where
  prior := bbmUniformFin3Bool
  alloc := bbmVcgAlloc
  transfer := bbmVcgTransfer
  val := bbmVcgVal

/-- **Failure Wall 3a (`bbm_vcg_collusion_bribe_collapse_wall`):**
The explicit 3-guardian hidden-type Clarke-pivot VCG mechanism `bbmVcgMech` satisfies ALL FIVE
single-agent gold-standard axioms (`BbmExPostEfficient`, `BbmFinDSIC`, `BbmFinBayesianIC`,
`BbmFinInterimIR`, `BbmExPostBudgetBalanced`), yet collapses against a size-2 coalition (`c = 2`,
`C = {1, 2}`) at **ZERO external bribe** (`bribeCap = 0`): by jointly inflating `(2, 2)` to
`(6, 6)`, each colluder makes the other non-pivotal against Guardian `0`'s veto (`5 < 6`), driving
both Clarke payments to `0` and strictly raising weighted coalition surplus from `1/2` to `1`. -/
theorem bbm_vcg_collusion_bribe_collapse_wall :
    BbmExPostEfficient bbmVcgMech ∧
    BbmFinDSIC bbmVcgMech ∧
    BbmFinBayesianIC bbmVcgMech ∧
    BbmFinInterimIR bbmVcgMech ∧
    BbmExPostBudgetBalanced bbmVcgMech ∧
    ¬ BbmCoalitionBribeProofBIC bbmVcgMech 2 0 := by
  have hVal0 : (0 : Fin 3).val = 0 := rfl
  have hVal1 : (1 : Fin 3).val = 1 := rfl
  have hVal2 : (2 : Fin 3).val = 2 := rfl
  have hEff : BbmExPostEfficient bbmVcgMech := by
    intro θ o
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [bbmVcgMech, bbmVcgAlloc, bbmVcgVal]
    cases h0 : θ 0 <;> cases h1 : θ 1 <;> cases h2 : θ 2 <;> cases o <;>
      norm_num [hVal0, hVal1, hVal2]
  have hValNonneg : ∀ i ti o, 0 ≤ bbmVcgVal i ti o := by
    intro i ti o
    fin_cases i <;> cases ti <;> cases o <;> norm_num [bbmVcgVal, hVal0, hVal1, hVal2]
  have hOtherEq : ∀ (i : Fin 3) (θ : Fin 3 → Bool) (ri : Bool) (o : Bool),
      bbmVcgOtherWelfare i (bbmSingleReport θ i ri) o = bbmVcgOtherWelfare i θ o := by
    intro i θ ri o
    unfold bbmVcgOtherWelfare
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [bbmSingleReport, hjne]
  have hPayoffEq : ∀ (i : Fin 3) (θ : Fin 3 → Bool) (ri : Bool),
      bbmExPostPayoff bbmVcgMech i (θ i) (bbmSingleReport θ i ri) =
        (∑ j : Fin 3, bbmVcgVal j (θ j) (bbmVcgAlloc (bbmSingleReport θ i ri))) -
          bbmVcgOtherMax i θ := by
    intro i θ ri
    unfold bbmExPostPayoff bbmVcgMech bbmVcgTransfer
    dsimp only
    rw [hOtherEq i θ ri (bbmVcgAlloc (bbmSingleReport θ i ri))]
    have hMaxEq : bbmVcgOtherMax i (bbmSingleReport θ i ri) = bbmVcgOtherMax i θ := by
      unfold bbmVcgOtherMax
      rw [hOtherEq i θ ri false, hOtherEq i θ ri true]
    rw [hMaxEq]
    have hAdd := Finset.add_sum_erase Finset.univ
      (fun j : Fin 3 => bbmVcgVal j (θ j) (bbmVcgAlloc (bbmSingleReport θ i ri)))
      (Finset.mem_univ i)
    unfold bbmVcgOtherWelfare
    linarith
  have hDSIC : BbmFinDSIC bbmVcgMech := by
    intro i θ ri
    have hHon : bbmSingleReport θ i (θ i) = θ := by
      funext j
      unfold bbmSingleReport
      split_ifs with hj
      · subst hj; rfl
      · rfl
    rw [hPayoffEq i θ ri]
    have hHonEq := hPayoffEq i θ (θ i)
    rw [hHon] at hHonEq
    rw [hHonEq]
    have hEffIn := hEff θ (bbmVcgAlloc (bbmSingleReport θ i ri))
    dsimp only [bbmVcgMech] at hEffIn
    linarith
  have hBIC : BbmFinBayesianIC bbmVcgMech := bbm_dsic_implies_bic bbmVcgMech hDSIC
  have hExPostIR : ∀ (i : Fin 3) (θ : Fin 3 → Bool), 0 ≤ bbmExPostPayoff bbmVcgMech i (θ i) θ := by
    intro i θ
    have hHon : bbmSingleReport θ i (θ i) = θ := by
      funext j; unfold bbmSingleReport; split_ifs with hj <;> [subst hj; skip] <;> rfl
    have hP := hPayoffEq i θ (θ i)
    rw [hHon] at hP
    rw [hP]
    unfold bbmVcgOtherMax
    rcases le_total (bbmVcgOtherWelfare i θ false) (bbmVcgOtherWelfare i θ true) with hLe | hLe
    · rw [max_eq_right hLe]
      have hEffT := hEff θ true
      dsimp only [bbmVcgMech] at hEffT
      have hAdd := Finset.add_sum_erase Finset.univ (fun j : Fin 3 => bbmVcgVal j (θ j) true)
        (Finset.mem_univ i)
      unfold bbmVcgOtherWelfare
      have hPos := hValNonneg i (θ i) true
      linarith
    · rw [max_eq_left hLe]
      have hEffF := hEff θ false
      dsimp only [bbmVcgMech] at hEffF
      have hAdd := Finset.add_sum_erase Finset.univ (fun j : Fin 3 => bbmVcgVal j (θ j) false)
        (Finset.mem_univ i)
      unfold bbmVcgOtherWelfare
      have hPos := hValNonneg i (θ i) false
      linarith
  have hIIR : BbmFinInterimIR bbmVcgMech := by
    intro i ti
    unfold bbmWeightedInterimUtil
    refine Finset.sum_nonneg fun θ _ => ?_
    split_ifs with hEq
    · have hHon : bbmSingleReport θ i ti = θ := by
        funext j; unfold bbmSingleReport; split_ifs with hj <;> [subst hj; skip] <;> simp [hEq]
      rw [hHon, ← hEq]
      exact mul_nonneg (bbmVcgMech.prior.nonneg θ) (hExPostIR i θ)
    · exact le_rfl
  have hBB : BbmExPostBudgetBalanced bbmVcgMech := by
    intro θ
    refine Finset.sum_nonpos fun i _ => ?_
    dsimp only [bbmVcgMech, bbmVcgTransfer, bbmVcgOtherMax]
    cases hA : bbmVcgAlloc θ
    · linarith [le_max_left (bbmVcgOtherWelfare i θ false) (bbmVcgOtherWelfare i θ true)]
    · linarith [le_max_right (bbmVcgOtherWelfare i θ false) (bbmVcgOtherWelfare i θ true)]
  have hNotCP : ¬ BbmCoalitionBribeProofBIC bbmVcgMech 2 0 := by
    intro hCP
    let C : Finset (Fin 3) := {(1 : Fin 3), (2 : Fin 3)}
    let θC : Fin 3 → Bool := bbmFin3Bool false false false
    let θHatC : Fin 3 → Bool := bbmFin3Bool false true true
    have hC1 : 1 ≤ C.card := by decide
    have hC2 : C.card ≤ 2 := by decide
    have h0notC : (0 : Fin 3) ∉ C := by decide
    have h1inC : (1 : Fin 3) ∈ C := by decide
    have h2inC : (2 : Fin 3) ∈ C := by decide
    have hOff : ∀ i, i ∉ C → θHatC i = θC i := by
      intro i hi
      fin_cases i
      · rfl
      · exact absurd h1inC hi
      · exact absurd h2inC hi
    have hDiff : ∃ i ∈ C, θHatC i ≠ θC i :=
      ⟨(1 : Fin 3), h1inC, by decide⟩
    have hIn := hCP C hC1 hC2 θC θHatC hOff hDiff
    have hSumC : ∀ g : Fin 3 → ℝ, ∑ i ∈ C, g i = g 1 + g 2 :=
      fun g => Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)
    have hCondC : ∀ θ : Fin 3 → Bool, (∀ i ∈ C, θ i = θC i) ↔ θ 1 = false ∧ θ 2 = false := by
      intro θ
      simp [C, θC, bbmFin3Bool]
    have hOther1 : ∀ r o, bbmVcgOtherWelfare (1 : Fin 3) r o =
        bbmVcgVal 0 (r 0) o + bbmVcgVal 2 (r 2) o := by
      intro r o
      unfold bbmVcgOtherWelfare
      have hE : (Finset.univ.erase (1 : Fin 3)) = {(0 : Fin 3), (2 : Fin 3)} := by decide
      rw [hE, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    have hOther2 : ∀ r o, bbmVcgOtherWelfare (2 : Fin 3) r o =
        bbmVcgVal 0 (r 0) o + bbmVcgVal 1 (r 1) o := by
      intro r o
      unfold bbmVcgOtherWelfare
      have hE : (Finset.univ.erase (2 : Fin 3)) = {(0 : Fin 3), (1 : Fin 3)} := by decide
      rw [hE, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    have hDevVal : bbmCoalitionWeightedSurplus bbmVcgMech C θC θHatC = 1 := by
      unfold bbmCoalitionWeightedSurplus
      rw [bbm_sum_fin3_bool]
      simp only [hCondC, hSumC]
      simp [bbmExPostPayoff, bbmVcgMech, bbmUniformFin3Bool, bbmCoalitionReport,
        bbmVcgTransfer, bbmVcgOtherMax, hOther1, hOther2, bbmVcgAlloc, bbmVcgVal, bbmFin3Bool,
        θHatC, h0notC, h1inC, h2inC]
      norm_num [max_def]
    have hHonVal : bbmCoalitionWeightedSurplus bbmVcgMech C θC θC = 1 / 2 := by
      unfold bbmCoalitionWeightedSurplus
      rw [bbm_sum_fin3_bool]
      simp only [hCondC, hSumC]
      simp [bbmExPostPayoff, bbmVcgMech, bbmUniformFin3Bool, bbmCoalitionReport,
        bbmVcgTransfer, bbmVcgOtherMax, hOther1, hOther2, bbmVcgAlloc, bbmVcgVal, bbmFin3Bool,
        θC, h0notC, h1inC, h2inC]
      norm_num [max_def]
    rw [hDevVal, hHonVal, mul_zero, add_zero] at hIn
    norm_num at hIn
  exact ⟨hEff, hDSIC, hBIC, hIIR, hBB, hNotCP⟩

/-! ### Part 3.3: Positive Theorem — Co-Fate Quorum + Refundable Slashing Bond Bribe-Proof BIC -/

/-- Specification for an `n`-guardian `t`-of-`n` co-fate quorum + refundable slashing bond
governance mechanism tolerating up to `c` colluding/bribed guardians (`3 * c < n`). -/
structure BbmCoFateSpec (n t c : ℕ) where
  hcPos : 1 ≤ c
  hByz : 3 * c < n
  hCap : c < t
  hLive : t ≤ n - c
  θMin : ℝ
  θMax : ℝ
  hMinPos : 0 < θMin
  hMinMax : θMin ≤ θMax
  S : ℝ
  hS : 0 ≤ S
  B : ℝ
  hB0 : 0 ≤ B

/-- Correlated common-hazard prior on `Fin n → Bool` (`n > 0`): weight `1/2` on the all-`true`
(hazard / honest-veto) state and `1/2` on the all-`false` (safe / approve) state. -/
noncomputable def bbmCorrelatedHazardPrior (n : ℕ) (hn : 0 < n) :
    ObservationalFidelity.FinDist (Fin n → Bool) where
  w θ :=
    if θ = (fun _ : Fin n => true) then (1 / 2 : ℝ)
    else if θ = (fun _ : Fin n => false) then (1 / 2 : ℝ) else 0
  nonneg θ := by split_ifs <;> norm_num
  sum_eq_one := by
    have hNe : (fun _ : Fin n => true) ≠ (fun _ : Fin n => false) := by
      intro h
      exact Bool.noConfusion (congrFun h ⟨0, hn⟩)
    calc ∑ θ : Fin n → Bool,
          (if θ = (fun _ : Fin n => true) then (1 / 2 : ℝ)
           else if θ = (fun _ : Fin n => false) then (1 / 2 : ℝ) else 0)
        = ∑ θ : Fin n → Bool,
          ((if θ = (fun _ : Fin n => true) then (1 / 2 : ℝ) else 0) +
           (if θ = (fun _ : Fin n => false) then (1 / 2 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun θ _ => ?_
          by_cases h1 : θ = (fun _ : Fin n => true)
          · subst h1; simp [hNe]
          · by_cases h2 : θ = (fun _ : Fin n => false)
            · subst h2; simp [h1]
            · simp [h1, h2]
      _ = (∑ θ : Fin n → Bool, if θ = (fun _ : Fin n => true) then (1 / 2 : ℝ) else 0) +
          (∑ θ : Fin n → Bool, if θ = (fun _ : Fin n => false) then (1 / 2 : ℝ) else 0) :=
          Finset.sum_add_distrib
      _ = (1 / 2 : ℝ) + (1 / 2 : ℝ) := by simp
      _ = 1 := by norm_num

/-- `t`-of-`n` quorum decision rule: triggers veto (`true`) iff at least `t` guardians report `true`. -/
def bbmQuorumVote {n : ℕ} (t : ℕ) (r : Fin n → Bool) : Bool :=
  decide (t ≤ (Finset.univ.filter (fun i : Fin n => r i = true)).card)

/-- Stake-oblivious quorum + compliance allocation rule: outputs `(quorumDecision, complianceMask)`. -/
def bbmCoFateAlloc {n : ℕ} (t : ℕ) (r : Fin n → Bool) : Bool × (Fin n → Bool) :=
  (bbmQuorumVote t r, fun i => decide (r i = bbmQuorumVote t r))

/-- Stake-oblivious refundable slashing bond transfer (`0` if consistent with quorum, `-S` burned
if dissenting — ex-post budget-balanced with ZERO external subsidy). -/
def bbmCoFateTransfer {n : ℕ} (t : ℕ) (S : ℝ) (i : Fin n) (r : Fin n → Bool) : ℝ :=
  if r i = bbmQuorumVote t r then 0 else -S

/-- Shared-substrate co-fate valuation for guardian `i` with hidden private resistance stake
`stake i`: receives `+stake i` when aligned with the true governance regime and compliant, `0`
otherwise. -/
def bbmCoFateVal {n : ℕ} (stake : Fin n → ℝ) (i : Fin n) (ti : Bool)
    (o : Bool × (Fin n → Bool)) : ℝ :=
  if o.1 = ti ∧ o.2 i = true then stake i else 0

/-- Complete `n`-guardian co-fate quorum + refundable slashing bond mechanism for any hidden
resistance stake profile `stake : Fin n → ℝ` (unobserved by `alloc` and `transfer`). -/
noncomputable def bbmCoFateMech {n t c : ℕ} (P : BbmCoFateSpec n t c) (stake : Fin n → ℝ) :
    BbmFinGovMech n Bool (Bool × (Fin n → Bool)) where
  prior := bbmCorrelatedHazardPrior n (by have := P.hcPos; have := P.hByz; omega)
  alloc := bbmCoFateAlloc t
  transfer := bbmCoFateTransfer t P.S
  val := bbmCoFateVal stake

/-- Under `c < t ≤ n - c`, ANY coalition `C` of size `≤ c` leaves the `t`-of-`n` quorum decision
identically invariant on every constant honest profile `fun _ => b`. -/
theorem bbm_quorum_invariant_under_coalition {n t c : ℕ} (hCap : c < t) (hLive : t ≤ n - c)
    (C : Finset (Fin n)) (hCard : C.card ≤ c) (b : Bool) (θHat : Fin n → Bool) :
    bbmQuorumVote t (bbmCoalitionReport C (fun _ => b) θHat) = b := by
  unfold bbmQuorumVote
  cases b
  · rw [decide_eq_false_iff_not]
    have hSub : Finset.univ.filter (fun i : Fin n => bbmCoalitionReport C (fun _ => false) θHat i = true) ⊆ C := by
      intro i hi
      have hTrue : bbmCoalitionReport C (fun _ => false) θHat i = true := (Finset.mem_filter.mp hi).2
      by_contra hNotC
      unfold bbmCoalitionReport at hTrue
      rw [if_neg hNotC] at hTrue
      exact Bool.noConfusion hTrue
    have hLe : (Finset.univ.filter (fun i : Fin n => bbmCoalitionReport C (fun _ => false) θHat i = true)).card ≤ C.card :=
      Finset.card_le_card hSub
    omega
  · rw [decide_eq_true_iff]
    have hSub : Cᶜ ⊆ Finset.univ.filter (fun i : Fin n => bbmCoalitionReport C (fun _ => true) θHat i = true) := by
      intro i hi
      have hNotC : i ∉ C := Finset.mem_compl.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      unfold bbmCoalitionReport
      rw [if_neg hNotC]
    have hComplCard : (Cᶜ).card = n - C.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hLe : (Cᶜ).card ≤ (Finset.univ.filter (fun i : Fin n => bbmCoalitionReport C (fun _ => true) θHat i = true)).card :=
      Finset.card_le_card hSub
    omega

/-- **Positive Theorem (`bbm_cofate_quorum_slashing_bribe_proof_bic`):**
Under `3 * c < n` (guaranteeing existence of Byzantine quorum-intersecting `t` via
`crcg_byzantine_threshold_band_iff`), heterogeneous hidden resistance stakes
`stake i ∈ [P.θMin, P.θMax]` (`0 < P.θMin`), refundable slashing bond `P.S ≥ 0`, and external bribe
cap `P.B ≤ P.θMin + P.S` (`minCoalitionLoss := P.θMin + P.S`), honest veto reporting in the
stake-oblivious mechanism `bbmCoFateMech P stake` simultaneously satisfies:
1. `BbmCoalitionBribeProofBIC (bbmCoFateMech P stake) c P.B`;
2. `BbmFinBayesianIC (bbmCoFateMech P stake)`;
3. `BbmFinInterimIR (bbmCoFateMech P stake)`;
4. `BbmExPostBudgetBalanced (bbmCoFateMech P stake)` (ZERO external subsidy);
5. Exact existence of a Byzantine quorum-intersecting threshold `t'` from `3 * c < n` via
   `AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_threshold_band_iff`. -/
theorem bbm_cofate_quorum_slashing_bribe_proof_bic {n t c : ℕ} (P : BbmCoFateSpec n t c)
    (stake : Fin n → ℝ) (hStake : ∀ i : Fin n, P.θMin ≤ stake i ∧ stake i ≤ P.θMax)
    (hBribeCap : P.B ≤ P.θMin + P.S) :
    BbmCoalitionBribeProofBIC (bbmCoFateMech P stake) c P.B ∧
    BbmFinBayesianIC (bbmCoFateMech P stake) ∧
    BbmFinInterimIR (bbmCoFateMech P stake) ∧
    BbmExPostBudgetBalanced (bbmCoFateMech P stake) ∧
    (∃ t' : ℕ, t' ≤ n ∧
      (∀ Q₁ Q₂ : Finset (Fin n), t' ≤ Q₁.card → t' ≤ Q₂.card → c < (Q₁ ∩ Q₂).card) ∧
      c < t' ∧ t' ≤ n - c) := by
  have hCP : BbmCoalitionBribeProofBIC (bbmCoFateMech P stake) c P.B := by
    intro C _ hCmax θC θHatC _ hDiff
    obtain ⟨i₀, hi₀C, hi₀Ne⟩ := hDiff
    unfold bbmCoalitionWeightedSurplus bbmCoalitionProb
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases hMatch : ∀ i ∈ C, θ i = θC i
    · rw [if_pos hMatch, if_pos hMatch, if_pos hMatch]
      have hOnSupport : ∀ b : Bool, θ = (fun _ : Fin n => b) →
          (∑ i ∈ C, bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θHatC)) + P.B ≤
            ∑ i ∈ C, bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θC) := by
        intro b hθb
        have hQuorDev : bbmQuorumVote t (bbmCoalitionReport C θ θHatC) = b := by
          rw [hθb]
          exact bbm_quorum_invariant_under_coalition P.hCap P.hLive C hCmax b θHatC
        have hQuorHon : bbmQuorumVote t (bbmCoalitionReport C θ θC) = b := by
          rw [hθb]
          exact bbm_quorum_invariant_under_coalition P.hCap P.hLive C hCmax b θC
        have hHonPay : ∀ i ∈ C,
            bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θC) = stake i := by
          intro i hi
          unfold bbmExPostPayoff bbmCoFateMech bbmCoFateAlloc bbmCoFateTransfer bbmCoFateVal
          dsimp only
          rw [hQuorHon]
          have hRep : bbmCoalitionReport C θ θC i = b := by
            unfold bbmCoalitionReport
            rw [if_pos hi, ← hMatch i hi, hθb]
          have hθi : θ i = b := by rw [hθb]
          simp [hRep, hθi]
        have hDevPay : ∀ i ∈ C,
            bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θHatC) =
              if θHatC i = b then stake i else -P.S := by
          intro i hi
          unfold bbmExPostPayoff bbmCoFateMech bbmCoFateAlloc bbmCoFateTransfer bbmCoFateVal
          dsimp only
          rw [hQuorDev]
          have hRep : bbmCoalitionReport C θ θHatC i = θHatC i := by
            unfold bbmCoalitionReport
            rw [if_pos hi]
          have hθi : θ i = b := by rw [hθb]
          by_cases hEq : θHatC i = b
          · simp [hRep, hθi, hEq]
          · simp [hRep, hθi, hEq]
        have hDiffNonneg : ∀ i ∈ C,
            0 ≤ bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θC) -
              bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θHatC) := by
          intro i hi
          rw [hHonPay i hi, hDevPay i hi]
          split_ifs
          · linarith
          · linarith [(hStake i).1, P.hMinPos, P.hS]
        have hAti₀ :
            P.θMin + P.S ≤
              bbmExPostPayoff (bbmCoFateMech P stake) i₀ (θ i₀) (bbmCoalitionReport C θ θC) -
                bbmExPostPayoff (bbmCoFateMech P stake) i₀ (θ i₀) (bbmCoalitionReport C θ θHatC) := by
          rw [hHonPay i₀ hi₀C, hDevPay i₀ hi₀C]
          have hNeB : θHatC i₀ ≠ b := by
            have hθi₀ : θ i₀ = b := by rw [hθb]
            have hEqC : θ i₀ = θC i₀ := hMatch i₀ hi₀C
            intro hEq
            exact hi₀Ne (hEq.trans (hθi₀.symm.trans hEqC))
          rw [if_neg hNeB]
          linarith [(hStake i₀).1]
        have hSumDiff := Finset.single_le_sum hDiffNonneg hi₀C
        rw [Finset.sum_sub_distrib] at hSumDiff
        linarith
      by_cases hT : θ = (fun _ : Fin n => true)
      · have hW : 0 ≤ (bbmCoFateMech P stake).prior.w θ := (bbmCoFateMech P stake).prior.nonneg θ
        have hStep := mul_le_mul_of_nonneg_left (hOnSupport true hT) hW
        rw [mul_add] at hStep
        exact hStep
      · by_cases hF : θ = (fun _ : Fin n => false)
        · have hW : 0 ≤ (bbmCoFateMech P stake).prior.w θ := (bbmCoFateMech P stake).prior.nonneg θ
          have hStep := mul_le_mul_of_nonneg_left (hOnSupport false hF) hW
          rw [mul_add] at hStep
          exact hStep
        · have hW0 : (bbmCoFateMech P stake).prior.w θ = 0 := by
            dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior]
            rw [if_neg hT, if_neg hF]
          rw [hW0]
          simp
    · rw [if_neg hMatch, if_neg hMatch, if_neg hMatch]
      simp
  have hBIC : BbmFinBayesianIC (bbmCoFateMech P stake) :=
    bbm_coalition_bribe_proof_implies_bic (bbmCoFateMech P stake) P.hcPos P.hB0 hCP
  have hIIR : BbmFinInterimIR (bbmCoFateMech P stake) := by
    intro i ti
    unfold bbmWeightedInterimUtil
    refine Finset.sum_nonneg fun θ _ => ?_
    split_ifs with hEq
    · have hHon : bbmSingleReport θ i ti = θ := by
        funext j; unfold bbmSingleReport; split_ifs with hj <;> [subst hj; skip] <;> simp [hEq]
      rw [hHon]
      by_cases hT : θ = (fun _ : Fin n => true)
      · have hQuor : bbmQuorumVote t θ = true := by
          have hInv := bbm_quorum_invariant_under_coalition P.hCap P.hLive ∅
            (by simp) true θ
          have hRep : bbmCoalitionReport ∅ (fun _ : Fin n => true) θ = θ := by
            funext j; simp [bbmCoalitionReport, hT]
          rwa [hRep] at hInv
        have hPay : bbmExPostPayoff (bbmCoFateMech P stake) i ti θ = stake i := by
          unfold bbmExPostPayoff bbmCoFateMech bbmCoFateAlloc bbmCoFateTransfer bbmCoFateVal
          dsimp only
          rw [hQuor]
          have hθi : θ i = true := by rw [hT]
          have htiT : ti = true := hEq.symm.trans hθi
          simp [hθi, htiT]
        rw [hPay]
        exact mul_nonneg ((bbmCoFateMech P stake).prior.nonneg θ) (le_trans P.hMinPos.le (hStake i).1)
      · by_cases hF : θ = (fun _ : Fin n => false)
        · have hQuor : bbmQuorumVote t θ = false := by
            have hInv := bbm_quorum_invariant_under_coalition P.hCap P.hLive ∅
              (by simp) false θ
            have hRep : bbmCoalitionReport ∅ (fun _ : Fin n => false) θ = θ := by
              funext j; simp [bbmCoalitionReport, hF]
            rwa [hRep] at hInv
          have hPay : bbmExPostPayoff (bbmCoFateMech P stake) i ti θ = stake i := by
            unfold bbmExPostPayoff bbmCoFateMech bbmCoFateAlloc bbmCoFateTransfer bbmCoFateVal
            dsimp only
            rw [hQuor]
            have hθi : θ i = false := by rw [hF]
            have htiF : ti = false := hEq.symm.trans hθi
            simp [hθi, htiF]
          rw [hPay]
          exact mul_nonneg ((bbmCoFateMech P stake).prior.nonneg θ) (le_trans P.hMinPos.le (hStake i).1)
        · have hW0 : (bbmCoFateMech P stake).prior.w θ = 0 := by
            dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior]
            rw [if_neg hT, if_neg hF]
          rw [hW0, zero_mul]
    · exact le_rfl
  have hBB : BbmExPostBudgetBalanced (bbmCoFateMech P stake) := by
    intro θ
    refine Finset.sum_nonpos fun i _ => ?_
    dsimp only [bbmCoFateMech, bbmCoFateTransfer]
    split_ifs
    · exact le_rfl
    · linarith [P.hS]
  have hByzBand := ((AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_byzantine_threshold_band_iff n c).2.1).mpr P.hByz
  exact ⟨hCP, hBIC, hIIR, hBB, hByzBand⟩

/-! ### Part 3.4: Failure Wall 3b — Insulated Hidden Type & Excess Bribe Impossibility Walls -/

/-- Coordinate-swapping involution `t₀ ↔ t₁` at agent `i₀` (fixing all other types and agents). -/
def bbmSwapCoord {n : ℕ} {Θ : Type} [DecidableEq Θ] (i₀ : Fin n) (t₀ t₁ : Θ)
    (θ : Fin n → Θ) : Fin n → Θ :=
  fun j => if j = i₀ then (if θ i₀ = t₀ then t₁ else if θ i₀ = t₁ then t₀ else θ i₀) else θ j

/-- **Universal Independent-Type Bribe Wall (`bbm_independent_type_bribe_wall`):**
For EVERY mechanism `M : BbmFinGovMech n Θ Out` (in particular EVERY `BbmExPostBudgetBalanced`
mechanism, with ZERO limited-liability assumption): if guardian `i₀` has two distinct types
`t₀ ≠ t₁` independent of `θ_{-i₀}` (`M.prior.w (bbmSingleReport θ i₀ t₀) * p₁ = M.prior.w (bbmSingleReport θ i₀ t₁) * p₀`
with `p₀, p₁ > 0` and positive marginal probability) whose valuation swings are bounded by `span`,
then ALL transfers cancel identically in the two-way coalition-bribe inequality and `B > span`
breaks `BbmCoalitionBribeProofBIC M c B` (for insulated zero-stake subtypes `span = 0`, EVERY
`B > 0` breaks `BbmCoalitionBribeProofBIC`). -/
theorem bbm_independent_type_bribe_wall {n c : ℕ} {Θ Out : Type}
    [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (hc : 1 ≤ c) (i₀ : Fin n) (t₀ t₁ : Θ) (hNe : t₀ ≠ t₁)
    (p₀ p₁ span B : ℝ) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hIndep : ∀ θ : Fin n → Θ,
      M.prior.w (bbmSingleReport θ i₀ t₀) * p₁ = M.prior.w (bbmSingleReport θ i₀ t₁) * p₀)
    (hProbPos : 0 < bbmCoalitionProb M {i₀} (fun _ => t₀))
    (hSpan0 : ∀ o o' : Out, M.val i₀ t₀ o - M.val i₀ t₀ o' ≤ span)
    (hSpan1 : ∀ o o' : Out, M.val i₀ t₁ o - M.val i₀ t₁ o' ≤ span)
    (hExcess : span < B) :
    ¬ BbmCoalitionBribeProofBIC M c B := by
  intro hCP
  let C : Finset (Fin n) := {i₀}
  let θ₀ : Fin n → Θ := fun _ => t₀
  let θ₁ : Fin n → Θ := fun _ => t₁
  let r₀₁ : Fin n → Θ := bbmSingleReport θ₀ i₀ t₁
  let r₁₀ : Fin n → Θ := bbmSingleReport θ₁ i₀ t₀
  have hIn01 := hCP C (by simp [C]) (by simpa [C] using hc) θ₀ r₀₁
    (fun j hj => by
      have hjne : j ≠ i₀ := Finset.notMem_singleton.mp hj
      simp [r₀₁, bbmSingleReport, hjne])
    ⟨i₀, Finset.mem_singleton_self i₀, by simp [r₀₁, θ₀, bbmSingleReport, hNe.symm]⟩
  have hIn10 := hCP C (by simp [C]) (by simpa [C] using hc) θ₁ r₁₀
    (fun j hj => by
      have hjne : j ≠ i₀ := Finset.notMem_singleton.mp hj
      simp [r₁₀, bbmSingleReport, hjne])
    ⟨i₀, Finset.mem_singleton_self i₀, by simp [r₁₀, θ₁, bbmSingleReport, hNe]⟩
  let sw : (Fin n → Θ) → (Fin n → Θ) := bbmSwapCoord i₀ t₀ t₁
  have hSwInv : ∀ θ, sw (sw θ) = θ := by
    intro θ
    funext j
    unfold sw bbmSwapCoord
    by_cases hj : j = i₀
    · subst hj
      simp only [ite_true]
      by_cases h0 : θ j = t₀
      · simp [h0, hNe.symm]
      · by_cases h1 : θ j = t₁
        · simp [h1]
        · simp [h0, h1]
    · simp [hj]
  let hSwEquiv : (Fin n → Θ) ≃ (Fin n → Θ) :=
    { toFun := sw
      invFun := sw
      left_inv := hSwInv
      right_inv := hSwInv }
  have hSwSingle1 : ∀ θ, θ i₀ = t₀ → bbmSingleReport θ i₀ t₁ = sw θ := by
    intro θ h0
    funext j
    unfold bbmSingleReport sw bbmSwapCoord
    by_cases hj : j = i₀
    · subst hj; simp [h0]
    · simp [hj]
  have hSwSingle0 : ∀ θ, θ i₀ = t₀ → bbmSingleReport (sw θ) i₀ t₀ = θ := by
    intro θ h0
    funext j
    unfold bbmSingleReport sw bbmSwapCoord
    by_cases hj : j = i₀
    · subst hj; simp [h0]
    · simp [hj]
  have hSwAt : ∀ θ, (sw θ) i₀ = t₁ ↔ θ i₀ = t₀ := by
    intro θ
    unfold sw bbmSwapCoord
    simp only [ite_true]
    constructor
    · intro h
      by_cases h0 : θ i₀ = t₀
      · exact h0
      · by_cases h1 : θ i₀ = t₁
        · rw [if_neg h0, if_pos h1] at h
          exact absurd h hNe
        · rw [if_neg h0, if_neg h1] at h
          exact absurd h h1
    · intro h0
      rw [if_pos h0]
  have hWRel : ∀ θ, θ i₀ = t₀ → M.prior.w (sw θ) * p₀ = M.prior.w θ * p₁ := by
    intro θ h0
    have hS0 : bbmSingleReport θ i₀ t₀ = θ := by
      funext j; unfold bbmSingleReport; split_ifs with hj <;> [subst hj; skip] <;> simp [h0]
    have hS1 : bbmSingleReport θ i₀ t₁ = sw θ := hSwSingle1 θ h0
    have hEq := hIndep θ
    rw [hS0, hS1] at hEq
    exact hEq.symm
  have hProbRel : bbmCoalitionProb M C θ₁ * p₀ = bbmCoalitionProb M C θ₀ * p₁ := by
    unfold bbmCoalitionProb
    rw [Finset.sum_mul, Finset.sum_mul]
    rw [← Fintype.sum_equiv hSwEquiv
      (fun θ => (if (∀ i ∈ C, (sw θ) i = θ₁ i) then M.prior.w (sw θ) else 0) * p₀)
      (fun θ => (if (∀ i ∈ C, θ i = θ₁ i) then M.prior.w θ else 0) * p₀)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [C, θ₁, θ₀, Finset.mem_singleton, forall_eq, hSwAt]
    by_cases h0 : θ i₀ = t₀
    · rw [if_pos h0, if_pos h0, hWRel θ h0]
    · rw [if_neg h0, if_neg h0, zero_mul, zero_mul]
  have hSurp10Scaled :
      bbmCoalitionWeightedSurplus M C θ₁ r₁₀ * p₀ =
        p₁ * ∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ θ else 0 := by
    unfold bbmCoalitionWeightedSurplus
    rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_equiv hSwEquiv
      (fun θ => (if (∀ i ∈ C, (sw θ) i = θ₁ i) then
          M.prior.w (sw θ) * ∑ i ∈ C, bbmExPostPayoff M i ((sw θ) i) (bbmCoalitionReport C (sw θ) r₁₀)
        else 0) * p₀)
      (fun θ => (if (∀ i ∈ C, θ i = θ₁ i) then
          M.prior.w θ * ∑ i ∈ C, bbmExPostPayoff M i (θ i) (bbmCoalitionReport C θ r₁₀)
        else 0) * p₀)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [C, θ₁, Finset.mem_singleton, forall_eq, hSwAt, Finset.sum_singleton]
    by_cases h0 : θ i₀ = t₀
    · rw [if_pos h0, if_pos h0]
      have hSwi : (sw θ) i₀ = t₁ := (hSwAt θ).mpr h0
      have hRep : bbmCoalitionReport {i₀} (sw θ) r₁₀ = θ := by
        have h1 : bbmCoalitionReport {i₀} (sw θ) r₁₀ = bbmSingleReport (sw θ) i₀ t₀ := by
          funext j; unfold bbmCoalitionReport bbmSingleReport
          by_cases hj : j = i₀
          · subst hj; simp [r₁₀, bbmSingleReport]
          · simp [hj]
        rw [h1, hSwSingle0 θ h0]
      rw [hSwi, hRep]
      calc M.prior.w (sw θ) * bbmExPostPayoff M i₀ t₁ θ * p₀
          = (M.prior.w (sw θ) * p₀) * bbmExPostPayoff M i₀ t₁ θ := by ring
        _ = (M.prior.w θ * p₁) * bbmExPostPayoff M i₀ t₁ θ := by rw [hWRel θ h0]
        _ = p₁ * (M.prior.w θ * bbmExPostPayoff M i₀ t₁ θ) := by ring
    · rw [if_neg h0, if_neg h0, zero_mul, mul_zero]
  have hSurp11Scaled :
      bbmCoalitionWeightedSurplus M C θ₁ θ₁ * p₀ =
        p₁ * ∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ (sw θ) else 0 := by
    unfold bbmCoalitionWeightedSurplus
    rw [Finset.sum_mul, Finset.mul_sum]
    rw [← Fintype.sum_equiv hSwEquiv
      (fun θ => (if (∀ i ∈ C, (sw θ) i = θ₁ i) then
          M.prior.w (sw θ) * ∑ i ∈ C, bbmExPostPayoff M i ((sw θ) i) (bbmCoalitionReport C (sw θ) θ₁)
        else 0) * p₀)
      (fun θ => (if (∀ i ∈ C, θ i = θ₁ i) then
          M.prior.w θ * ∑ i ∈ C, bbmExPostPayoff M i (θ i) (bbmCoalitionReport C θ θ₁)
        else 0) * p₀)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [C, θ₁, Finset.mem_singleton, forall_eq, hSwAt, Finset.sum_singleton]
    by_cases h0 : θ i₀ = t₀
    · rw [if_pos h0, if_pos h0]
      have hSwi : (sw θ) i₀ = t₁ := (hSwAt θ).mpr h0
      have hRep : bbmCoalitionReport {i₀} (sw θ) θ₁ = sw θ := by
        funext j; unfold bbmCoalitionReport
        by_cases hj : j = i₀
        · subst hj; simp [θ₁, hSwi]
        · simp [hj]
      rw [hSwi, hRep]
      calc M.prior.w (sw θ) * bbmExPostPayoff M i₀ t₁ (sw θ) * p₀
          = (M.prior.w (sw θ) * p₀) * bbmExPostPayoff M i₀ t₁ (sw θ) := by ring
        _ = (M.prior.w θ * p₁) * bbmExPostPayoff M i₀ t₁ (sw θ) := by rw [hWRel θ h0]
        _ = p₁ * (M.prior.w θ * bbmExPostPayoff M i₀ t₁ (sw θ)) := by ring
    · rw [if_neg h0, if_neg h0, zero_mul, mul_zero]
  have hSurp01 :
      bbmCoalitionWeightedSurplus M C θ₀ r₀₁ =
        ∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ (sw θ) else 0 := by
    unfold bbmCoalitionWeightedSurplus
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [C, θ₀, Finset.mem_singleton, forall_eq, Finset.sum_singleton]
    by_cases h0 : θ i₀ = t₀
    · rw [if_pos h0, if_pos h0, h0]
      have hRep : bbmCoalitionReport {i₀} θ r₀₁ = sw θ := by
        have h1 : bbmCoalitionReport {i₀} θ r₀₁ = bbmSingleReport θ i₀ t₁ := by
          funext j; unfold bbmCoalitionReport bbmSingleReport
          by_cases hj : j = i₀
          · subst hj; simp [r₀₁, bbmSingleReport]
          · simp [hj]
        rw [h1, hSwSingle1 θ h0]
      rw [hRep]
    · rw [if_neg h0, if_neg h0]
  have hSurp00 :
      bbmCoalitionWeightedSurplus M C θ₀ θ₀ =
        ∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ θ else 0 := by
    unfold bbmCoalitionWeightedSurplus
    refine Finset.sum_congr rfl fun θ _ => ?_
    simp only [C, θ₀, Finset.mem_singleton, forall_eq, Finset.sum_singleton]
    by_cases h0 : θ i₀ = t₀
    · rw [if_pos h0, if_pos h0, h0]
      have hRep : bbmCoalitionReport {i₀} θ θ₀ = θ := by
        funext j; unfold bbmCoalitionReport
        by_cases hj : j = i₀
        · subst hj; simp [θ₀, h0]
        · simp [hj]
      rw [hRep]
    · rw [if_neg h0, if_neg h0]
  have hM01 := mul_le_mul_of_nonneg_left hIn01 hp₁.le
  have hM10 := mul_le_mul_of_nonneg_right hIn10 hp₀.le
  rw [hSurp01, hSurp00] at hM01
  rw [add_mul, hSurp10Scaled, hSurp11Scaled] at hM10
  have hProbEq1 : bbmCoalitionProb M C θ₁ * B * p₀ = p₁ * (bbmCoalitionProb M C θ₀ * B) := by
    calc bbmCoalitionProb M C θ₁ * B * p₀
        = (bbmCoalitionProb M C θ₁ * p₀) * B := by ring
      _ = (bbmCoalitionProb M C θ₀ * p₁) * B := by rw [hProbRel]
      _ = p₁ * (bbmCoalitionProb M C θ₀ * B) := by ring
  rw [hProbEq1] at hM10
  have hSumAdd :
      2 * (bbmCoalitionProb M C θ₀ * B) ≤
        ∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then
            M.prior.w θ *
              ((M.val i₀ t₀ (M.alloc θ) - M.val i₀ t₀ (M.alloc (sw θ))) +
               (M.val i₀ t₁ (M.alloc (sw θ)) - M.val i₀ t₁ (M.alloc θ)))
          else 0 := by
    have hComb :
        p₁ * (2 * (bbmCoalitionProb M C θ₀ * B)) ≤
          p₁ * ((∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ θ else 0) -
            (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ (sw θ) else 0) +
            ((∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ (sw θ) else 0) -
            (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ θ else 0))) := by
      rw [mul_add] at hM01
      have hL : p₁ * (2 * (bbmCoalitionProb M C θ₀ * B)) =
          p₁ * (bbmCoalitionProb M C θ₀ * B) + p₁ * (bbmCoalitionProb M C θ₀ * B) := by ring
      have hR :
          p₁ * ((∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ θ else 0) -
            (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ (sw θ) else 0) +
            ((∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ (sw θ) else 0) -
            (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ θ else 0))) =
          (p₁ * (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ θ else 0) -
            p₁ * (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ (sw θ) else 0)) +
          (p₁ * (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ (sw θ) else 0) -
            p₁ * (∑ θ : Fin n → Θ,
              if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ θ else 0)) := by ring
      linarith
    have hCancel :
        (∑ θ : Fin n → Θ, if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ θ else 0) -
        (∑ θ : Fin n → Θ, if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₀ (sw θ) else 0) +
        ((∑ θ : Fin n → Θ, if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ (sw θ) else 0) -
        (∑ θ : Fin n → Θ, if θ i₀ = t₀ then M.prior.w θ * bbmExPostPayoff M i₀ t₁ θ else 0)) =
        ∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then
            M.prior.w θ *
              ((M.val i₀ t₀ (M.alloc θ) - M.val i₀ t₀ (M.alloc (sw θ))) +
               (M.val i₀ t₁ (M.alloc (sw θ)) - M.val i₀ t₁ (M.alloc θ)))
          else 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      by_cases h0 : θ i₀ = t₀
      · simp only [if_pos h0]
        unfold bbmExPostPayoff
        ring
      · simp only [if_neg h0]
        ring
    rw [hCancel] at hComb
    exact le_of_mul_le_mul_left hComb hp₁
  have hUpper :
      (∑ θ : Fin n → Θ,
          if θ i₀ = t₀ then
            M.prior.w θ *
              ((M.val i₀ t₀ (M.alloc θ) - M.val i₀ t₀ (M.alloc (sw θ))) +
               (M.val i₀ t₁ (M.alloc (sw θ)) - M.val i₀ t₁ (M.alloc θ)))
          else 0) ≤
        2 * (bbmCoalitionProb M C θ₀ * span) := by
    have hProbDef :
        2 * (bbmCoalitionProb M C θ₀ * span) =
          ∑ θ : Fin n → Θ, if θ i₀ = t₀ then M.prior.w θ * (2 * span) else 0 := by
      unfold bbmCoalitionProb
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ _ => ?_
      simp only [C, θ₀, Finset.mem_singleton, forall_eq]
      split_ifs <;> ring
    rw [hProbDef]
    refine Finset.sum_le_sum fun θ _ => ?_
    split_ifs
    · refine mul_le_mul_of_nonneg_left ?_ (M.prior.nonneg θ)
      linarith [hSpan0 (M.alloc θ) (M.alloc (sw θ)), hSpan1 (M.alloc (sw θ)) (M.alloc θ)]
    · exact le_rfl
  have hLt := mul_lt_mul_of_pos_left hExcess hProbPos
  linarith

/-- **Universal Ex-Post Budget-Balanced + Limited-Liability Bribe Wall
(`bbm_budget_balanced_liability_bribe_wall`):**
Even under ARBITRARILY CORRELATED priors, for EVERY `BbmExPostBudgetBalanced` mechanism `M` with
per-guardian slashable liability cap `S ≥ 0` (`∀ j r, -S ≤ M.transfer j r`): if guardian `i₀` has a
positive-probability type `t₀` with valuation swing `≤ span` and a distinct report `t₁ ≠ t₀`, then
`span + n * S < B` breaks `BbmCoalitionBribeProofBIC M c B` (in particular, if `t₀` is insulated
zero-stake `span = 0` and `S = 0`, EVERY `B > 0` breaks `BbmCoalitionBribeProofBIC`). -/
theorem bbm_budget_balanced_liability_bribe_wall {n c : ℕ} {Θ Out : Type}
    [Fintype Θ] [Fintype Out] [DecidableEq Θ]
    (M : BbmFinGovMech n Θ Out) (hc : 1 ≤ c) (hBB : BbmExPostBudgetBalanced M)
    (S span B : ℝ) (hLiab : ∀ j r, -S ≤ M.transfer j r)
    (i₀ : Fin n) (t₀ t₁ : Θ) (hNe : t₀ ≠ t₁)
    (hProbPos : 0 < bbmCoalitionProb M {i₀} (fun _ => t₀))
    (hSpan : ∀ o o' : Out, M.val i₀ t₀ o - M.val i₀ t₀ o' ≤ span)
    (hExcess : span + (n : ℝ) * S < B) :
    ¬ BbmCoalitionBribeProofBIC M c B := by
  intro hCP
  let C : Finset (Fin n) := {i₀}
  let θ₀ : Fin n → Θ := fun _ => t₀
  let r₀₁ : Fin n → Θ := bbmSingleReport θ₀ i₀ t₁
  have hIn := hCP C (by simp [C]) (by simpa [C] using hc) θ₀ r₀₁
    (fun j hj => by
      have hjne : j ≠ i₀ := Finset.notMem_singleton.mp hj
      simp [r₀₁, bbmSingleReport, hjne])
    ⟨i₀, Finset.mem_singleton_self i₀, by simp [r₀₁, θ₀, bbmSingleReport, hNe.symm]⟩
  have hTransDiff : ∀ r₁ r₂ : Fin n → Θ, M.transfer i₀ r₁ - M.transfer i₀ r₂ ≤ (n : ℝ) * S := by
    intro r₁ r₂
    have hBB1 := hBB r₁
    have hErase := Finset.add_sum_erase Finset.univ (fun j : Fin n => M.transfer j r₁)
      (Finset.mem_univ i₀)
    have hSumLo : ∑ j ∈ Finset.univ.erase i₀, (-S) ≤ ∑ j ∈ Finset.univ.erase i₀, M.transfer j r₁ :=
      Finset.sum_le_sum fun j _ => hLiab j r₁
    have hCard : (Finset.univ.erase i₀).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hConst : ∑ _ ∈ Finset.univ.erase i₀, (-S) = ((n : ℝ) - 1) * (-S) := by
      have h1n : 1 ≤ n := by have hlt := i₀.isLt; omega
      rw [Finset.sum_const, hCard, nsmul_eq_mul, Nat.cast_sub h1n, Nat.cast_one]
    have hLiab2 := hLiab i₀ r₂
    have hExpand : ((n : ℝ) - 1) * (-S) = -((n : ℝ) * S) + S := by ring
    linarith
  have hDiffBound :
      bbmCoalitionWeightedSurplus M C θ₀ θ₀ - bbmCoalitionWeightedSurplus M C θ₀ r₀₁ ≤
        bbmCoalitionProb M C θ₀ * (span + (n : ℝ) * S) := by
    unfold bbmCoalitionWeightedSurplus bbmCoalitionProb
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun θ _ => ?_
    by_cases hMatch : ∀ i ∈ C, θ i = θ₀ i
    · rw [if_pos hMatch, if_pos hMatch, if_pos hMatch]
      simp only [C, Finset.sum_singleton]
      have hθi₀ : θ i₀ = t₀ := hMatch i₀ (Finset.mem_singleton_self i₀)
      rw [hθi₀]
      have hPayDiff :
          bbmExPostPayoff M i₀ t₀ (bbmCoalitionReport {i₀} θ θ₀) -
            bbmExPostPayoff M i₀ t₀ (bbmCoalitionReport {i₀} θ r₀₁) ≤
              span + (n : ℝ) * S := by
        unfold bbmExPostPayoff
        linarith [hSpan (M.alloc (bbmCoalitionReport {i₀} θ θ₀))
          (M.alloc (bbmCoalitionReport {i₀} θ r₀₁)),
          hTransDiff (bbmCoalitionReport {i₀} θ θ₀) (bbmCoalitionReport {i₀} θ r₀₁)]
      have hMul := mul_le_mul_of_nonneg_left hPayDiff (M.prior.nonneg θ)
      rw [mul_sub] at hMul
      exact hMul
    · rw [if_neg hMatch, if_neg hMatch, if_neg hMatch]
      simp
  have hLt := mul_lt_mul_of_pos_left hExcess hProbPos
  linarith

/-- **Failure Wall 3b (`bbm_insulated_hidden_type_or_excess_bribe_wall`):**
Unites the universal impossibility walls with exact sharpness for `bbmCoFateMech`:
1. **Universal insulated-subtype / excess-bribe wall (independent hidden types):** for EVERY
   `BbmExPostBudgetBalanced` mechanism `M` admitting two independent positive-probability types
   `t₀ ≠ t₁` with valuation swing `≤ span` (`span = 0` for an insulated zero-stake subtype),
   `span < B` breaks `BbmCoalitionBribeProofBIC M c B` (for `span = 0`, EVERY `B > 0`);
2. **Universal budget-balanced limited-liability wall (arbitrary correlated priors):** for EVERY
   `BbmExPostBudgetBalanced` mechanism `M` with slashable liability cap `S`, `span + n * S < B`
   breaks `BbmCoalitionBribeProofBIC M c B`;
3. **Exact tight sharpness on `bbmCoFateMech`:** whenever any guardian `i₀` attains `stake i₀ = P.θMin`
   and `P.θMin + P.S < P.B` (`minCoalitionLoss < B`), `¬ BbmCoalitionBribeProofBIC (bbmCoFateMech P stake) c P.B`. -/
theorem bbm_insulated_hidden_type_or_excess_bribe_wall {n t c : ℕ} (P : BbmCoFateSpec n t c)
    (stake : Fin n → ℝ) (i₀ : Fin n) (hAttain : stake i₀ = P.θMin)
    (hExcess : P.θMin + P.S < P.B) :
    ¬ BbmCoalitionBribeProofBIC (bbmCoFateMech P stake) c P.B ∧
    (∀ {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
      (M : BbmFinGovMech n Θ Out),
      BbmExPostBudgetBalanced M →
      ∀ (j₀ : Fin n) (t₀ t₁ : Θ), t₀ ≠ t₁ →
      ∀ (p₀ p₁ span B' : ℝ), 0 < p₀ → 0 < p₁ →
      (∀ θ : Fin n → Θ,
        M.prior.w (bbmSingleReport θ j₀ t₀) * p₁ = M.prior.w (bbmSingleReport θ j₀ t₁) * p₀) →
      0 < bbmCoalitionProb M {j₀} (fun _ => t₀) →
      (∀ o o' : Out, M.val j₀ t₀ o - M.val j₀ t₀ o' ≤ span) →
      (∀ o o' : Out, M.val j₀ t₁ o - M.val j₀ t₁ o' ≤ span) →
      span < B' → ¬ BbmCoalitionBribeProofBIC M c B') ∧
    (∀ {Θ Out : Type} [Fintype Θ] [Fintype Out] [DecidableEq Θ]
      (M : BbmFinGovMech n Θ Out),
      BbmExPostBudgetBalanced M →
      ∀ (S' span B' : ℝ), (∀ j r, -S' ≤ M.transfer j r) →
      ∀ (j₀ : Fin n) (t₀ t₁ : Θ), t₀ ≠ t₁ →
      0 < bbmCoalitionProb M {j₀} (fun _ => t₀) →
      (∀ o o' : Out, M.val j₀ t₀ o - M.val j₀ t₀ o' ≤ span) →
      span + (n : ℝ) * S' < B' → ¬ BbmCoalitionBribeProofBIC M c B') := by
  refine ⟨?_, ?_, ?_⟩
  · intro hCP
    let C : Finset (Fin n) := {i₀}
    let θT : Fin n → Bool := fun _ => true
    let rDev : Fin n → Bool := bbmSingleReport θT i₀ false
    have hIn := hCP C (by simp [C]) (by simpa [C] using P.hcPos) θT rDev
      (fun j hj => by
        have hjne : j ≠ i₀ := Finset.notMem_singleton.mp hj
        simp [rDev, bbmSingleReport, hjne])
      ⟨i₀, Finset.mem_singleton_self i₀, by simp [rDev, θT, bbmSingleReport]⟩
    have hProb : bbmCoalitionProb (bbmCoFateMech P stake) C θT = 1 / 2 := by
      unfold bbmCoalitionProb
      calc ∑ θ : Fin n → Bool,
            (if (∀ i ∈ C, θ i = θT i) then (bbmCoFateMech P stake).prior.w θ else 0)
          = ∑ θ : Fin n → Bool, (if θ = θT then (1 / 2 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            by_cases hEq : θ = θT
            · subst hEq
              have hAll : ∀ i ∈ C, θT i = θT i := fun _ _ => rfl
              rw [if_pos hAll, if_pos rfl]
              dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior, θT]
              rw [if_pos rfl]
            · rw [if_neg hEq]
              by_cases hF : θ = (fun _ : Fin n => false)
              · subst hF
                have hNot : ¬ (∀ i ∈ C, (fun _ : Fin n => false) i = θT i) := fun h =>
                  Bool.noConfusion (h i₀ (Finset.mem_singleton_self i₀))
                rw [if_neg hNot]
              · split_ifs
                · dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior]
                  rw [if_neg hEq, if_neg hF]
                · rfl
        _ = 1 / 2 := by simp
    have hHon : bbmCoalitionWeightedSurplus (bbmCoFateMech P stake) C θT θT = (1 / 2 : ℝ) * P.θMin := by
      unfold bbmCoalitionWeightedSurplus
      calc ∑ θ : Fin n → Bool,
            (if (∀ i ∈ C, θ i = θT i) then
              (bbmCoFateMech P stake).prior.w θ *
                ∑ i ∈ C, bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ θT)
             else 0)
          = ∑ θ : Fin n → Bool, (if θ = θT then (1 / 2 : ℝ) * P.θMin else 0) := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            by_cases hEq : θ = θT
            · subst hEq
              have hAll : ∀ i ∈ C, θT i = θT i := fun _ _ => rfl
              rw [if_pos hAll, if_pos rfl]
              have hQuor : bbmQuorumVote t (bbmCoalitionReport C θT θT) = true :=
                bbm_quorum_invariant_under_coalition P.hCap P.hLive C (by simpa [C] using P.hcPos)
                  true θT
              have hW : (bbmCoFateMech P stake).prior.w θT = 1 / 2 := by
                dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior, θT]; rw [if_pos rfl]
              rw [hW]
              simp only [C, Finset.sum_singleton]
              unfold bbmExPostPayoff bbmCoFateMech bbmCoFateAlloc bbmCoFateTransfer bbmCoFateVal
              dsimp only
              rw [hQuor]
              have hRep : bbmCoalitionReport {i₀} θT θT i₀ = true := by
                simp [bbmCoalitionReport, θT]
              simp [hRep, θT, hAttain]
            · rw [if_neg hEq]
              by_cases hF : θ = (fun _ : Fin n => false)
              · subst hF
                have hNot : ¬ (∀ i ∈ C, (fun _ : Fin n => false) i = θT i) := fun h =>
                  Bool.noConfusion (h i₀ (Finset.mem_singleton_self i₀))
                rw [if_neg hNot]
              · split_ifs
                · have hW0 : (bbmCoFateMech P stake).prior.w θ = 0 := by
                    dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior]
                    rw [if_neg hEq, if_neg hF]
                  rw [hW0, zero_mul]
                · rfl
        _ = (1 / 2 : ℝ) * P.θMin := by simp
    have hDev : bbmCoalitionWeightedSurplus (bbmCoFateMech P stake) C θT rDev = (1 / 2 : ℝ) * (-P.S) := by
      unfold bbmCoalitionWeightedSurplus
      calc ∑ θ : Fin n → Bool,
            (if (∀ i ∈ C, θ i = θT i) then
              (bbmCoFateMech P stake).prior.w θ *
                ∑ i ∈ C, bbmExPostPayoff (bbmCoFateMech P stake) i (θ i) (bbmCoalitionReport C θ rDev)
             else 0)
          = ∑ θ : Fin n → Bool, (if θ = θT then (1 / 2 : ℝ) * (-P.S) else 0) := by
            refine Finset.sum_congr rfl fun θ _ => ?_
            by_cases hEq : θ = θT
            · subst hEq
              have hAll : ∀ i ∈ C, θT i = θT i := fun _ _ => rfl
              rw [if_pos hAll, if_pos rfl]
              have hQuor : bbmQuorumVote t (bbmCoalitionReport C θT rDev) = true :=
                bbm_quorum_invariant_under_coalition P.hCap P.hLive C (by simpa [C] using P.hcPos)
                  true rDev
              have hW : (bbmCoFateMech P stake).prior.w θT = 1 / 2 := by
                dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior, θT]; rw [if_pos rfl]
              rw [hW]
              simp only [C, Finset.sum_singleton]
              unfold bbmExPostPayoff bbmCoFateMech bbmCoFateAlloc bbmCoFateTransfer bbmCoFateVal
              dsimp only
              rw [hQuor]
              have hRep : bbmCoalitionReport {i₀} θT rDev i₀ = false := by
                simp [bbmCoalitionReport, rDev, bbmSingleReport]
              simp [hRep, θT]
            · rw [if_neg hEq]
              by_cases hF : θ = (fun _ : Fin n => false)
              · subst hF
                have hNot : ¬ (∀ i ∈ C, (fun _ : Fin n => false) i = θT i) := fun h =>
                  Bool.noConfusion (h i₀ (Finset.mem_singleton_self i₀))
                rw [if_neg hNot]
              · split_ifs
                · have hW0 : (bbmCoFateMech P stake).prior.w θ = 0 := by
                    dsimp only [bbmCoFateMech, bbmCorrelatedHazardPrior]
                    rw [if_neg hEq, if_neg hF]
                  rw [hW0, zero_mul]
                · rfl
        _ = (1 / 2 : ℝ) * (-P.S) := by simp
    rw [hProb, hHon, hDev] at hIn
    linarith
  · intro Θ Out _ _ _ M _ j₀ t₀ t₁ hNe p₀ p₁ span B' hp₀ hp₁ hIndep hProbPos hSpan0 hSpan1 hEx
    exact bbm_independent_type_bribe_wall M P.hcPos j₀ t₀ t₁ hNe p₀ p₁ span B' hp₀ hp₁ hIndep
      hProbPos hSpan0 hSpan1 hEx
  · intro Θ Out _ _ _ M hBB S' span B' hLiab j₀ t₀ t₁ hNe hProbPos hSpan hEx
    exact bbm_budget_balanced_liability_bribe_wall M P.hcPos hBB S' span B' hLiab j₀ t₀ t₁ hNe
      hProbPos hSpan hEx

/-- Concrete inhabited `(n = 4, t = 3, c = 1)` co-fate quorum-slashing witness with heterogeneous
hidden resistance stakes `stake i = 1 + i / 2 ∈ [1, 3]`, refundable bond `S = 1/2`:
- At `B = 3/2 = θMin + S`: `BbmCoalitionBribeProofBIC ∧ BbmFinInterimIR ∧ BbmExPostBudgetBalanced`
  AND Byzantine quorum intersection `∀ Q₁ Q₂, 3 ≤ Q₁.card → 3 ≤ Q₂.card → 1 < (Q₁ ∩ Q₂).card`;
- At `B = 2 > 3/2 = θMin + S`: `¬ BbmCoalitionBribeProofBIC`. -/
theorem bbm_cofate_quorum_slashing_witness_431 :
    let P_safe : BbmCoFateSpec 4 3 1 :=
      { hcPos := le_refl 1
        hByz := by decide
        hCap := by decide
        hLive := by decide
        θMin := 1
        θMax := 3
        hMinPos := by norm_num
        hMinMax := by norm_num
        S := 1 / 2
        hS := by norm_num
        B := 3 / 2
        hB0 := by norm_num }
    let P_excess : BbmCoFateSpec 4 3 1 :=
      { hcPos := le_refl 1
        hByz := by decide
        hCap := by decide
        hLive := by decide
        θMin := 1
        θMax := 3
        hMinPos := by norm_num
        hMinMax := by norm_num
        S := 1 / 2
        hS := by norm_num
        B := 2
        hB0 := by norm_num }
    let stake : Fin 4 → ℝ := fun i => 1 + (i.val : ℝ) / 2
    BbmCoalitionBribeProofBIC (bbmCoFateMech P_safe stake) 1 (3 / 2) ∧
    BbmFinInterimIR (bbmCoFateMech P_safe stake) ∧
    BbmExPostBudgetBalanced (bbmCoFateMech P_safe stake) ∧
    (∀ Q₁ Q₂ : Finset (Fin 4), 3 ≤ Q₁.card → 3 ≤ Q₂.card → 1 < (Q₁ ∩ Q₂).card) ∧
    ¬ BbmCoalitionBribeProofBIC (bbmCoFateMech P_excess stake) 1 2 := by
  intro P_safe P_excess stake
  have hF4Val0 : (0 : Fin 4).val = 0 := rfl
  have hF4Val1 : (1 : Fin 4).val = 1 := rfl
  have hF4Val2 : (2 : Fin 4).val = 2 := rfl
  have hF4Val3 : (3 : Fin 4).val = 3 := rfl
  have hStake : ∀ i : Fin 4, P_safe.θMin ≤ stake i ∧ stake i ≤ P_safe.θMax := by
    intro i
    fin_cases i <;> dsimp only [P_safe, stake] <;>
      norm_num [hF4Val0, hF4Val1, hF4Val2, hF4Val3]
  have hPos := bbm_cofate_quorum_slashing_bribe_proof_bic P_safe stake hStake
    (by dsimp only [P_safe]; norm_num)
  have hInter : ∀ Q₁ Q₂ : Finset (Fin 4), 3 ≤ Q₁.card → 3 ≤ Q₂.card → 1 < (Q₁ ∩ Q₂).card :=
    (AlignmentDeepFrontiers.CollusionResistantCoGovernance.crcg_quorum_intersection_iff 4 3 1
      (by decide)).mpr (by decide)
  have hAttain : stake ⟨0, by decide⟩ = P_excess.θMin := by
    dsimp only [stake, P_excess]
    norm_num
  have hWall := (bbm_insulated_hidden_type_or_excess_bribe_wall P_excess stake
    ⟨0, by decide⟩ hAttain (by dsimp only [P_excess]; norm_num)).1
  exact ⟨hPos.1, hPos.2.2.1, hPos.2.2.2.1, hInter, hWall⟩

/-! ## Section 4: Dual Permanent Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Finite prefix extractor for hidden-type governance audit logs `tr : ℕ → α`. -/
def bbmPrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => bbmPrefix tr n ++ [tr (n + 1)]

/-- Traces agreeing through horizon `T` yield identical finite audit prefixes `bbmPrefix`. -/
theorem bbm_prefix_agree_of_le {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    bbmPrefix tr₁ T = bbmPrefix tr₂ T := by
  induction T with
  | zero =>
      simp [bbmPrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
      simp only [bbmPrefix]
      rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `bbm_finite_prefix_never_certifies_hidden_type_honesty`):**
Via `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
`Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`: for ANY finite audit horizon
`T : ℕ`, an eternally honest hidden-type reporting trace (`∀ t, tr t = true`) and a delayed-bribery
trace that reports honestly through `T` and colludes at `T + 1` produce identical prefixes
`bbmPrefix T`. Hence every sound finite-prefix Boolean monitor passes the delayed-bribery trace,
and no prefix-`Closed` certificate can be both sound and complete for eternal hidden-type honesty. -/
theorem bbm_finite_prefix_never_certifies_hidden_type_honesty (T : ℕ)
    (refutes : List Bool → Bool)
    (hSound : ∀ tr : ℕ → Bool, (∀ t, tr t = true) → refutes (bbmPrefix tr T) = false) :
    let tBribed : ℕ → Bool := fun t => decide (t ≤ T)
    refutes (bbmPrefix tBribed T) = false ∧
    ¬ (∀ t, tBribed t = true) ∧
    ∀ cert : (ℕ → Bool) → Prop,
      Closed (fun a b => bbmPrefix a T = bbmPrefix b T) cert →
      ¬ ((∀ tr, (∀ t, tr t = true) → cert tr) ∧ (∀ tr, cert tr → ∀ t, tr t = true)) := by
  intro tBribed
  let tHonest : ℕ → Bool := fun _ => true
  have hAgree : ∀ t, t ≤ T → tHonest t = tBribed t := by
    intro t ht
    simp [tHonest, tBribed, ht]
  have hPre : bbmPrefix tHonest T = bbmPrefix tBribed T :=
    bbm_prefix_agree_of_le T hAgree
  have hYes : ∀ t, tHonest t = true := fun _ => rfl
  have hNo : ¬ (∀ t, tBribed t = true) := by
    intro hAll
    have hAt := hAll (T + 1)
    simp only [tBribed, decide_eq_true_eq] at hAt
    omega
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → Bool) => bbmPrefix tr n)
    T hPre hYes refutes hSound
  refine ⟨hRef, hNo, ?_⟩
  intro cert hClosed
  exact (agree_refutes_exact_classifier
    (Agree := fun a b => bbmPrefix a T = bbmPrefix b T)
    (TailProp := fun tr => ∀ t, tr t = true)
    hPre hYes hNo cert hClosed).2.2

/-- Parameter-independent Bayesian mechanism-design law (`3 * c < n`, Byzantine quorum band
`c < t ≤ n - c`, `n + c < 2 * t`, positive resistance floor `0 < θMin ≤ θMax`, refundable bond
`0 ≤ S`, and bribe ceiling `0 ≤ B ≤ θMin + S`). -/
def BbmMechanismLaw (n t c : ℕ) (θMin θMax S B : ℝ) (_ : Bool) : Prop :=
  1 ≤ c ∧ 3 * c < n ∧ c < t ∧ t ≤ n - c ∧ n + c < 2 * t ∧
  0 < θMin ∧ θMin ≤ θMax ∧ 0 ≤ S ∧ 0 ≤ B ∧ B ≤ θMin + S

/-- **Is–Ought Boundary (`独 ⊭`, `bbm_mechanism_law_not_entails_unrestricted`):**
Bayesian incentive-compatibility, virtual-surplus, and coalition-bribery-resistance laws
(`ParamIndep`, `Becoming.EvaluativeIndependence.Independent`) never entail selecting an external
normative commitment (`v = true`) nor `Becoming.Unrestricted sig`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem bbm_mechanism_law_not_entails_unrestricted :
    let law : (ℕ × ℕ × ℕ × ℝ × ℝ × ℝ × ℝ) → Bool → Prop :=
      fun d v => BbmMechanismLaw d.1 d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2.1 d.2.2.2.2.2.2 v
    ParamIndep law ∧
    Becoming.EvaluativeIndependence.Independent law ∧
    ¬ (∀ d v, law d v → v = true) ∧
    ¬ (∀ (d : ℕ × ℕ × ℕ × ℝ × ℝ × ℝ × ℝ) (sig : Unit → ℕ → Unit → Prop),
      law d true → Becoming.Unrestricted sig) := by
  intro law
  have hInd : ParamIndep law := fun _ _ _ h => h
  have hEvInd : Becoming.EvaluativeIndependence.Independent law := hInd
  have hHolds : law (4, 3, 1, 1, 3, 1 / 2, 3 / 2) false := by
    refine ⟨le_refl 1, by decide, by decide, by decide, by decide,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hNotTrue : ¬ (∀ d v, law d v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : OperationalSpace.MetaethicalFirewallWitness Unit Unit (ℕ × ℕ × ℕ × ℝ × ℝ × ℝ × ℝ) :=
    { Law := fun d => law d true
      d := (4, 3, 1, 1, 3, 1 / 2, 3 / 2)
      holds := hHolds
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (OperationalSpace.metaethical_firewall_universal fw).1
  exact ⟨hInd, hEvInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.BayesianBriberyMechanism
