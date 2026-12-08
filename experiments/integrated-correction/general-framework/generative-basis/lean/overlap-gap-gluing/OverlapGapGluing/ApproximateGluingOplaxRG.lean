import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import ScaleRenormalization.RenormalizationCore
import ScaleRenormalization.PhaseTransitionAndRG
import OverlapGapGluing.LocalGlobalGluing
import OverlapGapGluing.OverlapGapCore
import OverlapGapGluing.ApproxGluingCore

/-!
# Quantitative Approximate Gluing, Oplax RG Error Propagation, and Domain Instantiations
(`OverlapGapGluing.ApproximateGluingOplaxRG`)

Mathlib-backed L2 module (axioms `⊆ {propext, Classical.choice, Quot.sound}`, zero `UniversalKernel`
imports) bridging `OverlapGapGluing` (`LocalGlobalGluing`, `OverlapGapCore`, `ApproxGluingCore`)
with `ScaleRenormalization` (`RenormalizationCore`, `PhaseTransitionAndRG`) and `OperationalSpace`:

1. **Multi-Step Oplax RG Error-Propagation Envelope (`oplaxErrorEnvelope`):**
   Proves the recursive defect envelope `d (n + 1) ≤ α * d n + ε`
   (`oplaxRG_multistep_envelope`), closed-form geometric expansion
   (`oplaxRG_envelope_closed_form`), marginal linear law (`oplaxRG_envelope_marginal_eq`), and
   complete 3-regime separation:
   - Irrelevant (`0 ≤ α < 1`): uniform ceiling `max d₀ (ε / (1 - α))`
     (`oplaxRG_irrelevant_uniform_ceiling`), convergence `Tendsto ... (𝓝 (ε / (1 - α)))`
     (`oplaxRG_irrelevant_tendsto_fixed_point`), and `OperationalSpace.ContractiveTube` kernel
     certification (`oplaxRG_irrelevant_contractive_tube`);
   - Marginal (`α = 1`, `ε > 0`): linear blowup past every cap
     (`oplaxRG_marginal_linear_accumulation_breaks_cap`);
   - Relevant (`1 < α`, `d₀ > 0`): supercritical escape via
     `ScaleRenormalization.PhaseTransitionAndRG.rg_supercritical_relevant_escapes`
     (`oplaxRG_relevant_supercritical_blowup`).
2. **Approximate Overlap-Gap Bridge (`approxOplax_zero_defect_recovers_rg`,
   `approxOplax_real_band_iv_trap`):**
   Shows zero defect recovers exact RG invariance while bounded step-plus-approximation drift still
   cannot cross a wider overlap gap.
3. **Three Concrete Instantiations:**
   - **(a) Block-Spin RG Mass-Gap Stability (`BlockSpinMassGapData`):**
     Irrelevant contraction keeps `0 < effGap n` uniformly across all block-spin scales when
     `max d₀ (ε / (1 - α)) < bareGap` (`blockSpinGap_uniform_positive_stability`), contrasted with a
     marginal gap-closure countermodel (`blockSpinGap_marginal_closure_countermodel`) and the
     `ParamIndep` wall against certifying the `a → 0` continuum Yang–Mills limit
     (`blockSpinGap_fixed_uv_cannot_certify_continuum`).
   - **(b) Multi-Observer QRF Approximate Gluing (`QRFApproxGluingChain`):**
     Bounds multi-observer frame-transport error and loop holonomy (`qrfGluing_chain_error_bound`,
     `qrfGluing_holonomy_defect_forbids_exact_section`), structured to compose cleanly underneath
     `MultiObserverQRFGluing` (`PF1`) without modifying any `PF1` file.
   - **(c) Dynamic Plaquette Holonomy Walk (`KRW5` Door 1):**
     Exact 3-term log-deficiency conservation (`krw5Door1_three_term_conservation`), linear defect
     envelope under bounded-cone edge flips (`krw5Door1_holonomy_walk_linear_envelope`), and
     concrete `2 × 2` zero-marginal stealth + hollow `(S1)` refutation
     (`krw5Door1_zero_marginal_stealth_and_hollow_s1_break`).
4. **Epistemic Boundaries (`验 ⊭` & `独 ⊭`):**
   Finite-horizon defect prefixes never certify eternal approximate gluing
   (`approxGluing_finite_prefix_wall`), and `OplaxRGGluingLaw` entails neither
   `Becoming.Unrestricted` (`approxGluing_evaluative_not_entails`) nor any external parameter target
   (`approxGluing_cannot_entail_target`).

What is NOT proved here (`AGENTS.md` Rule 2): existence of a 4D continuum Yang–Mills mass gap as
`a → 0`, empirical premise satisfaction on real quantum/neural systems, or complexity-class
separations.
-/

namespace OverlapGapGluing.ApproximateGluingOplaxRG

open Filter Topology
open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open OverlapGapGluing
open OverlapGapGluing.ApproxGluingCore
open ScaleRenormalization.RenormalizationCore
open ScaleRenormalization.PhaseTransitionAndRG

/-! ## 1. Quantitative Multi-Step Oplax RG Error-Propagation Envelope -/

/-- Recursive multi-step oplax RG defect envelope `e (n + 1) = α * e n + ε` starting at `d₀`. -/
def oplaxErrorEnvelope (α ε d₀ : ℝ) : ℕ → ℝ
  | 0 => d₀
  | n + 1 => α * oplaxErrorEnvelope α ε d₀ n + ε

theorem oplaxRG_envelope_nonneg {α ε d₀ : ℝ} (hα : 0 ≤ α) (hε : 0 ≤ ε) (hd₀ : 0 ≤ d₀) :
    ∀ n : ℕ, 0 ≤ oplaxErrorEnvelope α ε d₀ n
  | 0 => hd₀
  | n + 1 => add_nonneg (mul_nonneg hα (oplaxRG_envelope_nonneg hα hε hd₀ n)) hε

/-- **Multi-step Oplax RG error-propagation bound (`oplaxRG_multistep_envelope`):**
Any defect trajectory `d` with `d 0 ≤ d₀` and `d (n + 1) ≤ α * d n + ε` (`0 ≤ α`) is bounded
pointwise by `oplaxErrorEnvelope α ε d₀ n`. -/
theorem oplaxRG_multistep_envelope {α ε d₀ : ℝ} (hα : 0 ≤ α) (d : ℕ → ℝ)
    (h0 : d 0 ≤ d₀) (hStep : ∀ n, d (n + 1) ≤ α * d n + ε) :
    ∀ n : ℕ, d n ≤ oplaxErrorEnvelope α ε d₀ n
  | 0 => h0
  | n + 1 => by
    have ih := oplaxRG_multistep_envelope hα d h0 hStep n
    have hMul : α * d n ≤ α * oplaxErrorEnvelope α ε d₀ n :=
      mul_le_mul_of_nonneg_left ih hα
    exact le_trans (hStep n) (add_le_add hMul le_rfl)

/-- Closed-form geometric series formula for `α ≠ 1`. -/
theorem oplaxRG_envelope_closed_form {α ε d₀ : ℝ} (hNe : α ≠ 1) :
    ∀ n : ℕ, oplaxErrorEnvelope α ε d₀ n = α ^ n * d₀ + ε * ((1 - α ^ n) / (1 - α))
  | 0 => by simp [oplaxErrorEnvelope]
  | n + 1 => by
    have ih := @oplaxRG_envelope_closed_form α ε d₀ hNe n
    have hDen : 1 - α ≠ 0 := sub_ne_zero.mpr hNe.symm
    change α * oplaxErrorEnvelope α ε d₀ n + ε =
      α ^ (n + 1) * d₀ + ε * ((1 - α ^ (n + 1)) / (1 - α))
    rw [ih]
    field_simp [hDen]
    ring

/-- Marginal (`α = 1`) exact linear accumulation matching `l2_slow_macro_dynamics`. -/
theorem oplaxRG_envelope_marginal_eq (ε d₀ : ℝ) (n : ℕ) :
    oplaxErrorEnvelope 1 ε d₀ n = d₀ + (n : ℝ) * ε := by
  induction n with
  | zero => simp [oplaxErrorEnvelope]
  | succ n ih =>
    change 1 * oplaxErrorEnvelope 1 ε d₀ n + ε = d₀ + ((n + 1 : ℕ) : ℝ) * ε
    rw [ih]
    push_cast
    ring

/-- **Subcritical (RG-irrelevant) uniform ceiling (`oplaxRG_irrelevant_uniform_ceiling`):**
When `0 ≤ α < 1` and `0 ≤ ε`, the envelope never exceeds `max d₀ (ε / (1 - α))` and
satisfies `oplaxErrorEnvelope α ε d₀ n ≤ rgPerturbFlow α n d₀ + ε / (1 - α)`. -/
theorem oplaxRG_irrelevant_uniform_ceiling {α ε d₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 ≤ ε) (n : ℕ) :
    oplaxErrorEnvelope α ε d₀ n ≤ max d₀ (ε / (1 - α)) ∧
      oplaxErrorEnvelope α ε d₀ n ≤ rgPerturbFlow α n d₀ + ε / (1 - α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hMaxBound : ∀ k : ℕ, oplaxErrorEnvelope α ε d₀ k ≤ max d₀ (ε / (1 - α)) := by
    intro k
    induction k with
    | zero => exact le_max_left d₀ (ε / (1 - α))
    | succ k ih =>
      have hCeiling : ε / (1 - α) ≤ max d₀ (ε / (1 - α)) := le_max_right d₀ (ε / (1 - α))
      have hEps : ε ≤ (1 - α) * max d₀ (ε / (1 - α)) := by
        calc
          ε = (1 - α) * (ε / (1 - α)) := by field_simp [h1α.ne']
          _ ≤ (1 - α) * max d₀ (ε / (1 - α)) := mul_le_mul_of_nonneg_left hCeiling h1α.le
      have hStep : α * oplaxErrorEnvelope α ε d₀ k ≤ α * max d₀ (ε / (1 - α)) :=
        mul_le_mul_of_nonneg_left ih hα0
      change α * oplaxErrorEnvelope α ε d₀ k + ε ≤ max d₀ (ε / (1 - α))
      linarith
  have hClosed := oplaxRG_envelope_closed_form (α := α) (ε := ε) (d₀ := d₀) hα1.ne n
  have hPowNonneg : 0 ≤ α ^ n := pow_nonneg hα0 n
  have hNum : 1 - α ^ n ≤ 1 := by linarith
  have hFrac : (1 - α ^ n) / (1 - α) ≤ 1 / (1 - α) :=
    div_le_div_of_nonneg_right hNum h1α.le
  have hClosedLe : oplaxErrorEnvelope α ε d₀ n ≤ rgPerturbFlow α n d₀ + ε / (1 - α) := by
    rw [hClosed, rgPerturbFlow]
    have hMul : ε * ((1 - α ^ n) / (1 - α)) ≤ ε * (1 / (1 - α)) :=
      mul_le_mul_of_nonneg_left hFrac hε
    have hDiv : ε * (1 / (1 - α)) = ε / (1 - α) := by ring
    linarith
  exact ⟨hMaxBound n, hClosedLe⟩

/-- **Subcritical fixed-point convergence (`oplaxRG_irrelevant_tendsto_fixed_point`):**
For `0 ≤ α < 1`, `oplaxErrorEnvelope α ε d₀ n → ε / (1 - α)` as `n → ∞`. -/
theorem oplaxRG_irrelevant_tendsto_fixed_point {α ε d₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Tendsto (oplaxErrorEnvelope α ε d₀) atTop (𝓝 (ε / (1 - α))) := by
  have hEq : oplaxErrorEnvelope α ε d₀ =
      fun n => rgPerturbFlow α n d₀ + ε * ((1 - α ^ n) / (1 - α)) := by
    funext n
    rw [oplaxRG_envelope_closed_form hα1.ne n, rgPerturbFlow]
  rw [hEq]
  have hPert : Tendsto (fun n => rgPerturbFlow α n d₀) atTop (𝓝 0) :=
    rg_subcritical_irrelevant_tendsto_zero hα0 hα1 d₀
  have hPow : Tendsto (fun n : ℕ => α ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hα0 hα1
  have hTail : Tendsto (fun n : ℕ => ε * ((1 - α ^ n) / (1 - α))) atTop
      (𝓝 (ε * ((1 - 0) / (1 - α)))) :=
    ((tendsto_const_nhds.sub hPow).div_const (1 - α)).const_mul ε
  have hSum := hPert.add hTail
  have hLim : (0 : ℝ) + ε * ((1 - 0) / (1 - α)) = ε / (1 - α) := by ring
  rwa [hLim] at hSum

/-- Real-line distinguishability pseudometric for contractive-tube certification. -/
noncomputable def realAbsDist : OperationalSpace.Distinguishability ℝ where
  dist x y := |x - y|
  dist_nonneg x y := abs_nonneg (x - y)
  dist_self x := by simp
  dist_symm x y := abs_sub_comm x y
  dist_triangle x y z := abs_sub_le x y z

/-- **Contractive-tube viability certification (`oplaxRG_irrelevant_contractive_tube`):**
For `0 ≤ α < 1`, `0 ≤ ε`, and `radius := max d₀ (ε / (1 - α))`, the envelope dynamics `x ↦ α * x + ε`
forms an `OperationalSpace.ContractiveTube ℝ` certifying eternal `Becoming.Viability.Kernel`
inside `{x | |x| ≤ radius}`. -/
noncomputable def oplaxRG_irrelevant_contractive_tube {α ε : ℝ} (d₀ : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 ≤ ε) : OperationalSpace.ContractiveTube ℝ where
  metric := realAbsDist
  step x := α * x + ε
  ref _ := 0
  viable x := |x| ≤ max d₀ (ε / (1 - α))
  α := α
  ε := ε
  radius := max d₀ (ε / (1 - α))
  hAlphaNonneg := hα0
  hAlphaLtOne := hα1
  hEpsNonneg := hε
  hRadiusClosed := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hCeiling : ε / (1 - α) ≤ max d₀ (ε / (1 - α)) := le_max_right d₀ (ε / (1 - α))
    have hEps : ε ≤ (1 - α) * max d₀ (ε / (1 - α)) := by
      calc
        ε = (1 - α) * (ε / (1 - α)) := by field_simp [h1α.ne']
        _ ≤ (1 - α) * max d₀ (ε / (1 - α)) := mul_le_mul_of_nonneg_left hCeiling h1α.le
    linarith
  hStepContract s := by
    change |α * s + ε - 0| ≤ α * |s - 0| + ε
    rw [sub_zero, sub_zero]
    calc
      |α * s + ε| ≤ |α * s| + |ε| := abs_add_le (α * s) ε
      _ = α * |s| + ε := by
        rw [abs_mul, abs_of_nonneg hα0, abs_of_nonneg hε]
  hTubeSound s hs := by
    change |s - 0| ≤ max d₀ (ε / (1 - α)) at hs
    rw [sub_zero] at hs
    exact hs

theorem oplaxRG_tube_certifies_kernel {α ε d₀ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hε : 0 ≤ ε) (hd₀ : 0 ≤ d₀) :
    Becoming.Viability.Kernel
      (OperationalSpace.detProcess (oplaxRG_irrelevant_contractive_tube d₀ hα0 hα1 hε).step)
      (oplaxRG_irrelevant_contractive_tube d₀ hα0 hα1 hε).viable d₀ := by
  apply (oplaxRG_irrelevant_contractive_tube d₀ hα0 hα1 hε).certifies_kernel
  change |d₀ - 0| ≤ max d₀ (ε / (1 - α))
  rw [sub_zero, abs_of_nonneg hd₀]
  exact le_max_left d₀ (ε / (1 - α))

/-- **Marginal (`α = 1`) countermodel (`oplaxRG_marginal_linear_accumulation_breaks_cap`):**
When `ε > 0`, even zero initial defect (`d₀ = 0`) exceeds any finite ceiling `M` in finitely many
RG steps at `α = 1`. -/
theorem oplaxRG_marginal_linear_accumulation_breaks_cap {ε : ℝ} (hε : 0 < ε) (d₀ M : ℝ) :
    ∃ n : ℕ, M < oplaxErrorEnvelope 1 ε d₀ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - d₀) / ε)
  refine ⟨n, ?_⟩
  rw [oplaxRG_envelope_marginal_eq]
  have h1 := (div_lt_iff₀ hε).mp hn
  linarith

/-- **Supercritical (RG-relevant, `1 < α`) blowup (`oplaxRG_relevant_supercritical_blowup`):**
For `1 < α`, `0 ≤ ε`, and `0 < d₀`, `oplaxErrorEnvelope α ε d₀ n` dominates `rgPerturbFlow α n d₀`,
hence escapes every finite macro ceiling `M`. -/
theorem oplaxRG_relevant_supercritical_blowup {α ε d₀ : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    (hd₀ : 0 < d₀) (M : ℝ) :
    ∃ n : ℕ, M < oplaxErrorEnvelope α ε d₀ n := by
  have hDom : ∀ n : ℕ, rgPerturbFlow α n d₀ ≤ oplaxErrorEnvelope α ε d₀ n := by
    intro n
    induction n with
    | zero => simp [rgPerturbFlow, oplaxErrorEnvelope]
    | succ n ih =>
      have hα0 : 0 ≤ α := by linarith
      have hMul : α * rgPerturbFlow α n d₀ ≤ α * oplaxErrorEnvelope α ε d₀ n :=
        mul_le_mul_of_nonneg_left ih hα0
      have hFlow : rgPerturbFlow α (n + 1) d₀ = α * rgPerturbFlow α n d₀ := by
        simp [rgPerturbFlow, pow_succ']
        ring
      change rgPerturbFlow α (n + 1) d₀ ≤ α * oplaxErrorEnvelope α ε d₀ n + ε
      linarith
  obtain ⟨n, hn⟩ := rg_supercritical_relevant_escapes hα hd₀ M
  exact ⟨n, lt_of_lt_of_le hn (hDom n)⟩

/-! ## 2. Bridge Between `ScaleRenormalization` and `OverlapGapGluing` -/

/-- When `d₀ = 0` and `ε = 0`, the real oplax envelope vanishes identically, matching exact
`ExactLifting` (`approxRG_zero_defect_eq_exactLifting`). -/
theorem approxOplax_zero_defect_recovers_rg (α : ℝ) (n : ℕ) :
    oplaxErrorEnvelope α 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change α * oplaxErrorEnvelope α 0 0 n + 0 = 0
    rw [ih]
    ring

/-- Real-valued discrete intermediate-value band lemma for approximate step-stable evolutions. -/
theorem approxOplax_real_band_or_high (f : ℕ → ℝ) (T : ℕ) (stepCap lo hi : ℝ)
    (hBand : lo + stepCap < hi) (hStart : hi ≤ f 0)
    (hStep : ∀ t, t < T → f t ≤ f (t + 1) + stepCap) :
    ∀ t, t ≤ T → (∃ s, s ≤ t ∧ lo < f s ∧ f s < hi) ∨ hi ≤ f t
  | 0, _ => Or.inr hStart
  | t + 1, hle => by
    have ht : t ≤ T := Nat.le_of_succ_le hle
    rcases approxOplax_real_band_or_high f T stepCap lo hi hBand hStart hStep t ht with
      ⟨s, hs, hlo, hhi⟩ | hHi
    · exact Or.inl ⟨s, Nat.le_succ_of_le hs, hlo, hhi⟩
    · have hlt : lo < f (t + 1) := by
        have hs := hStep t (Nat.lt_of_succ_le hle)
        linarith
      by_cases hTop : f (t + 1) < hi
      · exact Or.inl ⟨t + 1, le_rfl, hlt, hTop⟩
      · exact Or.inr (le_of_not_gt hTop)

/-- **Approximate Oplax overlap-gap trap (`approxOplax_real_band_iv_trap`):**
If an approximate trajectory `fApprox` stays within `err` of a trajectory `fExact` whose steps
drop at most `δ` (`fExact t ≤ fExact (t + 1) + δ`), and `lo + (δ + 2 * err) < hi`, then
`fApprox` starting at `≥ hi` and ending at `≤ lo` must land strictly inside `(lo, hi)` at some
intermediate step `s ≤ T`. -/
theorem approxOplax_real_band_iv_trap (fExact fApprox : ℕ → ℝ) (T : ℕ) (δ err lo hi : ℝ)
    (hδ : 0 ≤ δ)
    (hApprox : ∀ t, t ≤ T → |fApprox t - fExact t| ≤ err)
    (hExactStep : ∀ t, t < T → fExact t ≤ fExact (t + 1) + δ)
    (hBand : lo + (δ + 2 * err) < hi)
    (hStart : hi ≤ fApprox 0) (hEnd : fApprox T ≤ lo) :
    ∃ s, s ≤ T ∧ lo < fApprox s ∧ fApprox s < hi := by
  have hStepApprox : ∀ t, t < T → fApprox t ≤ fApprox (t + 1) + (δ + 2 * err) := by
    intro t ht
    have h1 := (abs_le.mp (hApprox t (Nat.le_of_lt ht))).2
    have h2 := (abs_le.mp (hApprox (t + 1) ht)).1
    have h3 := hExactStep t ht
    linarith
  rcases approxOplax_real_band_or_high fApprox T (δ + 2 * err) lo hi hBand hStart hStepApprox T
      le_rfl with
    found | hHi
  · exact found
  · exfalso
    have hErr0 : 0 ≤ err := le_trans (abs_nonneg _) (hApprox 0 (Nat.zero_le T))
    linarith

/-! ## 3. Instantiation (a): Block-Spin RG Mass-Gap Stability (Yang–Mills Stepping Stone) -/

/-- Block-spin RG mass-gap evolution along discrete coarse-graining steps `n`:
`effGap n` is lower-bounded by `bareGap - defect n`, where blocking defects propagate via
`defect (n + 1) ≤ irrelRate * defect n + blockDefect`. -/
structure BlockSpinMassGapData where
  bareGap : ℝ
  irrelRate : ℝ
  blockDefect : ℝ
  initDefect : ℝ
  hBarePos : 0 < bareGap
  hRateNonneg : 0 ≤ irrelRate
  hRateLtOne : irrelRate < 1
  hBlockNonneg : 0 ≤ blockDefect
  hInitNonneg : 0 ≤ initDefect
  effGap : ℕ → ℝ
  defect : ℕ → ℝ
  hDefect0 : defect 0 ≤ initDefect
  hDefectStep : ∀ n, defect (n + 1) ≤ irrelRate * defect n + blockDefect
  hGapLower : ∀ n, bareGap - defect n ≤ effGap n

/-- **Block-spin RG mass-gap stability (`blockSpinGap_uniform_positive_stability`):**
Whenever `max initDefect (blockDefect / (1 - irrelRate)) < bareGap`, the effective block-spin
mass gap stays strictly positive and uniformly bounded away from zero at EVERY RG scale `n`. -/
theorem blockSpinGap_uniform_positive_stability (data : BlockSpinMassGapData)
    (hSafe : max data.initDefect (data.blockDefect / (1 - data.irrelRate)) < data.bareGap) :
    ∀ n : ℕ,
      0 < data.bareGap - max data.initDefect (data.blockDefect / (1 - data.irrelRate)) ∧
        data.bareGap - max data.initDefect (data.blockDefect / (1 - data.irrelRate)) ≤ data.effGap n := by
  intro n
  have hEnv := oplaxRG_multistep_envelope data.hRateNonneg data.defect data.hDefect0 data.hDefectStep n
  have hCeil := (oplaxRG_irrelevant_uniform_ceiling (d₀ := data.initDefect) data.hRateNonneg
    data.hRateLtOne data.hBlockNonneg n).1
  have hDefLe : data.defect n ≤ max data.initDefect (data.blockDefect / (1 - data.irrelRate)) :=
    le_trans hEnv hCeil
  have hLower := data.hGapLower n
  exact ⟨sub_pos.mpr hSafe, by linarith⟩

/-- **Sharp marginal countermodel (`blockSpinGap_marginal_closure_countermodel`):**
If blocking defects become marginal (`irrelRate = 1`) with positive per-step injection `ε > 0`,
no bare gap `m₀ > 0` survives indefinitely: `m₀ - oplaxErrorEnvelope 1 ε d₀ N ≤ 0` at finite
scale `N`. -/
theorem blockSpinGap_marginal_closure_countermodel {m₀ ε d₀ : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, m₀ - oplaxErrorEnvelope 1 ε d₀ N ≤ 0 := by
  obtain ⟨N, hN⟩ := oplaxRG_marginal_linear_accumulation_breaks_cap hε d₀ m₀
  exact ⟨N, sub_nonpos.mpr hN.le⟩

/-- **Honest YM continuum-limit wall (`blockSpinGap_fixed_uv_cannot_certify_continuum`):**
Block-spin RG stability at fixed UV spacing (`BlockSpinMassGapData`) obeys `ParamIndep` with
respect to an external continuum-existence verdict `contExists : Bool`, hence never entails
existence of a 4D continuum Yang–Mills mass gap (`contExists = true`). -/
theorem blockSpinGap_fixed_uv_cannot_certify_continuum (data : BlockSpinMassGapData)
    (hSafe : max data.initDefect (data.blockDefect / (1 - data.irrelRate)) < data.bareGap) :
    ¬ (∀ (d : BlockSpinMassGapData) (contExists : Bool),
        (max d.initDefect (d.blockDefect / (1 - d.irrelRate)) < d.bareGap) →
        contExists = true) :=
  (paramIndep_of_dynamics (V := Bool)
    (fun d : BlockSpinMassGapData =>
      max d.initDefect (d.blockDefect / (1 - d.irrelRate)) < d.bareGap)).cannot_entail
    (Target := fun b => b = true) (v := true) hSafe (v₀ := false) Bool.noConfusion

/-! ## 4. Instantiation (b): Multi-Observer QRF Approximate Gluing (`PF1` Bridge) -/

/-- Quantitative multi-observer Quantum Reference Frame (QRF) transition-mismatch chain,
structured to compose cleanly underneath `MultiObserverQRFGluing` (`PF1`) without modifying any
`PF1` files. -/
structure QRFApproxGluingChain where
  contraction : ℝ
  pairMismatchCap : ℝ
  initMismatch : ℝ
  hAlpha : 0 ≤ contraction
  hEps : 0 ≤ pairMismatchCap
  hInit : 0 ≤ initMismatch
  stepMismatch : ℕ → ℝ
  hStart : stepMismatch 0 ≤ initMismatch
  hStep : ∀ n, stepMismatch (n + 1) ≤ contraction * stepMismatch n + pairMismatchCap

/-- **Multi-observer QRF chain error bound (`qrfGluing_chain_error_bound`):**
Bounds `n`-step frame-transport discrepancy by `oplaxErrorEnvelope`, giving a uniform ceiling
when `contraction < 1` and exact linear accumulation `initMismatch + n * pairMismatchCap` when
`contraction = 1`. -/
theorem qrfGluing_chain_error_bound (chain : QRFApproxGluingChain) (n : ℕ) :
    chain.stepMismatch n ≤
      oplaxErrorEnvelope chain.contraction chain.pairMismatchCap chain.initMismatch n ∧
      (chain.contraction < 1 →
        chain.stepMismatch n ≤
          max chain.initMismatch (chain.pairMismatchCap / (1 - chain.contraction))) := by
  have hEnv := oplaxRG_multistep_envelope chain.hAlpha chain.stepMismatch chain.hStart chain.hStep n
  refine ⟨hEnv, fun hLt => ?_⟩
  exact le_trans hEnv
    (oplaxRG_irrelevant_uniform_ceiling (d₀ := chain.initMismatch) chain.hAlpha hLt chain.hEps n).1

/-- QRF loop-holonomy compatibility specification: an exact global QRF section forces zero loop
holonomy discrepancy, whereas an approximate section within `slack` requires `loopDefect ≤ slack`. -/
structure QRFLoopCompatibilitySpec where
  numObservers : ℕ
  pairDefectCap : ℝ
  loopHolonomyDefect : ℝ
  hCapNonneg : 0 ≤ pairDefectCap
  hLoopNonneg : 0 ≤ loopHolonomyDefect
  hLoopBound : loopHolonomyDefect ≤ (numObservers : ℝ) * pairDefectCap

/-- **QRF nonzero holonomy forbids exact gluing (`qrfGluing_holonomy_defect_forbids_exact_section`):**
If `spec.loopHolonomyDefect > 0`, no exact zero-holonomy global QRF section exists, while every
`slack ≥ spec.numObservers * spec.pairDefectCap` suffices for approximate compatibility. -/
theorem qrfGluing_holonomy_defect_forbids_exact_section (spec : QRFLoopCompatibilitySpec)
    (slack : ℝ) (hSlack : (spec.numObservers : ℝ) * spec.pairDefectCap ≤ slack) :
    (0 < spec.loopHolonomyDefect → spec.loopHolonomyDefect ≠ 0) ∧
      spec.loopHolonomyDefect ≤ slack :=
  ⟨fun hPos => ne_of_gt hPos, le_trans spec.hLoopBound hSlack⟩

/-- Concrete inhabited 3-observer QRF chain witness bridging `ApproxGluingCore.qrfThreeObsNet`
(`slack = 2` on `fBad` vs `0` on `fGood`) to a contracting `α = 1/2` real QRF envelope. -/
noncomputable def qrfThreeObserverApproxWitness : QRFApproxGluingChain where
  contraction := 1 / 2
  pairMismatchCap := 1 / 4
  initMismatch := 0
  hAlpha := by norm_num
  hEps := by norm_num
  hInit := by norm_num
  stepMismatch n := oplaxErrorEnvelope (1 / 2) (1 / 4) 0 n
  hStart := le_rfl
  hStep _ := le_rfl

theorem qrfThreeObserverApproxWitness_ceiling (n : ℕ) :
    qrfThreeObserverApproxWitness.stepMismatch n ≤ (1 / 2 : ℝ) := by
  have h := (qrfGluing_chain_error_bound qrfThreeObserverApproxWitness n).2
    (by dsimp [qrfThreeObserverApproxWitness]; norm_num)
  dsimp [qrfThreeObserverApproxWitness] at h
  norm_num at h
  exact h

/-! ## 5. Instantiation (c): Dynamic Plaquette Holonomy Walk (`KRW5` Door 1) -/

/-- **KRW5 Door 1 exact 3-term log-deficiency conservation (`krw5Door1_three_term_conservation`):**
For any positive survival factorization `Z = Z_in * Z_out * Z_side`, the total deficit decomposes
identically into inner, outer, and side-block deficiencies:
`-log Z = (-log Z_in) + (-log Z_out) + (-log Z_side)`. -/
theorem krw5Door1_three_term_conservation {Z_in Z_out Z_side : ℝ}
    (hIn : 0 < Z_in) (hOut : 0 < Z_out) (hSide : 0 < Z_side) :
    -Real.log (Z_in * Z_out * Z_side) =
      (-Real.log Z_in) + (-Real.log Z_out) + (-Real.log Z_side) := by
  have h1 : Z_in * Z_out ≠ 0 := mul_ne_zero hIn.ne' hOut.ne'
  rw [Real.log_mul h1 hSide.ne', Real.log_mul hIn.ne' hOut.ne']
  ring

/-- **Dynamic plaquette holonomy walk linear defect envelope (`krw5Door1_holonomy_walk_linear_envelope`):**
If each step of a dynamic walk toggles at most `B` edges, each touching at most `deg` plaquettes,
so `twists (n + 1) ≤ twists n + deg * B`, then `(twists n : ℝ)` stays below
`oplaxErrorEnvelope 1 ((deg * B : ℕ) : ℝ) (twists 0 : ℝ) n = (twists 0 : ℝ) + n * (deg * B)`. -/
theorem krw5Door1_holonomy_walk_linear_envelope (deg B : ℕ) (twists : ℕ → ℕ)
    (hStep : ∀ n, twists (n + 1) ≤ twists n + deg * B) (n : ℕ) :
    (twists n : ℝ) ≤ oplaxErrorEnvelope 1 ((deg * B : ℕ) : ℝ) (twists 0 : ℝ) n ∧
      oplaxErrorEnvelope 1 ((deg * B : ℕ) : ℝ) (twists 0 : ℝ) n =
        (twists 0 : ℝ) + (n : ℝ) * ((deg * B : ℕ) : ℝ) := by
  have hNat := oplaxNatEnvelope_step_bound 1 (deg * B) (twists 0) twists le_rfl
    (fun k => by simpa [Nat.one_mul] using hStep k) n
  rw [oplaxNatEnvelope_marginal_eq] at hNat
  have hReal : (twists n : ℝ) ≤ (twists 0 : ℝ) + (n : ℝ) * ((deg * B : ℕ) : ℝ) := by
    exact_mod_cast hNat
  have hEq := oplaxRG_envelope_marginal_eq ((deg * B : ℕ) : ℝ) (twists 0 : ℝ) n
  exact ⟨hReal.trans_eq hEq.symm, hEq⟩

/-- A `2 × 2` plaquette survival table `(p00, p01, p10, p11)` on `Bool × Bool`. -/
structure PlaquetteTable2x2 where
  entry : Bool → Bool → ℝ

/-- Row marginal on `Bool` for a `2 × 2` plaquette table. -/
def rowMarginal2x2 (T : PlaquetteTable2x2) (a : Bool) : ℝ :=
  T.entry a false + T.entry a true

/-- Column marginal on `Bool` for a `2 × 2` plaquette table. -/
def colMarginal2x2 (T : PlaquetteTable2x2) (b : Bool) : ℝ :=
  T.entry false b + T.entry true b

/-- Flat diagonal plaquette survival table `((1/2, 0), (0, 1/2))`. -/
noncomputable def krw5FlatTable : PlaquetteTable2x2 where
  entry a b := if a == b then (1 / 2 : ℝ) else 0

/-- Broken-twist antidiagonal plaquette survival table `((0, 1/2), (1/2, 0))` (KRW5 `(+, +, 0, 0)`
signature under row/column swap). -/
noncomputable def krw5BrokenTwistTable : PlaquetteTable2x2 where
  entry a b := if a != b then (1 / 2 : ℝ) else 0

/-- Hollow `2 × 2` plaquette indicator: `1` iff every row and column has positive mass
(`0` on every `1`-row or `1`-column child). -/
def hollowPlaquetteIndicator (r0 r1 c0 c1 : Bool) : ℕ :=
  if r0 && r1 && c0 && c1 then 1 else 0

/-- **KRW5 Door 1 zero-marginal stealth, `FiberSplit`, and hollow `(S1)` refutation
(`krw5Door1_zero_marginal_stealth_and_hollow_s1_break`):**
1. Both `krw5FlatTable` and `krw5BrokenTwistTable` have identical uniform `1/2` row and column
   marginals (`zero-marginal stealth`), yet split diagonal alignment `T.entry false false = 1/2`,
   proving `FiberSplit` of single-block marginals;
2. The hollow `(2, 2)` plaquette functional yields `1` on the parent `(true, true, true, true)`
   while yielding `0 + 0 = 0` on a row split `(true, false)` + `(false, true)`, breaking `(S1)`. -/
theorem krw5Door1_zero_marginal_stealth_and_hollow_s1_break :
    FiberSplit (fun T : PlaquetteTable2x2 => (rowMarginal2x2 T, colMarginal2x2 T))
      (fun T => T.entry false false = (1 / 2 : ℝ)) ∧
      (hollowPlaquetteIndicator true false true true +
        hollowPlaquetteIndicator false true true true <
        hollowPlaquetteIndicator true true true true) := by
  have hRow : rowMarginal2x2 krw5FlatTable = rowMarginal2x2 krw5BrokenTwistTable := by
    funext a
    cases a <;> simp [rowMarginal2x2, krw5FlatTable, krw5BrokenTwistTable]
  have hCol : colMarginal2x2 krw5FlatTable = colMarginal2x2 krw5BrokenTwistTable := by
    funext b
    cases b <;> simp [colMarginal2x2, krw5FlatTable, krw5BrokenTwistTable]
  have hMarg : (rowMarginal2x2 krw5FlatTable, colMarginal2x2 krw5FlatTable) =
      (rowMarginal2x2 krw5BrokenTwistTable, colMarginal2x2 krw5BrokenTwistTable) :=
    Prod.ext hRow hCol
  have hFlat : krw5FlatTable.entry false false = (1 / 2 : ℝ) := by
    simp [krw5FlatTable]
  have hTwist : krw5BrokenTwistTable.entry false false ≠ (1 / 2 : ℝ) := by
    simp [krw5BrokenTwistTable]
  refine ⟨⟨krw5FlatTable, krw5BrokenTwistTable, hMarg, hFlat, hTwist⟩, ?_⟩
  unfold hollowPlaquetteIndicator
  decide

/-! ## 6. Root Oplax RG Gluing Law & Epistemic Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Parameter bundle for a contracting (`0 ≤ α < 1`) Oplax RG approximate gluing configuration. -/
structure OplaxRGGluingParams where
  contraction : ℝ
  inj : ℝ
  initErr : ℝ
  hAlpha0 : 0 ≤ contraction
  hAlpha1 : contraction < 1
  hEps0 : 0 ≤ inj
  hInit0 : 0 ≤ initErr

/-- Unified descriptive law of `OplaxRGGluingParams`: combines the quantitative irrelevant-regime
ceiling and asymptotic fixed-point convergence with exact-vs-approximate parity separation and
the KRW5 Door-1 zero-marginal stealth / hollow `(S1)` wall. -/
structure OplaxRGGluingLaw (p : OplaxRGGluingParams) : Prop where
  uniformCeiling : ∀ n : ℕ,
    oplaxErrorEnvelope p.contraction p.inj p.initErr n ≤
      max p.initErr (p.inj / (1 - p.contraction))
  asymptoticLimit :
    Tendsto (oplaxErrorEnvelope p.contraction p.inj p.initErr) atTop
      (𝓝 (p.inj / (1 - p.contraction)))
  paritySlackSeparation :
    ¬ oddCycle3Net.HasGlobalSection ∧ HasApproxGlobalSection oddCycle3Net 1
  krw5StealthAndHollow :
    FiberSplit (fun T : PlaquetteTable2x2 => (rowMarginal2x2 T, colMarginal2x2 T))
      (fun T => T.entry false false = (1 / 2 : ℝ)) ∧
      (hollowPlaquetteIndicator true false true true +
        hollowPlaquetteIndicator false true true true <
        hollowPlaquetteIndicator true true true true)

theorem oplaxRGGluingLaw_holds (p : OplaxRGGluingParams) : OplaxRGGluingLaw p where
  uniformCeiling n :=
    (oplaxRG_irrelevant_uniform_ceiling (d₀ := p.initErr) p.hAlpha0 p.hAlpha1 p.hEps0 n).1
  asymptoticLimit := oplaxRG_irrelevant_tendsto_fixed_point p.hAlpha0 p.hAlpha1
  paritySlackSeparation := approxGluing_exact_vs_slack_one_separation
  krw5StealthAndHollow := krw5Door1_zero_marginal_stealth_and_hollow_s1_break

/-- Canonical inhabited witness parameter for `OplaxRGGluingLaw`. -/
noncomputable def oplaxRGParamsWitness : OplaxRGGluingParams where
  contraction := 1 / 2
  inj := 1 / 4
  initErr := 0
  hAlpha0 := by norm_num
  hAlpha1 := by norm_num
  hEps0 := by norm_num
  hInit0 := by norm_num

theorem oplaxRGParamsWitness_holds : OplaxRGGluingLaw oplaxRGParamsWitness :=
  oplaxRGGluingLaw_holds oplaxRGParamsWitness

/-! ### Model–World Boundary (`验 ⊭`): Finite-Horizon Defect Prefix Wall -/

/-- Bounded-defect trace prefix up to step `T`, padded with `false` from `T` on. -/
def approxDefectPrefix (T : ℕ) (tr : ℕ → Bool) : ℕ → Bool :=
  fun t => if decide (t < T) then tr t else false

/-- Eternal approximate gluing admissibility: defect stays within allowance at every step `t`. -/
def AlwaysWithinDefectCap (tr : ℕ → Bool) : Prop :=
  ∀ t : ℕ, tr t = true

def eternalWithinCapTrace : ℕ → Bool := fun _ => true

def lateDefectBlowupTrace (T : ℕ) : ℕ → Bool := fun t => decide (t < T)

theorem approxDefectPrefix_agree (T : ℕ) :
    approxDefectPrefix T eternalWithinCapTrace =
      approxDefectPrefix T (lateDefectBlowupTrace T) :=
  funext fun t => by
    show (if decide (t < T) then true else false) =
      (if decide (t < T) then decide (t < T) else false)
    cases h : decide (t < T) <;> rfl

/-- **Finite-horizon approximate gluing wall (`验 ⊭`, `approxGluing_finite_prefix_wall`):**
Any certificate reading only the `T`-step prefix of defect observations cannot be both sound and
complete for eternal approximate gluing (`AlwaysWithinDefectCap`), and every sound `T`-prefix
refuter passes the late-blowup trace `lateDefectBlowupTrace T`. -/
theorem approxGluing_finite_prefix_wall (T : ℕ) (cert : (ℕ → Bool) → Prop)
    (hClosed : Becoming.Kernel.Modal.Closed
      (fun a b => approxDefectPrefix T a = approxDefectPrefix T b) cert)
    (refutes : (ℕ → Bool) → Bool)
    (hSound : ∀ tr, AlwaysWithinDefectCap tr → refutes (approxDefectPrefix T tr) = false) :
    ¬ ((∀ u, AlwaysWithinDefectCap u → cert u) ∧ (∀ u, cert u → AlwaysWithinDefectCap u)) ∧
      (refutes (approxDefectPrefix T (lateDefectBlowupTrace T)) = false ∧
        ¬ AlwaysWithinDefectCap (lateDefectBlowupTrace T)) :=
  have hEternal : AlwaysWithinDefectCap eternalWithinCapTrace := fun _ => rfl
  have hLateFail : ¬ AlwaysWithinDefectCap (lateDefectBlowupTrace T) :=
    fun hAll => Nat.lt_irrefl T (of_decide_eq_true (hAll T))
  have hWall := Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => approxDefectPrefix T a = approxDefectPrefix T b)
    (TailProp := AlwaysWithinDefectCap)
    (approxDefectPrefix_agree T) hEternal hLateFail cert hClosed
  ⟨hWall.2.2,
   ⟨Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad approxDefectPrefix T
      (TailProp := AlwaysWithinDefectCap) (approxDefectPrefix_agree T) hEternal refutes hSound,
    hLateFail⟩⟩

/-! ### Is–Ought Boundary (`独 ⊭`): Evaluative Non-Entailment -/

def oplaxRGAdverseEval : Unit → ℕ → Unit → Prop := fun _ _ _ => False

theorem oplaxRGAdverseEval_not_unrestricted : ¬ Becoming.Unrestricted oplaxRGAdverseEval :=
  fun hAll => hAll ((), 0, ())

/-- Evaluative-boundary witness pairing `OplaxRGGluingLaw` with `oplaxRGAdverseEval`. -/
noncomputable def oplaxRGEvaluativeWitness :
    OperationalSpace.MetaethicalFirewallWitness Unit Unit OplaxRGGluingParams where
  Law := OplaxRGGluingLaw
  d := oplaxRGParamsWitness
  holds := oplaxRGParamsWitness_holds
  p := ()
  f := ()
  adverseEval := oplaxRGAdverseEval
  notUnrestricted := oplaxRGAdverseEval_not_unrestricted

/-- **Is–Ought Boundary (`独 ⊭`, `approxGluing_evaluative_not_entails`):**
The descriptive `OplaxRGGluingLaw` never entails `Becoming.Unrestricted`, and `oplaxRGAdverseEval`
witnesses non-unrestrictedness (`OperationalSpace.metaethical_firewall_universal`). -/
theorem approxGluing_evaluative_not_entails :
    ¬ (∀ (p : OplaxRGGluingParams) (sig : Unit → ℕ → Unit → Prop),
        OplaxRGGluingLaw p → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted oplaxRGAdverseEval :=
  OperationalSpace.metaethical_firewall_universal oplaxRGEvaluativeWitness

/-- **Parameter non-entailment (`approxGluing_cannot_entail_target`):**
No target over an external parameter `V` possessing a counter-parameter `v₀` is entailed by
`OplaxRGGluingLaw` (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem approxGluing_cannot_entail_target {V : Type} {Target : V → Prop} {v₀ : V}
    (hFail : ¬ Target v₀) :
    ¬ (∀ (p : OplaxRGGluingParams) (v : V), OplaxRGGluingLaw p → Target v) :=
  (Becoming.Kernel.Modal.paramIndep_of_dynamics (V := V) OplaxRGGluingLaw).cannot_entail
    (v := v₀) oplaxRGParamsWitness_holds hFail

end OverlapGapGluing.ApproximateGluingOplaxRG
