import ScaleIrreducibility.Core
import ObservationalFidelity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Continuous Margins, Bit Capacity, Probabilistic Hedging & Dobrushin Transfer (`ContinuousMargin`)

AI-written (27 November 2026). Tier B (`L2`) Mathlib extension joining `ScaleIrreducibility.Core`
(`0`-axiom `L1`) with `ObservationalFidelity`:
- **Logarithmic bit helper (`bits`):** `bits_nonneg`, `bits_mono`, `bits_pow`, `bits_pos_of_one_lt`.
- **Approximate continuous summaries & `L2 → L1` recovery:** `ApproxSummary`,
  `approxSummary_iff_fiber_diameter`, `approxSummary_zero_recovers_exact`.
- **Metric packing & strict bit capacity jump:** `approxSummary_card_and_bit_bound`,
  `catalytic_hierarchy_approx_card_and_bit_bound` (`(m + 1) ^ k ≤ codes.card` and
  `k * bits (m + 1) ≤ bits codes.card`), and `scale_lift_strict_bit_jump`.
- **`L1 → L2` probabilistic boundary:** `l2_probabilistic_anti_ranking` (anti-ranking survives) vs.
  `convex_mixture_hedges_half_and_capped` (convex randomization lifts worst-case `0 → 1 / 2`, yet
  never exceeds `1 / 2 < 1` without context coupling).
- **Zero-TV scale concealment & Dobrushin viability transfer:** `scale_k_zero_tv_hides_scale_k1_split`
  and `scale_lift_dobrushin_viability_transfer`.
-/

namespace Becoming.ScaleIrreducibility.ContinuousMargin

open scoped BigOperators
open Becoming
open Becoming.ScaleIrreducibility
open ObservationalFidelity

/-! ## Section 1: Logarithmic Bit Helper -/

/-- Base-2 logarithmic capacity `log x / log 2`. -/
noncomputable def bits (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

theorem bits_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ bits x :=
  div_nonneg (Real.log_nonneg hx) (Real.log_pos (by norm_num)).le

theorem bits_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : bits x ≤ bits y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos (by norm_num)).le

theorem bits_pow {x : ℝ} (k : Nat) : bits (x ^ k) = (k : ℝ) * bits x := by
  unfold bits
  rw [Real.log_pow, mul_div_assoc]

theorem bits_pos_of_one_lt {x : ℝ} (hx : 1 < x) : 0 < bits x :=
  div_pos (Real.log_pos hx) (Real.log_pos (by norm_num))

/-! ## Section 2: Real-Valued Approximate Summary & Exact `L2 → L1` Recovery -/

/-- A real-valued `ε`-approximate summary `q : S → Q` reconstructs `margin c s` within `±ε`
pointwise across contexts `c` and states `s` (no topological continuity hypothesis on `q`). -/
def ApproxSummary {C S Q : Type*} (margin : C → S → ℝ) (q : S → Q) (ε : ℝ) : Prop :=
  ∃ decode : C → Q → ℝ, ∀ c s, |decode c (q s) - margin c s| ≤ ε

/-- Exact fiber-diameter characterization of `ApproxSummary` (`≤ 2 * ε` oscillation on fibers). -/
theorem approxSummary_iff_fiber_diameter {C S Q : Type*} (margin : C → S → ℝ) (q : S → Q) (ε : ℝ) :
    ApproxSummary margin q ε ↔ ∀ s t, q s = q t → ∀ c, |margin c s - margin c t| ≤ 2 * ε := by
  refine ⟨?_, ?_⟩
  · rintro ⟨decode, hDec⟩ s t hEq c
    have hs := hDec c s
    have ht := hDec c t
    rw [hEq] at hs
    have htri : |margin c s - margin c t| ≤
        |margin c s - decode c (q t)| + |decode c (q t) - margin c t| := by
      calc |margin c s - margin c t|
          = |(margin c s - decode c (q t)) + (decode c (q t) - margin c t)| := by ring_nf
        _ ≤ |margin c s - decode c (q t)| + |decode c (q t) - margin c t| := abs_add_le _ _
    rw [abs_sub_comm (margin c s) (decode c (q t))] at htri
    linarith
  · intro hDiam
    classical
    let fiberImg : C → Q → Set ℝ := fun c z => { y : ℝ | ∃ s : S, q s = z ∧ margin c s = y }
    let decode : C → Q → ℝ := fun c z => (sInf (fiberImg c z) + sSup (fiberImg c z)) / 2
    refine ⟨decode, ?_⟩
    intro c s
    let z := q s
    let F := fiberImg c z
    have hsMem : margin c s ∈ F := ⟨s, rfl, rfl⟩
    have hFne : F.Nonempty := ⟨margin c s, hsMem⟩
    have hBddAbove : BddAbove F := by
      refine ⟨margin c s + 2 * ε, ?_⟩
      rintro y ⟨t, htq, rfl⟩
      have hDist := hDiam t s htq c
      linarith [(abs_le.mp hDist).2]
    have hBddBelow : BddBelow F := by
      refine ⟨margin c s - 2 * ε, ?_⟩
      rintro y ⟨t, htq, rfl⟩
      have hDist := hDiam t s htq c
      linarith [(abs_le.mp hDist).1]
    have hLeSup : margin c s ≤ sSup F := le_csSup hBddAbove hsMem
    have hInfLe : sInf F ≤ margin c s := csInf_le hBddBelow hsMem
    have hSpread : sSup F ≤ sInf F + 2 * ε := by
      refine csSup_le hFne ?_
      rintro y ⟨t, htq, rfl⟩
      have hLower : margin c t - 2 * ε ≤ sInf F := by
        refine le_csInf hFne ?_
        rintro u ⟨w, hwq, rfl⟩
        have hDist := hDiam t w (htq.trans hwq.symm) c
        linarith [(abs_le.mp hDist).2]
      linarith
    have hMinInf : margin c s - sInf F ≤ 2 * ε := by linarith
    have hSupMin : sSup F - margin c s ≤ 2 * ε := by linarith
    have hDecLow : -ε ≤ decode c z - margin c s := by
      dsimp only [decode]
      linarith
    have hDecHigh : decode c z - margin c s ≤ ε := by
      dsimp only [decode]
      linarith
    exact abs_le.mpr ⟨hDecLow, hDecHigh⟩

/-- Real-valued `{0, 1}` indicator for a `Prop`-valued viability predicate. -/
noncomputable def indMargin {C S : Type} (live : C → S → Prop) (c : C) (s : S) : ℝ :=
  @ite ℝ (live c s) (Classical.propDecidable _) 1 0

/-- Exact `L2 → L1` recovery: an `ApproxSummary` at tolerance `0` on indicator predicates equals
`Becoming.ScaleIrreducibility.ExactSummary`. -/
theorem approxSummary_zero_recovers_exact {C S Q : Type} (live : C → S → Prop) (q : S → Q) :
    ApproxSummary (indMargin live) q 0 ↔ ExactSummary live q := by
  rw [approxSummary_iff_fiber_diameter (indMargin live) q 0, exactSummary_iff_fibers live q]
  refine ⟨?_, ?_⟩
  · intro hZero s t hq c
    have hDiff := hZero s t hq c
    have hEq : indMargin live c s = indMargin live c t := by
      rw [mul_zero] at hDiff
      have hAbs0 : |indMargin live c s - indMargin live c t| = 0 :=
        le_antisymm hDiff (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hAbs0)
    by_cases hs : live c s <;> by_cases ht : live c t <;> simp [indMargin, hs, ht] at hEq ⊢
  · intro hExact s t hq c
    have hIff := hExact s t hq c
    by_cases hs : live c s
    · have ht := hIff.mp hs
      simp [indMargin, hs, ht]
    · have hnt : ¬ live c t := fun ht => hs (hIff.mpr ht)
      simp [indMargin, hs, hnt]

/-! ## Section 3: Metric Packing & Strict Bit Capacity Jump Across Scales -/

/-- Universal metric packing lower bound: pairwise `(> 2ε)` context separation across a finite
family forces both cardinality and base-2 bit lower bounds on any `ε`-approximate summary. -/
theorem approxSummary_card_and_bit_bound {C S Q : Type*} [DecidableEq Q]
    (margin : C → S → ℝ) (q : S → Q) (ε : ℝ)
    (xs : Finset S) (codes : Finset Q)
    (hSep : ∀ s ∈ xs, ∀ t ∈ xs, s ≠ t → ∃ c, 2 * ε < |margin c s - margin c t|)
    (hCover : ∀ s ∈ xs, q s ∈ codes)
    (hApprox : ApproxSummary margin q ε) :
    xs.card ≤ codes.card ∧ (1 ≤ xs.card → bits (xs.card : ℝ) ≤ bits (codes.card : ℝ)) := by
  have hDiam := (approxSummary_iff_fiber_diameter margin q ε).mp hApprox
  have hInj : ∀ s ∈ xs, ∀ t ∈ xs, q s = q t → s = t := by
    intro s hs t ht hq
    by_contra hNe
    obtain ⟨c, hGt⟩ := hSep s hs t ht hNe
    exact absurd (hDiam s t hq c) (not_le_of_gt hGt)
  have hImgLe : (xs.image q).card ≤ codes.card := Finset.card_le_card (Finset.image_subset_iff.mpr hCover)
  have hEqCard : xs.card = (xs.image q).card := (Finset.card_image_of_injOn hInj).symm
  have hCard : xs.card ≤ codes.card := hEqCard ▸ hImgLe
  refine ⟨hCard, ?_⟩
  intro hPos
  have hRealPos : (0 : ℝ) < (xs.card : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hPos
  have hRealLe : (xs.card : ℝ) ≤ (codes.card : ℝ) := by exact_mod_cast hCard
  exact bits_mono hRealPos hRealLe

theorem nodup_of_distinct {α : Type} : ∀ {xs : List α}, Becoming.Distinct xs → xs.Nodup
  | [], _ => List.nodup_nil
  | _ :: _, ⟨hFresh, hRest⟩ => List.nodup_cons.mpr ⟨hFresh, nodup_of_distinct hRest⟩

/-- `{0, 1}` indicator for a scale-`k`, rate-`m` catalytic test (`CatalyticRateLive`). -/
noncomputable def catalyticRateMargin (k m : Nat) (ctx : (List Nat × Nat) × Nat)
    (u : List Nat) : ℝ :=
  letI := Classical.propDecidable
  if AdmissibleWithin k ctx.1.1 ∧ 1 ≤ ctx.1.2 ∧ ctx.1.2 ≤ k ∧ 0 < ctx.2 ∧ ctx.2 ≤ m ∧
      CatalyticRateLive ctx u then 1 else 0

/-- Quantitative `L2` interface capacity theorem: even pointwise `ε`-approximate reconstruction
within `< 1 / 2` over `{0, 1}` scale-`k` catalytic rate indicators requires `(m + 1) ^ k` codes
and `k * bits (m + 1)` bits. -/
theorem catalytic_hierarchy_approx_card_and_bit_bound (k m : Nat)
    {ε : ℝ} (hεHalf : ε < 1 / 2)
    {Q : Type} [DecidableEq Q] (q : List Nat → Q) (codes : Finset Q)
    (hCover : ∀ w, w ∈ allWords k m → q w ∈ codes)
    (hApprox : ApproxSummary (catalyticRateMargin k m) q ε) :
    (m + 1) ^ k ≤ codes.card ∧ (k : ℝ) * bits (m + 1 : ℝ) ≤ bits (codes.card : ℝ) := by
  let xs : Finset (List Nat) := (allWords k m).toFinset
  have hCardXs : xs.card = (m + 1) ^ k := by
    dsimp only [xs]
    rw [List.toFinset_card_of_nodup (nodup_of_distinct (allWords_distinct k m)), allWords_length]
  have hSep : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v →
      ∃ ctx, 2 * ε < |catalyticRateMargin k m ctx u - catalyticRateMargin k m ctx v| := by
    intro u hu v hv hNe
    have huMem := (allWords_mem_iff (d := k) (m := m) (w := u)).mp (List.mem_toFinset.mp hu)
    have hvMem := (allWords_mem_iff (d := k) (m := m) (w := v)).mp (List.mem_toFinset.mp hv)
    have hDiff : ∃ i, i < k ∧ getNat u i ≠ getNat v i := by
      by_contra hAll
      apply hNe
      refine getNat_eq_of_lt_length huMem.1 hvMem.1 ?_
      intro i hi
      by_contra hNotEq
      exact hAll ⟨i, hi, hNotEq⟩
    obtain ⟨i, hi, hNeGet⟩ := hDiff
    have hSepFromOrder : ∀ a b : List Nat,
        (∀ j, j < k → getNat a j ≤ m) → getNat a i < getNat b i →
        (∀ j, j < k → getNat b j ≤ m) →
        ∃ ctx, 2 * ε < |catalyticRateMargin k m ctx a - catalyticRateMargin k m ctx b| := by
      intro a b _ haLt hbLe
      let qVal := getNat b i
      have hqPos : 0 < qVal := Nat.lt_of_le_of_lt (Nat.zero_le _) haLt
      have hqLeM : qVal ≤ m := hbLe i hi
      let ctx : (List Nat × Nat) × Nat := ((buildChain (i + 1), i + 1), qVal)
      have hAdm : AdmissibleWithin k (buildChain (i + 1)) := by
        dsimp only [AdmissibleWithin]
        rw [buildChain_length]
        exact hi
      have hLiveB : CatalyticRateLive ctx b := by
        refine ⟨Nat.succ_pos i, buildChain_reaches (i + 1) (i + 1) (Nat.le_refl _), ?_⟩
        dsimp only [ctx]
        rw [Naturals.add_sub_cancel i 1]
        exact (crossSupply_context_iff b i qVal hqPos).mpr (Nat.le_refl qVal)
      have hNotA : ¬ CatalyticRateLive ctx a := by
        rintro ⟨_, _, hCross⟩
        dsimp only [ctx] at hCross
        rw [Naturals.add_sub_cancel i 1] at hCross
        have hLe : qVal ≤ getNat a i := (crossSupply_context_iff a i qVal hqPos).mp hCross
        exact absurd haLt (Nat.not_lt_of_le hLe)
      have hMargB : catalyticRateMargin k m ctx b = 1 := by
        dsimp only [catalyticRateMargin]
        exact if_pos ⟨hAdm, Nat.succ_pos i, hi, hqPos, hqLeM, hLiveB⟩
      have hMargA : catalyticRateMargin k m ctx a = 0 := by
        dsimp only [catalyticRateMargin]
        exact if_neg (fun h => hNotA h.2.2.2.2.2)
      refine ⟨ctx, ?_⟩
      rw [hMargA, hMargB]
      have hAbs : |(0 : ℝ) - 1| = 1 := by norm_num
      rw [hAbs]
      linarith
    cases lt_or_gt_of_ne hNeGet with
    | inl hLt =>
        exact hSepFromOrder u v huMem.2 hLt hvMem.2
    | inr hGt =>
        obtain ⟨ctx, hDist⟩ := hSepFromOrder v u hvMem.2 hGt huMem.2
        refine ⟨ctx, ?_⟩
        rw [abs_sub_comm]
        exact hDist
  have hBound := approxSummary_card_and_bit_bound (catalyticRateMargin k m) q ε xs codes hSep
    (fun w hw => hCover w (List.mem_toFinset.mp hw)) hApprox
  have hXsPos : 1 ≤ xs.card := by
    rw [hCardXs]
    exact Nat.pow_pos (Nat.succ_pos m)
  refine ⟨hCardXs ▸ hBound.1, ?_⟩
  have hBits := hBound.2 hXsPos
  rw [hCardXs, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hBits
  rw [bits_pow k] at hBits
  exact hBits

/-- Strict bit jump per scale step `k → k + 1` whenever `1 ≤ m`. -/
theorem scale_lift_strict_bit_jump (k m : Nat) (hm : 1 ≤ m) :
    0 < bits ((m + 1 : ℕ) : ℝ) ∧
    (k : ℝ) * bits ((m + 1 : ℕ) : ℝ) + bits ((m + 1 : ℕ) : ℝ) =
      ((k + 1 : Nat) : ℝ) * bits ((m + 1 : ℕ) : ℝ) ∧
    (k : ℝ) * bits ((m + 1 : ℕ) : ℝ) < ((k + 1 : Nat) : ℝ) * bits ((m + 1 : ℕ) : ℝ) := by
  have hOneLt : (1 : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by norm_num : 1 < 2) (Nat.succ_le_succ hm)
  have hPos : 0 < bits ((m + 1 : ℕ) : ℝ) := bits_pos_of_one_lt hOneLt
  have hEq : (k : ℝ) * bits ((m + 1 : ℕ) : ℝ) + bits ((m + 1 : ℕ) : ℝ) =
      ((k + 1 : Nat) : ℝ) * bits ((m + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  refine ⟨hPos, hEq, ?_⟩
  linarith

/-! ## Section 4: `L1 → L2` Probabilistic Hedging Boundary & Zero-TV Concealment -/

noncomputable def expectedMargin {C S : Type*} [Fintype S]
    (margin : C → S → ℝ) (c : C) (μ : FinDist S) : ℝ :=
  ∑ s : S, μ.w s * margin c s

/-- Probabilistic distributions over mixed-context states still cannot be totally preordered by a
context-independent linear expectation order. -/
theorem l2_probabilistic_anti_ranking {C S : Type*} [Fintype S] [DecidableEq S]
    (margin : C → S → ℝ) (le : FinDist S → FinDist S → Prop) (total : ∀ μ ν, le μ ν ∨ le ν μ)
    {c d : C} {a b : S} (hCA : margin c b < margin c a) (hDB : margin d a < margin d b) :
    ¬ (∀ x μ ν, le μ ν → expectedMargin margin x μ ≤ expectedMargin margin x ν) := by
  intro hSafe
  have hExpDirac : ∀ x s, expectedMargin margin x (diracDist s) = margin x s := by
    intro x s
    unfold expectedMargin diracDist FiniteProb.diracDist
    simp
  cases total (diracDist a) (diracDist b) with
  | inl hAB =>
      have hLe := hSafe c (diracDist a) (diracDist b) hAB
      rw [hExpDirac c a, hExpDirac c b] at hLe
      linarith
  | inr hBA =>
      have hLe := hSafe d (diracDist b) (diracDist a) hBA
      rw [hExpDirac d b, hExpDirac d a] at hLe
      linarith

def twoContextMargin (c s : Bool) : ℝ :=
  if c = s then 1 else 0

/-- `L1 → L2` convex hedging law: deterministic pure choices score `min = 0`, uniform random hedging
(`fairBool`) strictly improves worst-case expected viability to `1 / 2`, yet EVERY static distribution
`μ : FinDist Bool` is capped at `≤ 1 / 2 < 1`. -/
theorem convex_mixture_hedges_half_and_capped :
    min (expectedMargin twoContextMargin false (diracDist false))
        (expectedMargin twoContextMargin true (diracDist false)) = 0 ∧
    min (expectedMargin twoContextMargin false (diracDist true))
        (expectedMargin twoContextMargin true (diracDist true)) = 0 ∧
    expectedMargin twoContextMargin false fairBool = 1 / 2 ∧
    expectedMargin twoContextMargin true fairBool = 1 / 2 ∧
    (0 : ℝ) < min (expectedMargin twoContextMargin false fairBool)
        (expectedMargin twoContextMargin true fairBool) ∧
    (∀ μ : FinDist Bool,
      min (expectedMargin twoContextMargin false μ)
          (expectedMargin twoContextMargin true μ) ≤ 1 / 2) := by
  have hExpFalse : ∀ μ : FinDist Bool, expectedMargin twoContextMargin false μ = μ.w false := by
    intro μ
    simp [expectedMargin, twoContextMargin]
  have hExpTrue : ∀ μ : FinDist Bool, expectedMargin twoContextMargin true μ = μ.w true := by
    intro μ
    simp [expectedMargin, twoContextMargin]
  have hSum : ∀ μ : FinDist Bool, μ.w false + μ.w true = 1 := by
    intro μ
    have h := μ.sum_eq_one
    rw [Fintype.sum_bool, add_comm] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hExpFalse, hExpTrue]
    simp [diracDist, FiniteProb.diracDist]
  · rw [hExpFalse, hExpTrue]
    simp [diracDist, FiniteProb.diracDist]
  · rw [hExpFalse]
    simp [fairBool]
  · rw [hExpTrue]
    simp [fairBool]
  · rw [hExpFalse, hExpTrue]
    simp [fairBool]
  · intro μ
    rw [hExpFalse, hExpTrue]
    have hEq := hSum μ
    cases le_total (μ.w false) (μ.w true) with
    | inl hle =>
        rw [min_eq_left hle]
        linarith
    | inr hge =>
        rw [min_eq_right hge]
        linarith

/-- Binary observational readout induced by the unified `CatalyticRateLive` test. -/
noncomputable def catalyticObsDist (ctx : (List Nat × Nat) × Nat) (u : List Nat) : FinDist Bool :=
  diracDist (@decide (CatalyticRateLive ctx u) (Classical.propDecidable _))

/-- Scale-`k` admissible rate contexts assign `tvDist = 0` between `leftSystem k` and
`rightSystem k`, while the scale-`(k + 1)` separator `separator k` produces maximal `tvDist = 1`. -/
theorem scale_k_zero_tv_hides_scale_k1_split (k : Nat) :
    (∀ ctx, RateContextWithin k ctx →
      tvDist (catalyticObsDist ctx (leftSystem k)) (catalyticObsDist ctx (rightSystem k)) = 0) ∧
    tvDist (catalyticObsDist ((separator k, k + 1), 1) (leftSystem k))
      (catalyticObsDist ((separator k, k + 1), 1) (rightSystem k)) = 1 := by
  have hHier := generated_context_hierarchy_strict k
  refine ⟨?_, ?_⟩
  · intro ctx hAdm
    have hIff : CatalyticRateLive ctx (leftSystem k) ↔ CatalyticRateLive ctx (rightSystem k) :=
      hHier.1 ctx hAdm
    have hDecEq : @decide (CatalyticRateLive ctx (leftSystem k)) (Classical.propDecidable _) =
        @decide (CatalyticRateLive ctx (rightSystem k)) (Classical.propDecidable _) := by
      by_cases hL : CatalyticRateLive ctx (leftSystem k)
      · have hR := hIff.mp hL
        simp [hL, hR]
      · have hNR : ¬ CatalyticRateLive ctx (rightSystem k) := fun h => hL (hIff.mpr h)
        simp [hL, hNR]
    dsimp only [catalyticObsDist]
    rw [hDecEq, tvDist_self]
  · have hL : CatalyticRateLive ((separator k, k + 1), 1) (leftSystem k) := hHier.2.2.1
    have hNR : ¬ CatalyticRateLive ((separator k, k + 1), 1) (rightSystem k) := hHier.2.2.2
    have hDecL :
        @decide (CatalyticRateLive ((separator k, k + 1), 1) (leftSystem k))
          (Classical.propDecidable _) = true := by
      simp [hL]
    have hDecR :
        @decide (CatalyticRateLive ((separator k, k + 1), 1) (rightSystem k))
          (Classical.propDecidable _) = false := by
      simp [hNR]
    dsimp only [catalyticObsDist]
    rw [hDecL, hDecR, tvDist_diracDist_eq]
    simp [diracDist, FiniteProb.diracDist]

/-- Dobrushin risk transfer across `n`-step coarse dynamics: bounds the micro/macro expectation
gap uniformly by `γ + α^n · tvDist(f_* p_0, λ_0) + ε / (1 - α)`. -/
theorem scale_lift_dobrushin_viability_transfer {U O : Type*} [Fintype U] [Fintype O]
    (f : U → O) (K : FinKernel U U) (L : FinKernel O O) {α ε : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hε0 : 0 ≤ ε)
    (hL : ∀ o o', tvDist (L o) (L o') ≤ α) (hrow : ∀ u, rowDefect f K L u ≤ ε)
    (h : U → ℝ) (b : O → ℝ) {γ : ℝ} (hγ : ∀ u, |h u - b (f u)| ≤ γ)
    (hb : ∀ o, 0 ≤ b o ∧ b o ≤ 1) (n : Nat) (p0 : FinDist U) (lam0 : FinDist O) :
    |∑ u, (iterKernel K n p0).w u * h u - ∑ o, (iterKernel L n lam0).w o * b o| ≤
      γ + α ^ n * tvDist (pushforward f p0) lam0 + ε / (1 - α) := by
  have hRisk := viability_risk_transfer_bound f K L h b hγ hb n p0 lam0
  have hIter := (tvDist_pushKernel_iter_bound f K L hα0 hα1 hε0 hL hrow n p0 lam0).2
  linarith

/-! ## Section 4: Track C Theorem C2 — Lipschitz Approximate Summaries & McShane–Whitney Characterization -/

/-- A `(L, ε)`-Lipschitz approximate summary `q : S → Q` over a representation space `(Q, d)`
reconstructs `margin c s` within `±ε` via an `L`-Lipschitz decoder `decode c : Q → ℝ`. -/
def LipschitzApproxSummary {C S Q : Type*} (d : Q → Q → ℝ)
    (margin : C → S → ℝ) (q : S → Q) (L ε : ℝ) : Prop :=
  ∃ decode : C → Q → ℝ,
    (∀ c z w, |decode c z - decode c w| ≤ L * d z w) ∧
    (∀ c s, |decode c (q s) - margin c s| ≤ ε)

/-- Every `L`-Lipschitz `ε`-approximate summary forgets to an unconstrained `ApproxSummary`. -/
theorem lipschitzApproxSummary_implies_approxSummary {C S Q : Type*} (d : Q → Q → ℝ)
    (margin : C → S → ℝ) (q : S → Q) (L ε : ℝ)
    (hLip : LipschitzApproxSummary d margin q L ε) :
    ApproxSummary margin q ε := by
  rcases hLip with ⟨decode, _, hDec⟩
  exact ⟨decode, hDec⟩

/-- **McShane–Whitney Exact Characterization (`lipschitzApproxSummary_iff_pair_bound`, Track C2):**
Over any pseudometric distance `d : Q → Q → ℝ` (`0 ≤ d`, `d z z = 0`, symmetric, triangle
inequality) and `0 ≤ L`, an `L`-Lipschitz `ε`-approximate summary exists if and only if every pair
of states satisfies `|margin c s - margin c t| ≤ 2 * ε + L * d (q s) (q t)`. The sufficiency proof
constructs the explicit McShane–Whitney lower-envelope decoder
`decode c z := sSup { (margin c s - ε) - L * d z (q s) | s : S }`. -/
theorem lipschitzApproxSummary_iff_pair_bound {C S Q : Type*} (d : Q → Q → ℝ)
    (hd_nonneg : ∀ z w, 0 ≤ d z w)
    (hd_self : ∀ z, d z z = 0)
    (hd_symm : ∀ z w, d z w = d w z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (margin : C → S → ℝ) (q : S → Q) {L ε : ℝ} (hL : 0 ≤ L) :
    LipschitzApproxSummary d margin q L ε ↔
      ∀ s t c, |margin c s - margin c t| ≤ 2 * ε + L * d (q s) (q t) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨decode, hLip, hDec⟩ s t c
    have hs := hDec c s
    have ht := hDec c t
    have hq := hLip c (q s) (q t)
    have htri1 : |margin c s - margin c t| ≤
        |margin c s - decode c (q s)| + |decode c (q s) - margin c t| := by
      calc |margin c s - margin c t|
          = |(margin c s - decode c (q s)) + (decode c (q s) - margin c t)| := by ring_nf
        _ ≤ |margin c s - decode c (q s)| + |decode c (q s) - margin c t| := abs_add_le _ _
    have htri2 : |decode c (q s) - margin c t| ≤
        |decode c (q s) - decode c (q t)| + |decode c (q t) - margin c t| := by
      calc |decode c (q s) - margin c t|
          = |(decode c (q s) - decode c (q t)) + (decode c (q t) - margin c t)| := by ring_nf
        _ ≤ |decode c (q s) - decode c (q t)| + |decode c (q t) - margin c t| := abs_add_le _ _
    rw [abs_sub_comm (margin c s) (decode c (q s))] at htri1
    linarith
  · intro hPair
    classical
    by_cases hS : Nonempty S
    · rcases hS with ⟨s₀⟩
      let U : C → Q → Set ℝ :=
        fun c z => { y : ℝ | ∃ s : S, y = (margin c s - ε) - L * d z (q s) }
      let decode : C → Q → ℝ := fun c z => sSup (U c z)
      have hUne : ∀ c z, (U c z).Nonempty := fun c z =>
        ⟨(margin c s₀ - ε) - L * d z (q s₀), s₀, rfl⟩
      have hUbdd : ∀ c z, BddAbove (U c z) := by
        intro c z
        refine ⟨(margin c s₀ + ε) + L * d z (q s₀), ?_⟩
        rintro y ⟨s, rfl⟩
        have hP := (abs_le.mp (hPair s s₀ c)).2
        have hTri : d (q s) (q s₀) ≤ d (q s) z + d z (q s₀) := hd_tri (q s) z (q s₀)
        rw [hd_symm (q s) z] at hTri
        have hLtri : L * d (q s) (q s₀) ≤ L * (d z (q s) + d z (q s₀)) :=
          mul_le_mul_of_nonneg_left hTri hL
        linarith
      refine ⟨decode, ?_, ?_⟩
      · intro c z w
        have hOneSide : ∀ a b, decode c a - decode c b ≤ L * d a b := by
          intro a b
          have hSupLe : decode c a ≤ decode c b + L * d a b := by
            refine csSup_le (hUne c a) ?_
            rintro y ⟨s, rfl⟩
            have hInB : (margin c s - ε) - L * d b (q s) ≤ decode c b :=
              le_csSup (hUbdd c b) ⟨s, rfl⟩
            have hTri : d b (q s) ≤ d b a + d a (q s) := hd_tri b a (q s)
            rw [hd_symm b a] at hTri
            have hLtri : L * d b (q s) ≤ L * (d a b + d a (q s)) :=
              mul_le_mul_of_nonneg_left hTri hL
            linarith
          linarith
        have hzw := hOneSide z w
        have hwz := hOneSide w z
        rw [hd_symm w z] at hwz
        exact abs_le.mpr ⟨by linarith, hzw⟩
      · intro c t
        have hLow : margin c t - ε ≤ decode c (q t) := by
          have hMem : (margin c t - ε) - L * d (q t) (q t) ∈ U c (q t) := ⟨t, rfl⟩
          have hLe := le_csSup (hUbdd c (q t)) hMem
          rw [hd_self (q t), mul_zero, sub_zero] at hLe
          exact hLe
        have hHigh : decode c (q t) ≤ margin c t + ε := by
          refine csSup_le (hUne c (q t)) ?_
          rintro y ⟨s, rfl⟩
          have hP := (abs_le.mp (hPair s t c)).2
          rw [hd_symm (q s) (q t)] at hP
          linarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨fun _ _ => 0, ?_, ?_⟩
      · intro c z w
        simp only [sub_self, abs_zero]
        exact mul_nonneg hL (hd_nonneg z w)
      · intro c s
        exact False.elim (hS ⟨s⟩)

/-- At `L = 0` (constant decoders), `LipschitzApproxSummary` holds iff every context slice `margin c`
has global diameter at most `2 * ε`. -/
theorem lipschitzApproxSummary_zero_iff_global_diameter {C S Q : Type*} (d : Q → Q → ℝ)
    (hd_nonneg : ∀ z w, 0 ≤ d z w)
    (hd_self : ∀ z, d z z = 0)
    (hd_symm : ∀ z w, d z w = d w z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (margin : C → S → ℝ) (q : S → Q) (ε : ℝ) :
    LipschitzApproxSummary d margin q 0 ε ↔
      ∀ s t c, |margin c s - margin c t| ≤ 2 * ε := by
  rw [lipschitzApproxSummary_iff_pair_bound d hd_nonneg hd_self hd_symm hd_tri margin q le_rfl]
  simp

/-- **Representation-Collapse Obstruction (`lipschitzApproxSummary_representation_collapse_wall`):**
If two states `s, t` collapse within representation distance `d (q s) (q t) ≤ δ` while differing in
true viability margin by `2 * ε + L * δ < |margin c s - margin c t|`, then NO `L`-Lipschitz
`ε`-approximate decoder can exist on `(Q, d)`. -/
theorem lipschitzApproxSummary_representation_collapse_wall {C S Q : Type*} (d : Q → Q → ℝ)
    (hd_nonneg : ∀ z w, 0 ≤ d z w)
    (hd_self : ∀ z, d z z = 0)
    (hd_symm : ∀ z w, d z w = d w z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (margin : C → S → ℝ) (q : S → Q) {L ε δ : ℝ} (hL : 0 ≤ L)
    (s t : S) (c : C)
    (hCollapse : d (q s) (q t) ≤ δ)
    (hGap : 2 * ε + L * δ < |margin c s - margin c t|) :
    ¬ LipschitzApproxSummary d margin q L ε := by
  intro hLip
  have hPair :=
    (lipschitzApproxSummary_iff_pair_bound d hd_nonneg hd_self hd_symm hd_tri margin q hL).mp hLip s t c
  have hLmul : L * d (q s) (q t) ≤ L * δ := mul_le_mul_of_nonneg_left hCollapse hL
  linarith

/-- Contrapositive metric-separation lower bound: every `L`-Lipschitz `ε`-approximate summary
forces `(|margin c s - margin c t| - 2 * ε) / L ≤ d (q s) (q t)` whenever `0 < L`. -/
theorem lipschitzApproxSummary_metric_separation {C S Q : Type*} (d : Q → Q → ℝ)
    (hd_nonneg : ∀ z w, 0 ≤ d z w)
    (hd_self : ∀ z, d z z = 0)
    (hd_symm : ∀ z w, d z w = d w z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (margin : C → S → ℝ) (q : S → Q) {L ε : ℝ} (hL : 0 < L)
    (hLip : LipschitzApproxSummary d margin q L ε) (s t : S) (c : C) :
    (|margin c s - margin c t| - 2 * ε) / L ≤ d (q s) (q t) := by
  have hPair :=
    (lipschitzApproxSummary_iff_pair_bound d hd_nonneg hd_self hd_symm hd_tri margin q hL.le).mp hLip s t c
  rw [div_le_iff₀ hL]
  linarith

end Becoming.ScaleIrreducibility.ContinuousMargin
