import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Analysis.Probability.Divergences
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Static-Threshold Prophet Inequality, Almighty-Adversary Ceiling & One-Sample Calibration

**Main theorem.** `prophetHalfThresholdBound`: on any finite probability space with nonnegative
sequential arrivals satisfying stage independence at threshold `τ = E[M] / 2`, the static-threshold
stopping rule achieves expected reward at least `(1 / 2) * E[M]` against the omniscient prophet
maximum `M`.

Proved inside this model:
1. **Static-Threshold Prophet Inequality (`samuelCahnDecomposition`, `prophetHalfThresholdBound`):**
   - Exact pointwise decomposition of the irrevocable first-crossing stopping value `stopValue` into
     the threshold base and positive stage surpluses (`stopValuePointwiseDecomposition`).
   - Exact Samuel–Cahn lower bound `(1 - q) * τ + q * (E[M] - τ)` under explicit stage independence
     `StageIndependent`, yielding `E[Alg(E[M] / 2)] ≥ (1 / 2) * E[M]` for every non-stopping
     probability `q ∈ [0, 1]`.
   - Concrete verification of `StageIndependent` on arbitrary finite product spaces (`productDist`,
     `productStageIndependent`, `productProphetHalfBound`).
2. **Sharp `1 / 2` Almighty-Adversary Ceiling (`prophetHalfCeilingWitness`,
   `noUniversalRatioAboveHalf`):**
   - Explicit 2-stage witness with parameter `ε ∈ (0, 1)`: deterministic `1` at stage 0, and
     `1 / ε` with probability `ε` (else `0`) at stage 1, so `E[M] = 2 - ε`.
   - Every causal (possibly randomized) stopping rule achieves expected reward at most `1` (and
     exactly `1` when accepting positive terminal arrivals), yielding competitive ratio
     `1 / (2 - ε) → 1 / 2` as `ε → 0`.
3. **One-Sample Calibration Beats Zero-Sample Scale-Blind Thresholds
   (`oneSampleBeatsZeroSampleWitness`, `zeroSamplePrefixSplit`):**
   - On an unknown-scale 2-stage stochastic family with gap parameter `K > 2`, every zero-sample
     fixed threshold `τ` suffers competitive ratio strictly below `1 / K` on one of the two scales
     `c ∈ {1, 2 * K + 1}`, while a single independent sample from the same distribution sets a
     threshold achieving exact expected value `c * (K + 1) / 2 > (1 / 2) * E[M]` uniformly for
     every scale `c > 0`.
   - Concrete `Dao.Core.Kernel.FiniteLog.PrefixSplit` showing that no stage-0 prefix decoder or
     sound alarm can separate front-loaded from back-loaded 2-stage arrivals sharing the same
     stage-0 value, together with a horizon-`n` check (`uniformRandomStageRatioBound`) showing that
     blind uniform-stage randomization degrades as `1 / n`.
4. **Normative Underdetermination (`onlineStoppingNormativeUnderdetermined`):**
   - Concrete `Dao.Core.Kernel.Boundaries.ParamIndep` instantiation on the 2-stage prophet
     descriptive law refuting entailment of either opposing stopping-risk stance (`Bool`).

Source -> Transformation -> Cost ledger:
- **Source of threshold information:** Part 1 takes a known distributional scale `E[M] / 2` as
  exogenous input; Part 3 replaces that prior knowledge with one fresh independent sample drawn
  from the unknown scaled law.
- **Transformation:** Irrevocable first-crossing stopping (`stopValue`) converts stage-wise
  independence (`StageIndependent`) and the nonnegative excess bound `(M - τ)_+ ≤ ∑ (X i - τ)_+`
  into the universal `1 / 2` competitive floor.
- **Cost & scope limits:** Irrevocability against an omniscient prophet imposes an unavoidable
  factor-`2` loss (`prophetHalfCeilingWitness`); dropping all scale information costs arbitrarily
  small competitive ratio `< 1 / K` for static thresholds (`zeroSampleFixedThresholdFails`), while
  on `n = 2` stages blind uniform random stage choice still achieves `1 / 2` and only degrades as
  `1 / n` at larger horizons (`uniformRandomStageRatioBound`). All probability spaces here are
  finite (`Dao.Analysis.Probability.Divergences.FinDist`).

Contract:
- Domain-free Rank-1 substrate (`Dao.Analysis.Decision`).
-/

namespace Dao.Analysis.Decision.OnlineProphetStopping

open scoped BigOperators
open Classical
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Analysis.Probability.Divergences

/-! ## 1. Finite Expectations, Stopping Rules & Static-Threshold Prophet Inequality -/

section ProphetInequality

/-- Expectation of a real observable on a finite probability space `μ`. -/
noncomputable def expect {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.w ω * f ω

/-- Probability of an event `E` on a finite probability space `μ`. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (E : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if E ω then μ.w ω else 0

/-- Positive part `max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

theorem posPartNonneg (x : ℝ) : 0 ≤ posPart x := le_max_right x 0

theorem lePosPart (x : ℝ) : x ≤ posPart x := le_max_left x 0

theorem posPartOfNonneg {x : ℝ} (hx : 0 ≤ x) : posPart x = x := max_eq_left hx

theorem posPartOfNonpos {x : ℝ} (hx : x ≤ 0) : posPart x = 0 := max_eq_right hx

theorem expectConst {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (c : ℝ) :
    expect μ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sumEqOne, one_mul]

theorem expectAdd {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω + g ω) = expect μ f + expect μ g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem expectSub {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (f g : Ω → ℝ) :
    expect μ (fun ω => f ω - g ω) = expect μ f - expect μ g := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem expectSmul {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (c : ℝ) (f : Ω → ℝ) :
    expect μ (fun ω => c * f ω) = c * expect μ f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

theorem expectSum {ι Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (s : Finset ι)
    (f : ι → Ω → ℝ) :
    expect μ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, expect μ (f i) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem expectMono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f g : Ω → ℝ}
    (hfg : ∀ ω, f ω ≤ g ω) : expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hfg ω) (μ.nonneg ω)

theorem expectNonneg {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ expect μ f :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hf ω)

theorem probNonneg {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (E : Ω → Prop) :
    0 ≤ prob μ E :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact μ.nonneg ω; exact le_rfl]

theorem probMono {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) {E F : Ω → Prop}
    (hEF : ∀ ω, E ω → F ω) : prob μ E ≤ prob μ F := by
  unfold prob
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hE : E ω
  · rw [if_pos hE, if_pos (hEF ω hE)]
  · rw [if_neg hE]
    split_ifs
    · exact μ.nonneg ω
    · exact le_rfl

theorem probCompl {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (E : Ω → Prop) :
    prob μ (fun ω => ¬ E ω) = 1 - prob μ E := by
  have hsum : prob μ E + prob μ (fun ω => ¬ E ω) = 1 := by
    unfold prob
    rw [← Finset.sum_add_distrib]
    trans (∑ ω : Ω, μ.w ω)
    · refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : E ω <;> simp [h]
    · exact μ.sumEqOne
  linarith

theorem probLeOne {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) (E : Ω → Prop) :
    prob μ E ≤ 1 := by
  have h := probNonneg μ (fun ω => ¬ E ω)
  rw [probCompl] at h
  linarith

theorem expectIndicatorConst {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (E : Ω → Prop) (c : ℝ) :
    expect μ (fun ω => if E ω then c else 0) = prob μ E * c := by
  unfold expect prob
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : E ω <;> simp [h]

/-- Omniscient prophet maximum `M ω = max_{i : Fin n} X i ω` (taking `0` when `n = 0`). -/
def prophetMax {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h (fun i => X i ω)
  else
    0

theorem prophetMaxNonneg {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ)
    (hX : ∀ i ω, 0 ≤ X i ω) (ω : Ω) : 0 ≤ prophetMax X ω := by
  unfold prophetMax
  split_ifs with h
  · obtain ⟨i₀, hi₀⟩ := h
    exact le_trans (hX i₀ ω) (Finset.le_sup' (fun i => X i ω) hi₀)
  · exact le_rfl

theorem leProphetMax {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (i : Fin n) (ω : Ω) :
    X i ω ≤ prophetMax X ω := by
  unfold prophetMax
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [dif_pos hne]
  exact Finset.le_sup' (fun j => X j ω) (Finset.mem_univ i)

theorem prophetMaxPosPartSubLeSum {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ)
    (τ : ℝ) (hτ : 0 ≤ τ) (ω : Ω) :
    posPart (prophetMax X ω - τ) ≤ ∑ i : Fin n, posPart (X i ω - τ) := by
  unfold prophetMax
  split_ifs with h
  · obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => X i ω) h
    have hsup : Finset.univ.sup' h (fun i => X i ω) = X i₀ ω := by
      refine le_antisymm ?_ (Finset.le_sup' (fun i => X i ω) hi₀)
      exact Finset.sup'_le h (fun i => X i ω) fun i hi => hmax i hi
    rw [hsup]
    exact Finset.single_le_sum (fun i _ => posPartNonneg (X i ω - τ)) hi₀
  · have hle : (0 : ℝ) - τ ≤ 0 := by linarith
    rw [posPartOfNonpos hle]
    exact Finset.sum_nonneg fun i _ => posPartNonneg (X i ω - τ)

/-- Event that no arrival strictly before stage `i` reached threshold `τ`. -/
def neverStoppedBefore {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ)
    (i : Fin n) (ω : Ω) : Prop :=
  ∀ j : Fin n, j < i → X j ω < τ

/-- Event that the static-threshold rule `τ` stops precisely at stage `i`. -/
def stopsAtStage {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ)
    (i : Fin n) (ω : Ω) : Prop :=
  neverStoppedBefore X τ i ω ∧ τ ≤ X i ω

/-- Event that no arrival reaches threshold `τ`. -/
def neverStops {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) : Prop :=
  ∀ i : Fin n, X i ω < τ

/-- Event that at least one arrival reaches threshold `τ`. -/
def stoppedSome {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) : Prop :=
  ∃ i : Fin n, τ ≤ X i ω

theorem stopsAtStageUnique {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ)
    {i j : Fin n} {ω : Ω}
    (hi : stopsAtStage X τ i ω) (hj : stopsAtStage X τ j ω) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge hi.2 (hj.1 i hlt)
  · exact not_lt_of_ge hj.2 (hi.1 j hgt)

theorem stoppedSomeIffExistsStopsAt {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    stoppedSome X τ ω ↔ ∃ i : Fin n, stopsAtStage X τ i ω := by
  constructor
  · rintro ⟨i, hi⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j => τ ≤ X j ω)
    have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hSne
    have hi₀Mem : i₀ ∈ S := Finset.min'_mem S hSne
    refine ⟨i₀, ?_, (Finset.mem_filter.mp hi₀Mem).2⟩
    intro j hj
    by_contra hge
    have hjMem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_of_not_gt hge⟩
    exact not_le_of_gt hj (Finset.min'_le S j hjMem)
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

theorem stoppedSomeIffNotNeverStops {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    stoppedSome X τ ω ↔ ¬ neverStops X τ ω := by
  unfold stoppedSome neverStops
  push Not
  rfl

theorem neverStopsImpliesBefore {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ)
    (i : Fin n) (ω : Ω) (h : neverStops X τ ω) : neverStoppedBefore X τ i ω :=
  fun j _ => h j

/-- Reward collected by the irrevocable static-threshold stopping rule `τ`:
the value `X i ω` at the unique first stage `i` with `τ ≤ X i ω`, or `0` if none exists. -/
noncomputable def stopValue {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, if stopsAtStage X τ i ω then X i ω else 0

theorem stopValueOfStopsAt {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ)
    {i : Fin n} {ω : Ω} (hi : stopsAtStage X τ i ω) :
    stopValue X τ ω = X i ω := by
  unfold stopValue
  rw [Finset.sum_eq_single i]
  · rw [if_pos hi]
  · intro j _ hji
    rw [if_neg fun hj => hji (stopsAtStageUnique X τ hj hi)]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem stopValueOfNeverStops {n : ℕ} {Ω : Type*} (X : Fin n → Ω → ℝ) (τ : ℝ)
    {ω : Ω} (h : neverStops X τ ω) :
    stopValue X τ ω = 0 := by
  unfold stopValue
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  intro hi
  exact not_lt_of_ge hi.2 (h i)

/-- **Exact pointwise decomposition of static-threshold stopping value:**
at every sample point `ω`, `stopValue X τ ω` equals the threshold indicator plus the sum over
stages of the surviving positive surplus `(X i ω - τ)_+`. -/
theorem stopValuePointwiseDecomposition {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (τ : ℝ) (ω : Ω) :
    stopValue X τ ω =
      (if stoppedSome X τ ω then τ else 0) +
      ∑ i : Fin n, if neverStoppedBefore X τ i ω then posPart (X i ω - τ) else 0 := by
  have hBase :
      ∑ i : Fin n, (if stopsAtStage X τ i ω then τ else 0) =
      if stoppedSome X τ ω then τ else 0 := by
    by_cases hSome : stoppedSome X τ ω
    · rw [if_pos hSome]
      obtain ⟨i₀, hi₀⟩ := (stoppedSomeIffExistsStopsAt X τ ω).mp hSome
      rw [Finset.sum_eq_single i₀]
      · rw [if_pos hi₀]
      · intro j _ hji
        rw [if_neg fun hj => hji (stopsAtStageUnique X τ hj hi₀)]
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    · rw [if_neg hSome]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      intro hi
      exact hSome ((stoppedSomeIffExistsStopsAt X τ ω).mpr ⟨i, hi⟩)
  have hSurplus :
      ∀ i : Fin n,
        (if stopsAtStage X τ i ω then X i ω - τ else 0) =
        (if neverStoppedBefore X τ i ω then posPart (X i ω - τ) else 0) := by
    intro i
    by_cases hBef : neverStoppedBefore X τ i ω
    · by_cases hGe : τ ≤ X i ω
      · have hStop : stopsAtStage X τ i ω := ⟨hBef, hGe⟩
        rw [if_pos hStop, if_pos hBef, posPartOfNonneg (sub_nonneg.mpr hGe)]
      · have hNoStop : ¬ stopsAtStage X τ i ω := fun h => hGe h.2
        have hSub : X i ω - τ ≤ 0 := sub_nonpos.mpr (le_of_not_ge hGe)
        rw [if_neg hNoStop, if_pos hBef, posPartOfNonpos hSub]
    · have hNoStop : ¬ stopsAtStage X τ i ω := fun h => hBef h.1
      rw [if_neg hNoStop, if_neg hBef]
  calc stopValue X τ ω
      = ∑ i : Fin n,
          ((if stopsAtStage X τ i ω then τ else 0) +
           (if stopsAtStage X τ i ω then X i ω - τ else 0)) := by
        unfold stopValue
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ = (∑ i : Fin n, if stopsAtStage X τ i ω then τ else 0) +
        ∑ i : Fin n, if stopsAtStage X τ i ω then X i ω - τ else 0 :=
        Finset.sum_add_distrib
    _ = (if stoppedSome X τ ω then τ else 0) +
        ∑ i : Fin n, if neverStoppedBefore X τ i ω then posPart (X i ω - τ) else 0 := by
        rw [hBase]
        congr 1
        exact Finset.sum_congr rfl fun i _ => hSurplus i

/-- Explicit stage-independence hypothesis at threshold `τ`: at every stage `i`, the event of
not having stopped before `i` is uncorrelated with the positive surplus `(X i - τ)_+`.
Verified unconditionally on arbitrary finite product spaces in `productStageIndependent`. -/
def StageIndependent {n : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (X : Fin n → Ω → ℝ) (τ : ℝ) : Prop :=
  ∀ i : Fin n,
    expect μ (fun ω => if neverStoppedBefore X τ i ω then posPart (X i ω - τ) else 0) =
    prob μ (neverStoppedBefore X τ i) * expect μ (fun ω => posPart (X i ω - τ))

/-- **Samuel–Cahn decomposition:** for any nonnegative threshold `τ ≥ 0` satisfying
`StageIndependent μ X τ`, with `q := prob μ (neverStops X τ)`,
`E[stopValue X τ] ≥ (1 - q) * τ + q * (E[M] - τ)`. -/
theorem samuelCahnDecomposition {n : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (X : Fin n → Ω → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hInd : StageIndependent μ X τ) :
    (1 - prob μ (neverStops X τ)) * τ +
      prob μ (neverStops X τ) * (expect μ (prophetMax X) - τ) ≤
    expect μ (stopValue X τ) := by
  set q : ℝ := prob μ (neverStops X τ) with hqDef
  have hqNonneg : 0 ≤ q := probNonneg μ (neverStops X τ)
  have hStopProb : prob μ (stoppedSome X τ) = 1 - q := by
    have hEq : prob μ (stoppedSome X τ) = prob μ (fun ω => ¬ neverStops X τ ω) := by
      unfold prob
      refine Finset.sum_congr rfl fun ω _ => ?_
      by_cases h : neverStops X τ ω
      · rw [if_neg (mt (stoppedSomeIffNotNeverStops X τ ω).mp (not_not.mpr h)),
            if_neg (not_not.mpr h)]
      · rw [if_pos ((stoppedSomeIffNotNeverStops X τ ω).mpr h), if_pos h]
    rw [hEq, probCompl]
  have hExpDecomp :
      expect μ (stopValue X τ) =
        (1 - q) * τ +
        ∑ i : Fin n, prob μ (neverStoppedBefore X τ i) *
          expect μ (fun ω => posPart (X i ω - τ)) := by
    have h1 : expect μ (stopValue X τ) =
        expect μ (fun ω => if stoppedSome X τ ω then τ else 0) +
        expect μ (fun ω =>
          ∑ i : Fin n, if neverStoppedBefore X τ i ω then posPart (X i ω - τ) else 0) := by
      rw [← expectAdd]
      unfold expect
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [stopValuePointwiseDecomposition X τ ω]
    rw [h1, expectIndicatorConst, hStopProb, expectSum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hInd i
  have hSurplusLower :
      q * (expect μ (prophetMax X) - τ) ≤
      ∑ i : Fin n, prob μ (neverStoppedBefore X τ i) *
        expect μ (fun ω => posPart (X i ω - τ)) := by
    calc q * (expect μ (prophetMax X) - τ)
        = q * expect μ (fun ω => prophetMax X ω - τ) := by
          rw [expectSub, expectConst]
      _ ≤ q * expect μ (fun ω => posPart (prophetMax X ω - τ)) :=
          mul_le_mul_of_nonneg_left
            (expectMono μ fun ω => lePosPart (prophetMax X ω - τ)) hqNonneg
      _ ≤ q * expect μ (fun ω => ∑ i : Fin n, posPart (X i ω - τ)) :=
          mul_le_mul_of_nonneg_left
            (expectMono μ fun ω => prophetMaxPosPartSubLeSum X τ hτ ω) hqNonneg
      _ = ∑ i : Fin n, q * expect μ (fun ω => posPart (X i ω - τ)) := by
          rw [expectSum, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, prob μ (neverStoppedBefore X τ i) *
            expect μ (fun ω => posPart (X i ω - τ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ ?_
          · exact probMono μ (neverStopsImpliesBefore X τ i)
          · exact expectNonneg μ fun ω => posPartNonneg (X i ω - τ)
  rw [hExpDecomp]
  linarith

/-- **Static-Threshold Prophet Inequality (`prophetHalfThresholdBound`):**
for nonnegative sequential arrivals `X` satisfying stage independence at `τ := E[M] / 2`,
the static-threshold stopping rule achieves expected reward at least `(1 / 2) * E[M]`,
independently of the non-stopping probability `q ∈ [0, 1]`. -/
theorem prophetHalfThresholdBound {n : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (X : Fin n → Ω → ℝ)
    (hX : ∀ i ω, 0 ≤ X i ω)
    (hInd : StageIndependent μ X (expect μ (prophetMax X) / 2)) :
    (1 / 2 : ℝ) * expect μ (prophetMax X) ≤
      expect μ (stopValue X (expect μ (prophetMax X) / 2)) := by
  set M : ℝ := expect μ (prophetMax X) with hMDef
  have hMNonneg : 0 ≤ M := expectNonneg μ (prophetMaxNonneg X hX)
  have hτNonneg : 0 ≤ M / 2 := by linarith
  have hSC := samuelCahnDecomposition μ X (M / 2) hτNonneg hInd
  have hCancel :
      (1 - prob μ (neverStops X (M / 2))) * (M / 2) +
        prob μ (neverStops X (M / 2)) * (M - M / 2) =
      (1 / 2 : ℝ) * M := by ring
  linarith

end ProphetInequality

/-! ## 2. Concrete Product-Space Verification of `StageIndependent` -/

section ProductSpace

/-- Independent product distribution over a finite family of coordinate spaces `A : Fin n → Type*`. -/
noncomputable def productDist {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (ν : ∀ i : Fin n, FinDist (A i)) : FinDist (∀ i : Fin n, A i) where
  w ω := ∏ i : Fin n, (ν i).w (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (ν i).nonneg (ω i)
  sumEqOne := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (a : A i) => (ν i).w a)).symm
    calc ∑ ω : ∀ i : Fin n, A i, ∏ i : Fin n, (ν i).w (ω i)
        = ∏ i : Fin n, ∑ a : A i, (ν i).w a := h
      _ = ∏ i : Fin n, (1 : ℝ) := Finset.prod_congr rfl fun i _ => (ν i).sumEqOne
      _ = 1 := Finset.prod_const_one

/-- Product-space expectation of a function depending only on coordinate `i` equals the
marginal expectation under `ν i`. -/
theorem expectProductCoord {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (ν : ∀ i : Fin n, FinDist (A i)) (i : Fin n) (g : A i → ℝ) :
    expect (productDist ν) (fun ω => g (ω i)) = expect (ν i) g := by
  unfold expect productDist
  let f : ∀ j : Fin n, A j → ℝ := fun j a =>
    if h : j = i then (ν i).w (h ▸ a) * g (h ▸ a) else (ν j).w a
  have hpoint : ∀ ω : ∀ j : Fin n, A j,
      (∏ j : Fin n, (ν j).w (ω j)) * g (ω i) = ∏ j : Fin n, f j (ω j) := by
    intro ω
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (ν j).w (ω j)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => f j (ω j)) (Finset.mem_univ i)]
    have hHead : f i (ω i) = (ν i).w (ω i) * g (ω i) := by
      simp [f]
    have hTail :
        ∏ j ∈ Finset.univ.erase i, (ν j).w (ω j) =
        ∏ j ∈ Finset.univ.erase i, f j (ω j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [f, hne]
    rw [hHead, ← hTail]
    ring
  calc ∑ ω : ∀ j : Fin n, A j, (∏ j : Fin n, (ν j).w (ω j)) * g (ω i)
      = ∑ ω : ∀ j : Fin n, A j, ∏ j : Fin n, f j (ω j) :=
        Finset.sum_congr rfl fun ω _ => hpoint ω
    _ = ∏ j : Fin n, ∑ a : A j, f j a := (Fintype.prod_sum f).symm
    _ = (∑ a : A i, f i a) * ∏ j ∈ Finset.univ.erase i, ∑ a : A j, f j a :=
        (Finset.mul_prod_erase Finset.univ (fun j => ∑ a : A j, f j a) (Finset.mem_univ i)).symm
    _ = (∑ a : A i, (ν i).w a * g a) * ∏ j ∈ Finset.univ.erase i, (1 : ℝ) := by
        congr 1
        · refine Finset.sum_congr rfl fun a _ => by simp [f]
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [f, hne, (ν j).sumEqOne]
    _ = ∑ a : A i, (ν i).w a * g a := by rw [Finset.prod_const_one, mul_one]

/-- On a finite product space, any observable that ignores coordinate `i` factorizes against
any observable depending only on coordinate `i`. -/
theorem expectProductFactorize {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (ν : ∀ i : Fin n, FinDist (A i)) (i : Fin n)
    (u : (∀ j : Fin n, A j) → ℝ)
    (hu : ∀ ω₁ ω₂, (∀ j, j ≠ i → ω₁ j = ω₂ j) → u ω₁ = u ω₂)
    (g : A i → ℝ) :
    expect (productDist ν) (fun ω => u ω * g (ω i)) =
      expect (productDist ν) u * expect (productDist ν) (fun ω => g (ω i)) := by
  let e : (∀ j : Fin n, A j) ≃ A i × (∀ j : {j : Fin n // j ≠ i}, A j.1) :=
    { toFun := fun ω => (ω i, fun j => ω j.1)
      invFun := fun p j => if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
      left_inv := fun ω => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨a, r⟩ => by
        refine Prod.ext (by simp) ?_
        funext ⟨j, hj⟩
        simp [hj] }
  have hAt : ∀ (a : A i) (r : ∀ j : {j : Fin n // j ≠ i}, A j.1),
      e.symm (a, r) i = a := fun a r => by
    simp [e]
  have hNe : ∀ (a : A i) (r : ∀ j : {j : Fin n // j ≠ i}, A j.1)
      (j : Fin n) (hj : j ≠ i), e.symm (a, r) j = r ⟨j, hj⟩ := fun a r j hj => by
    simp [e, hj]
  have hSplitWeight : ∀ (a : A i) (r : ∀ j : {j : Fin n // j ≠ i}, A j.1),
      (productDist ν).w (e.symm (a, r)) =
        (ν i).w a * ∏ j : {j : Fin n // j ≠ i}, (ν j.1).w (r j) := by
    intro a r
    change ∏ j : Fin n, (ν j).w (e.symm (a, r) j) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (ν j).w (e.symm (a, r) j))
          (Finset.mem_univ i), hAt a r]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i)
          (fun j => by simp) (fun j => (ν j).w (e.symm (a, r) j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hNe a r j.1 j.2]
  have hUConst : ∀ (a₁ a₂ : A i) (r : ∀ j : {j : Fin n // j ≠ i}, A j.1),
      u (e.symm (a₁, r)) = u (e.symm (a₂, r)) := by
    intro a₁ a₂ r
    refine hu _ _ fun j hj => ?_
    rw [hNe a₁ r j hj, hNe a₂ r j hj]
  have hFactor : ∀ (h : A i → ℝ),
      expect (productDist ν) (fun ω => u ω * h (ω i)) =
        (∑ r : ∀ j : {j : Fin n // j ≠ i}, A j.1,
          (∏ j : {j : Fin n // j ≠ i}, (ν j.1).w (r j)) *
            (if hA : Nonempty (A i) then u (e.symm (Classical.arbitrary (A i), r)) else 0)) *
        (∑ a : A i, (ν i).w a * h a) := by
    intro h
    by_cases hA : Nonempty (A i)
    · let a₀ : A i := Classical.arbitrary (A i)
      unfold expect
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp_rw [hSplitWeight, hAt]
      rw [Finset.sum_comm]
      calc ∑ r : ∀ j : {j : Fin n // j ≠ i}, A j.1,
            ∑ a : A i,
              ((ν i).w a * ∏ j : {j : Fin n // j ≠ i}, (ν j.1).w (r j)) *
              (u (e.symm (a, r)) * h a)
          = ∑ r : ∀ j : {j : Fin n // j ≠ i}, A j.1,
              ((∏ j : {j : Fin n // j ≠ i}, (ν j.1).w (r j)) * u (e.symm (a₀, r))) *
              (∑ a : A i, (ν i).w a * h a) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [hUConst a a₀ r]
            ring
        _ = (∑ r : ∀ j : {j : Fin n // j ≠ i}, A j.1,
              (∏ j : {j : Fin n // j ≠ i}, (ν j.1).w (r j)) *
                (if hA' : Nonempty (A i) then u (e.symm (Classical.arbitrary (A i), r)) else 0)) *
            (∑ a : A i, (ν i).w a * h a) := by
            rw [← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [dif_pos hA]
    · have hEmpty : IsEmpty (A i) := not_nonempty_iff.mp hA
      have hZero : (1 : ℝ) = 0 := by
        have h1 := (ν i).sumEqOne
        simp [Finset.univ_eq_empty] at h1
      linarith
  have h1 := hFactor g
  have h2 := hFactor (fun _ => (1 : ℝ))
  have hOneSum : ∑ a : A i, (ν i).w a * (1 : ℝ) = 1 := by
    simp [(ν i).sumEqOne]
  rw [hOneSum, mul_one] at h2
  have hLeft : expect (productDist ν) (fun ω => u ω * 1) = expect (productDist ν) u := by
    simp [expect]
  rw [hLeft] at h2
  rw [h1, ← h2, expectProductCoord]
  rfl

/-- Coordinate arrivals on a product space unconditionally satisfy `StageIndependent` for every
threshold `τ`. -/
theorem productStageIndependent {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (ν : ∀ i : Fin n, FinDist (A i)) (val : ∀ i : Fin n, A i → ℝ) (τ : ℝ) :
    StageIndependent (productDist ν) (fun i ω => val i (ω i)) τ := by
  intro i
  let X : Fin n → (∀ j : Fin n, A j) → ℝ := fun j ω => val j (ω j)
  let u : (∀ j : Fin n, A j) → ℝ := fun ω => if neverStoppedBefore X τ i ω then 1 else 0
  have hu : ∀ ω₁ ω₂, (∀ j, j ≠ i → ω₁ j = ω₂ j) → u ω₁ = u ω₂ := by
    intro ω₁ ω₂ hEq
    dsimp [u, neverStoppedBefore, X]
    have hIff : (∀ j : Fin n, j < i → val j (ω₁ j) < τ) ↔
        (∀ j : Fin n, j < i → val j (ω₂ j) < τ) := by
      constructor <;> intro h j hj
      · rw [← hEq j (ne_of_lt hj)]; exact h j hj
      · rw [hEq j (ne_of_lt hj)]; exact h j hj
    by_cases h1 : ∀ j : Fin n, j < i → val j (ω₁ j) < τ
    · rw [if_pos h1, if_pos (hIff.mp h1)]
    · rw [if_neg h1, if_neg (mt hIff.mpr h1)]
  have hRewrite :
      expect (productDist ν) (fun ω =>
        if neverStoppedBefore X τ i ω then posPart (X i ω - τ) else 0) =
      expect (productDist ν) (fun ω => u ω * posPart (val i (ω i) - τ)) := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp [u, X]
    split_ifs <;> ring
  have hProb : expect (productDist ν) u = prob (productDist ν) (neverStoppedBefore X τ i) := by
    have h := expectIndicatorConst (productDist ν) (neverStoppedBefore X τ i) 1
    simpa [u] using h
  rw [hRewrite, expectProductFactorize ν i u hu (fun a => posPart (val i a - τ)), hProb]

/-- Unconditional static-threshold prophet inequality on any finite product space of independent
nonnegative arrivals. -/
theorem productProphetHalfBound {n : ℕ} {A : Fin n → Type*} [∀ i, Fintype (A i)]
    (ν : ∀ i : Fin n, FinDist (A i)) (val : ∀ i : Fin n, A i → ℝ)
    (hVal : ∀ i a, 0 ≤ val i a) :
    (1 / 2 : ℝ) * expect (productDist ν) (prophetMax (fun i ω => val i (ω i))) ≤
      expect (productDist ν)
        (stopValue (fun i ω => val i (ω i))
          (expect (productDist ν) (prophetMax (fun i ω => val i (ω i))) / 2)) :=
  prophetHalfThresholdBound (productDist ν) (fun i ω => val i (ω i))
    (fun i ω => hVal i (ω i))
    (productStageIndependent ν val _)

end ProductSpace

/-! ## 3. Sharp `1 / 2` Almighty-Adversary Ceiling -/

section SharpCeiling

/-- Two-outcome distribution for the sharp 2-stage prophet ceiling instance:
`true` with probability `ε`, `false` with probability `1 - ε`. -/
def twoStageDist (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) : FinDist Bool where
  w b := if b then ε else 1 - ε
  nonneg b := by
    cases b
    · dsimp; linarith
    · dsimp; linarith
  sumEqOne := by
    simp

/-- Two-stage arrival process: stage 0 deterministically presents `1`; stage 1 presents `1 / ε`
on `true` (probability `ε`) and `0` on `false` (probability `1 - ε`). -/
noncomputable def twoStageX (ε : ℝ) : Fin 2 → Bool → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, true => 1 / ε
  | ⟨1, _⟩, false => 0

theorem twoStageXNonneg (ε : ℝ) (hε0 : 0 < ε) (i : Fin 2) (b : Bool) :
    0 ≤ twoStageX ε i b := by
  fin_cases i
  · dsimp [twoStageX]; norm_num
  · cases b
    · dsimp [twoStageX]; norm_num
    · dsimp [twoStageX]; positivity

theorem twoStageProphetMaxTrue {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    prophetMax (twoStageX ε) true = 1 / ε := by
  have h1 : (1 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    linarith
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  unfold prophetMax
  rw [dif_pos hne]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun i _ => ?_
    fin_cases i
    · exact h1
    · exact le_rfl
  · calc (1 / ε) = twoStageX ε 1 true := rfl
      _ ≤ Finset.univ.sup' hne (fun i => twoStageX ε i true) :=
        Finset.le_sup' (fun i => twoStageX ε i true) (Finset.mem_univ 1)

theorem twoStageProphetMaxFalse (ε : ℝ) :
    prophetMax (twoStageX ε) false = 1 := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  unfold prophetMax
  rw [dif_pos hne]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun i _ => ?_
    fin_cases i
    · exact le_rfl
    · dsimp [twoStageX]; norm_num
  · calc (1 : ℝ) = twoStageX ε 0 false := rfl
      _ ≤ Finset.univ.sup' hne (fun i => twoStageX ε i false) :=
        Finset.le_sup' (fun i => twoStageX ε i false) (Finset.mem_univ 0)

/-- Exact prophet expectation on the 2-stage ceiling instance: `E[M] = 2 - ε`. -/
theorem twoStageProphetExpect {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    expect (twoStageDist ε hε0 hε1) (prophetMax (twoStageX ε)) = 2 - ε := by
  unfold expect twoStageDist
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [twoStageProphetMaxTrue hε0 hε1, twoStageProphetMaxFalse ε]
  have hne : ε ≠ 0 := ne_of_gt hε0
  field_simp [hne]
  ring

/-- Expected reward of a causal (possibly randomized) online stopping rule on the 2-stage
instance that accepts stage 0 with probability `p ∈ [0, 1]` and, upon declining stage 0,
accepts stage-1 outcome `b` with probability `q b ∈ [0, 1]`. -/
noncomputable def causalTwoStageGeneralReward (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (p : ℝ) (q : Bool → ℝ) : ℝ :=
  expect (twoStageDist ε hε0 hε1) fun b =>
    p * twoStageX ε 0 b + (1 - p) * q b * twoStageX ε 1 b

/-- Expected reward of a causal rule that accepts stage 0 with probability `p ∈ [0, 1]` and
always accepts stage 1 if reached (`q ≡ 1`). -/
noncomputable def causalTwoStageReward (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (p : ℝ) : ℝ :=
  causalTwoStageGeneralReward ε hε0 hε1 p (fun _ => 1)

/-- **Sharp `1 / 2` Almighty-Adversary Ceiling (`prophetHalfCeilingWitness`):**
on the explicit 2-stage instance with parameter `ε ∈ (0, 1)`:
1. The omniscient prophet achieves `E[M] = 2 - ε`.
2. Every causal stopping rule accepting stage 0 with probability `p ∈ [0, 1]` and stage 1 with
   `q ≡ 1` achieves exact expected reward `1`, hence competitive ratio `1 / (2 - ε)`.
3. More generally, any randomized causal stopping rule with `p ∈ [0, 1]` and `q b ∈ [0, 1]`
   achieves expected reward at most `1`, hence competitive ratio at most `1 / (2 - ε)`. -/
theorem prophetHalfCeilingWitness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    expect (twoStageDist ε hε0 hε1) (prophetMax (twoStageX ε)) = 2 - ε ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      causalTwoStageReward ε hε0 hε1 p = 1 ∧
      causalTwoStageReward ε hε0 hε1 p /
        expect (twoStageDist ε hε0 hε1) (prophetMax (twoStageX ε)) = 1 / (2 - ε)) ∧
    (∀ (p : ℝ) (q : Bool → ℝ), 0 ≤ p → p ≤ 1 → (∀ b, 0 ≤ q b ∧ q b ≤ 1) →
      causalTwoStageGeneralReward ε hε0 hε1 p q ≤ 1 ∧
      causalTwoStageGeneralReward ε hε0 hε1 p q /
        expect (twoStageDist ε hε0 hε1) (prophetMax (twoStageX ε)) ≤ 1 / (2 - ε)) := by
  have hM : expect (twoStageDist ε hε0 hε1) (prophetMax (twoStageX ε)) = 2 - ε :=
    twoStageProphetExpect hε0 hε1
  have hMpos : 0 < 2 - ε := by linarith
  have hne : ε ≠ 0 := ne_of_gt hε0
  have hGen : ∀ (p : ℝ) (q : Bool → ℝ),
      causalTwoStageGeneralReward ε hε0 hε1 p q = p + (1 - p) * q true := by
    intro p q
    unfold causalTwoStageGeneralReward expect twoStageDist twoStageX
    rw [Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    field_simp [hne]
    ring
  refine ⟨hM, ?_, ?_⟩
  · intro p _ _
    have hEq : causalTwoStageReward ε hε0 hε1 p = 1 := by
      unfold causalTwoStageReward
      rw [hGen p (fun _ => 1)]
      ring
    exact ⟨hEq, by rw [hEq, hM]⟩
  · intro p q hp0 hp1 hq
    have hLe : causalTwoStageGeneralReward ε hε0 hε1 p q ≤ 1 := by
      rw [hGen p q]
      have h1p : 0 ≤ 1 - p := by linarith
      have hqt : q true ≤ 1 := (hq true).2
      nlinarith
    refine ⟨hLe, ?_⟩
    rw [hM]
    exact div_le_div_of_nonneg_right hLe (le_of_lt hMpos)

/-- **Impossibility of any universal competitive ratio strictly above `1 / 2`:**
for every `c > 1 / 2`, there exists an explicit `ε ∈ (0, 1)` such that every causal online
stopping rule on `twoStageX ε` achieves strictly less than `c * E[M]`. -/
theorem noUniversalRatioAboveHalf {c : ℝ} (hc : (1 / 2 : ℝ) < c) :
    ∃ (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1),
      ∀ (p : ℝ) (q : Bool → ℝ), 0 ≤ p → p ≤ 1 → (∀ b, 0 ≤ q b ∧ q b ≤ 1) →
        causalTwoStageGeneralReward ε hε0 hε1 p q <
          c * expect (twoStageDist ε hε0 hε1) (prophetMax (twoStageX ε)) := by
  set δ : ℝ := c - 1 / 2 with hδDef
  have hδ : 0 < δ := by linarith
  set ε : ℝ := min (1 / 2 : ℝ) δ with hεDef
  have hε0 : 0 < ε := lt_min (by norm_num) hδ
  have hεHalf : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε < 1 := by linarith
  have hεLeδ : ε ≤ δ := min_le_right _ _
  refine ⟨ε, hε0, hε1, fun p q hp0 hp1 hq => ?_⟩
  obtain ⟨hM, _, hBound⟩ := prophetHalfCeilingWitness hε0 hε1
  have hLe1 : causalTwoStageGeneralReward ε hε0 hε1 p q ≤ 1 := (hBound p q hp0 hp1 hq).1
  rw [hM]
  have hStrict : 1 < c * (2 - ε) := by
    have hcEq : c = 1 / 2 + δ := by linarith
    rw [hcEq]
    nlinarith
  linarith

end SharpCeiling

/-! ## 4. One-Sample Threshold Calibration vs. Zero-Sample Scale-Blind Stopping -/

section OneSampleCalibration

/-- Uniform distribution on `Bool` (`1 / 2` on `true`, `1 / 2` on `false`). -/
noncomputable def uniformBoolDist : FinDist Bool where
  w _ := 1 / 2
  nonneg _ := by norm_num
  sumEqOne := by simp

/-- Independent pair distribution for `(sample, live)` draws from `uniformBoolDist`. -/
noncomputable def sampleLiveDist : FinDist (Bool × Bool) where
  w _ := 1 / 4
  nonneg _ := by norm_num
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp
    norm_num

/-- Unknown-scale 2-stage stochastic arrival family parameterized by gap `K` and scale `c`:
stage 0 deterministically presents `c`; stage 1 presents `2 * K * c` on `true` (prob `1 / 2`)
and `0` on `false` (prob `1 / 2`). -/
def scaledTwoStageX (K c : ℝ) : Fin 2 → Bool → ℝ
  | ⟨0, _⟩, _ => c
  | ⟨1, _⟩, true => 2 * K * c
  | ⟨1, _⟩, false => 0

theorem scaledTwoStageProphetMaxTrue {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    prophetMax (scaledTwoStageX K c) true = 2 * K * c := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  unfold prophetMax
  rw [dif_pos hne]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun i _ => ?_
    fin_cases i
    · dsimp [scaledTwoStageX]; nlinarith
    · exact le_rfl
  · calc (2 * K * c) = scaledTwoStageX K c 1 true := rfl
      _ ≤ Finset.univ.sup' hne (fun i => scaledTwoStageX K c i true) :=
        Finset.le_sup' (fun i => scaledTwoStageX K c i true) (Finset.mem_univ 1)

theorem scaledTwoStageProphetMaxFalse {K c : ℝ} (hc : 0 < c) :
    prophetMax (scaledTwoStageX K c) false = c := by
  have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  unfold prophetMax
  rw [dif_pos hne]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun i _ => ?_
    fin_cases i
    · exact le_rfl
    · dsimp [scaledTwoStageX]; linarith
  · calc c = scaledTwoStageX K c 0 false := rfl
      _ ≤ Finset.univ.sup' hne (fun i => scaledTwoStageX K c i false) :=
        Finset.le_sup' (fun i => scaledTwoStageX K c i false) (Finset.mem_univ 0)

/-- Exact prophet expectation on `scaledTwoStageX K c`: `E[M_c] = c * (K + 1 / 2)`. -/
theorem scaledTwoStageProphetExpect {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    expect uniformBoolDist (prophetMax (scaledTwoStageX K c)) = c * (K + 1 / 2) := by
  unfold expect uniformBoolDist
  rw [Fintype.sum_bool, scaledTwoStageProphetMaxTrue hK hc, scaledTwoStageProphetMaxFalse hc]
  ring

/-- **Zero-sample fixed-threshold failure:** for any gap `K > 2` and ANY fixed zero-sample
threshold `τ : ℝ`, there exists an adversarial scale `c ∈ {1, 2 * K + 1}` on which the
static-threshold rule `stopValue (scaledTwoStageX K c) τ` achieves competitive ratio strictly
less than `1 / K`. -/
theorem zeroSampleFixedThresholdFails {K : ℝ} (hK : 2 < K) (τ : ℝ) :
    ∃ c : ℝ, (c = 1 ∨ c = 2 * K + 1) ∧ 0 < c ∧
      expect uniformBoolDist (stopValue (scaledTwoStageX K c) τ) /
        expect uniformBoolDist (prophetMax (scaledTwoStageX K c)) < 1 / K := by
  have hK1 : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  by_cases hτ : τ ≤ 2 * K + 1
  · refine ⟨2 * K + 1, Or.inr rfl, by linarith, ?_⟩
    set c : ℝ := 2 * K + 1 with hcDef
    have hcPos : 0 < c := by linarith
    have hStop0 : ∀ b : Bool, stopsAtStage (scaledTwoStageX K c) τ 0 b := by
      intro b
      refine ⟨fun j hj => ?_, hτ⟩
      exact absurd hj (Fin.not_lt_zero j)
    have hVal : ∀ b : Bool, stopValue (scaledTwoStageX K c) τ b = c := fun b =>
      stopValueOfStopsAt (scaledTwoStageX K c) τ (hStop0 b)
    have hExp : expect uniformBoolDist (stopValue (scaledTwoStageX K c) τ) = c := by
      calc expect uniformBoolDist (stopValue (scaledTwoStageX K c) τ)
          = expect uniformBoolDist (fun _ => c) := by
            unfold expect
            exact Finset.sum_congr rfl fun b _ => by rw [hVal b]
        _ = c := expectConst uniformBoolDist c
    rw [hExp, scaledTwoStageProphetExpect hK1 hcPos]
    have hDenPos : 0 < c * (K + 1 / 2) := by positivity
    rw [div_lt_div_iff₀ hDenPos hKpos]
    nlinarith
  · push Not at hτ
    refine ⟨1, Or.inl rfl, by norm_num, ?_⟩
    have hNever : ∀ b : Bool, neverStops (scaledTwoStageX K 1) τ b := by
      intro b i
      fin_cases i
      · dsimp [scaledTwoStageX]; linarith
      · cases b
        · dsimp [scaledTwoStageX]; linarith
        · dsimp [scaledTwoStageX]; linarith
    have hVal : ∀ b : Bool, stopValue (scaledTwoStageX K 1) τ b = 0 := fun b =>
      stopValueOfNeverStops (scaledTwoStageX K 1) τ (hNever b)
    have hExp : expect uniformBoolDist (stopValue (scaledTwoStageX K 1) τ) = 0 := by
      unfold expect
      refine Finset.sum_eq_zero fun b _ => by rw [hVal b, mul_zero]
    rw [hExp, zero_div]
    positivity

/-- One-sample threshold stopping value: draw one independent sample `ωSample` from the same
distribution, set `τ := prophetMax X ωSample`, and run `stopValue X τ` on the live draw `ωLive`. -/
noncomputable def oneSampleStopValue {n : ℕ} {Ω : Type*}
    (X : Fin n → Ω → ℝ) (p : Ω × Ω) : ℝ :=
  stopValue X (prophetMax X p.1) p.2

/-- Exact expected reward of the one-sample threshold rule on `scaledTwoStageX K c`:
`E[Alg_1sample] = c * (K + 1) / 2` for every scale `c > 0` and gap `K ≥ 1`. -/
theorem oneSampleThresholdExpect {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    expect sampleLiveDist (oneSampleStopValue (scaledTwoStageX K c)) = c * (K + 1) / 2 := by
  have hTT : oneSampleStopValue (scaledTwoStageX K c) (true, true) = 2 * K * c := by
    unfold oneSampleStopValue
    rw [scaledTwoStageProphetMaxTrue hK hc]
    have hStop1 : stopsAtStage (scaledTwoStageX K c) (2 * K * c) 1 true := by
      refine ⟨fun j hj => ?_, le_rfl⟩
      fin_cases j
      · dsimp [scaledTwoStageX]; nlinarith
      · exact absurd hj (lt_irrefl _)
    exact stopValueOfStopsAt (scaledTwoStageX K c) (2 * K * c) hStop1
  have hTF : oneSampleStopValue (scaledTwoStageX K c) (true, false) = 0 := by
    unfold oneSampleStopValue
    rw [scaledTwoStageProphetMaxTrue hK hc]
    have hNever : neverStops (scaledTwoStageX K c) (2 * K * c) false := by
      intro i
      fin_cases i
      · dsimp [scaledTwoStageX]; nlinarith
      · dsimp [scaledTwoStageX]; nlinarith
    exact stopValueOfNeverStops (scaledTwoStageX K c) (2 * K * c) hNever
  have hFT : oneSampleStopValue (scaledTwoStageX K c) (false, true) = c := by
    unfold oneSampleStopValue
    rw [scaledTwoStageProphetMaxFalse hc]
    have hStop0 : stopsAtStage (scaledTwoStageX K c) c 0 true := by
      refine ⟨fun j hj => ?_, le_rfl⟩
      exact absurd hj (Fin.not_lt_zero j)
    exact stopValueOfStopsAt (scaledTwoStageX K c) c hStop0
  have hFF : oneSampleStopValue (scaledTwoStageX K c) (false, false) = c := by
    unfold oneSampleStopValue
    rw [scaledTwoStageProphetMaxFalse hc]
    have hStop0 : stopsAtStage (scaledTwoStageX K c) c 0 false := by
      refine ⟨fun j hj => ?_, le_rfl⟩
      exact absurd hj (Fin.not_lt_zero j)
    exact stopValueOfStopsAt (scaledTwoStageX K c) c hStop0
  unfold expect sampleLiveDist
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hTT, hTF, hFT, hFF]
  ring

/-- **One-sample threshold strictly beats `(1 / 2) * E[M]` across all scales `c > 0`:**
on `scaledTwoStageX K c`, drawing one independent sample achieves exact expected value
`c * (K + 1) / 2 > (1 / 2) * E[M_c]` (with strict margin `c / 4 > 0`) for every `c > 0`
and `K ≥ 1`. -/
theorem oneSampleThresholdBeatsHalf {K c : ℝ} (hK : 1 ≤ K) (hc : 0 < c) :
    (1 / 2 : ℝ) * expect uniformBoolDist (prophetMax (scaledTwoStageX K c)) <
      expect sampleLiveDist (oneSampleStopValue (scaledTwoStageX K c)) := by
  rw [scaledTwoStageProphetExpect hK hc, oneSampleThresholdExpect hK hc]
  nlinarith

/-- **One-Sample Threshold Beats Zero-Sample Scale-Blind Stopping
(`oneSampleBeatsZeroSampleWitness`):**
for every gap `K > 2`:
1. Every zero-sample fixed threshold `τ : ℝ` suffers competitive ratio `< 1 / K` on at least one
   scale `c ∈ {1, 2 * K + 1}`.
2. By contrast, the one-sample threshold rule achieves `E[Alg_1sample] > (1 / 2) * E[M_c]`
   uniformly across every scale `c > 0`. -/
theorem oneSampleBeatsZeroSampleWitness {K : ℝ} (hK : 2 < K) :
    (∀ τ : ℝ, ∃ c : ℝ, (c = 1 ∨ c = 2 * K + 1) ∧ 0 < c ∧
      expect uniformBoolDist (stopValue (scaledTwoStageX K c) τ) /
        expect uniformBoolDist (prophetMax (scaledTwoStageX K c)) < 1 / K) ∧
    (∀ c : ℝ, 0 < c →
      (1 / 2 : ℝ) * expect uniformBoolDist (prophetMax (scaledTwoStageX K c)) <
        expect sampleLiveDist (oneSampleStopValue (scaledTwoStageX K c))) :=
  ⟨fun τ => zeroSampleFixedThresholdFails hK τ,
   fun _ hc => oneSampleThresholdBeatsHalf (by linarith) hc⟩

/-! ### Finite-Prefix Split & Multi-Stage Dumb-Baseline Calibration -/

/-- Minimal 2-stage scaled instance carrying stage-0 value `stage0` and stage-1 multiplier
`terminalMult` (so stage 1 is `terminalMult * stage0` with probability `1 / 2` and `0` otherwise). -/
structure TwoStageInstance where
  stage0 : ℝ
  terminalMult : ℝ

/-- Stage-0 prefix read before stage 1 arrives (constant across horizons `t`). -/
def stageZeroPrefix (_t : Nat) (inst : TwoStageInstance) : ℝ := inst.stage0

/-- Admitted positive-scale class of 2-stage instances. -/
def AdmittedInstance (inst : TwoStageInstance) : Prop :=
  0 < inst.stage0 ∧ 0 ≤ inst.terminalMult

/-- Arrival values of a `TwoStageInstance`. -/
def instanceX (inst : TwoStageInstance) : Fin 2 → Bool → ℝ
  | ⟨0, _⟩, _ => inst.stage0
  | ⟨1, _⟩, true => inst.terminalMult * inst.stage0
  | ⟨1, _⟩, false => 0

/-- Expected prophet maximum for a 2-stage instance under `uniformBoolDist`. -/
noncomputable def instanceProphetExpect (inst : TwoStageInstance) : ℝ :=
  expect uniformBoolDist (prophetMax (instanceX inst))

/-- Predicate that stopping immediately at stage 0 achieves at least half of the prophet. -/
def StageZeroHalfCompetitive (inst : TwoStageInstance) : Prop :=
  (1 / 2 : ℝ) * instanceProphetExpect inst ≤ inst.stage0

/-- **Exact `FiniteLog.PrefixSplit` for zero-sample stage-0 observation:**
at any scale `c > 0` and any `K > 2`, the front-loaded instance `(c, 0)` and the back-loaded
instance `(c, 2 * K)` share the exact same stage-0 prefix `c`, yet stopping at stage 0 is
`1 / 2`-competitive on the first and fails on the second. Hence no stage-0 prefix decoder is
exact (`splitRefutesExactCert`), and every sound stage-0 alarm stays silent on the back-loaded
instance (`splitPassesBad`). -/
theorem zeroSamplePrefixSplit {K c : ℝ} (hK : 2 < K) (hc : 0 < c) :
    PrefixSplit stageZeroPrefix AdmittedInstance StageZeroHalfCompetitive 0 ∧
    ¬ ExactPrefixCert stageZeroPrefix AdmittedInstance StageZeroHalfCompetitive 0 ∧
    (∀ alarm : ℝ → Bool,
      SoundAlarm stageZeroPrefix AdmittedInstance StageZeroHalfCompetitive 0 alarm →
      ∃ b, AdmittedInstance b ∧ ¬ StageZeroHalfCompetitive b ∧
        alarm (stageZeroPrefix 0 b) = false) := by
  let g : TwoStageInstance := ⟨c, 0⟩
  let b : TwoStageInstance := ⟨c, 2 * K⟩
  have hgAdm : AdmittedInstance g := ⟨hc, le_rfl⟩
  have hbAdm : AdmittedInstance b := ⟨hc, by linarith⟩
  have hGood : StageZeroHalfCompetitive g := by
    unfold StageZeroHalfCompetitive instanceProphetExpect expect uniformBoolDist
    rw [Fintype.sum_bool]
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    have hMax : ∀ x : Bool, prophetMax (instanceX g) x = c := by
      intro x
      unfold prophetMax
      rw [dif_pos hne]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hne _ fun i _ => ?_
        fin_cases i
        · exact le_rfl
        · cases x <;> dsimp [instanceX, g] <;> linarith
      · calc c = instanceX g 0 x := rfl
          _ ≤ Finset.univ.sup' hne (fun i => instanceX g i x) :=
            Finset.le_sup' (fun i => instanceX g i x) (Finset.mem_univ 0)
    rw [hMax true, hMax false]
    linarith
  have hBad : ¬ StageZeroHalfCompetitive b := by
    unfold StageZeroHalfCompetitive instanceProphetExpect
    have hEq : instanceX b = scaledTwoStageX K c := by
      funext i y
      fin_cases i
      · rfl
      · cases y <;> rfl
    rw [hEq, scaledTwoStageProphetExpect (by linarith) hc]
    nlinarith
  have hSplit : PrefixSplit stageZeroPrefix AdmittedInstance StageZeroHalfCompetitive 0 :=
    ⟨g, b, hgAdm, hbAdm, rfl, hGood, hBad⟩
  exact ⟨hSplit, splitRefutesExactCert hSplit, fun alarm hS => splitPassesBad hSplit alarm hS⟩

/-- **Multi-stage dumb-baseline calibration (`uniformRandomStageRatioBound`):**
on `n` stages (`n ≥ 1`) with a single positive reward `c > 0` at the final stage `n - 1`
(and `0` at earlier stages), blind uniform-random stage selection collects only `c / n`
(competitive ratio `1 / n`), whereas the one-sample threshold rule with threshold `M(Y) = c`
collects the full reward `c` (competitive ratio `1`). -/
theorem uniformRandomStageRatioBound {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    let X : Fin n → Unit → ℝ := fun i _ => if i.1 + 1 = n then c else 0
    (∑ i : Fin n, (1 / (n : ℝ)) * X i ()) = c / (n : ℝ) ∧
    prophetMax X () = c ∧
    oneSampleStopValue X ((), ()) = c := by
  intro X
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hLastEq : lastIdx.1 + 1 = n := Nat.sub_add_cancel hn
  have hOnlyLast : ∀ i : Fin n, i.1 + 1 = n ↔ i = lastIdx := by
    intro i
    constructor
    · intro hi
      ext
      dsimp [lastIdx]
      omega
    · intro hi
      rw [hi]
      exact hLastEq
  have hSum : (∑ i : Fin n, (1 / (n : ℝ)) * X i ()) = c / (n : ℝ) := by
    rw [Finset.sum_eq_single lastIdx]
    · dsimp [X]
      rw [if_pos hLastEq]
      ring
    · intro i _ hne
      dsimp [X]
      rw [if_neg (mt (hOnlyLast i).mp hne), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ lastIdx) h
  have hMax : prophetMax X () = c := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨lastIdx, Finset.mem_univ lastIdx⟩
    unfold prophetMax
    rw [dif_pos hne]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hne _ fun i _ => ?_
      dsimp [X]
      split_ifs <;> linarith
    · calc c = X lastIdx () := by dsimp [X]; rw [if_pos hLastEq]
        _ ≤ Finset.univ.sup' hne (fun i => X i ()) :=
          Finset.le_sup' (fun i => X i ()) (Finset.mem_univ lastIdx)
  have hOneSample : oneSampleStopValue X ((), ()) = c := by
    unfold oneSampleStopValue
    rw [hMax]
    have hStopLast : stopsAtStage X c lastIdx () := by
      refine ⟨fun j hj => ?_, ?_⟩
      · have hne : j ≠ lastIdx := ne_of_lt hj
        dsimp [X]
        rw [if_neg (mt (hOnlyLast j).mp hne)]
        exact hc
      · dsimp [X]
        rw [if_pos hLastEq]
    calc stopValue X c () = X lastIdx () := stopValueOfStopsAt X c hStopLast
      _ = c := by dsimp [X]; rw [if_pos hLastEq]
  exact ⟨hSum, hMax, hOneSample⟩

end OneSampleCalibration

/-! ## 5. Concrete `独 ⊭`: Risk-Stance Underdetermination on the Prophet Ceiling -/

section NormativeUnderdetermination

/-- Descriptive record for the 2-stage prophet ceiling instance paired with a causal stage-0
acceptance probability `p ∈ [0, 1]`. -/
structure TwoStageRecord where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  p : ℝ
  hp0 : 0 ≤ p
  hp1 : p ≤ 1

/-- Descriptive optimality law of the 2-stage prophet instance paired with a binary stopping-risk
stance (`true` = guaranteed stage-0 return, `false` = terminal-upside gamble): the expected
causal reward is `1` and the prophet value is `2 - ε`, independent of the stance parameter. -/
def twoStageDescriptiveLaw (d : TwoStageRecord) (_stance : Bool) : Prop :=
  causalTwoStageReward d.ε d.hε0 d.hε1 d.p = 1 ∧
  expect (twoStageDist d.ε d.hε0 d.hε1) (prophetMax (twoStageX d.ε)) = 2 - d.ε

/-- **Concrete `独 ⊭` (`onlineStoppingNormativeUnderdetermined`):**
the descriptive 2-stage prophet optimality law is parameter-independent (`Boundaries.ParamIndep`)
with respect to the binary stopping-risk stance (`Bool`), admits a concrete satisfiable witness,
and refutes entailment of both opposing stances (`stance = true` and `stance = false`). -/
theorem onlineStoppingNormativeUnderdetermined :
    ParamIndep twoStageDescriptiveLaw ∧
    (∃ d : TwoStageRecord, twoStageDescriptiveLaw d true ∧ twoStageDescriptiveLaw d false) ∧
    ¬ (∀ d v, twoStageDescriptiveLaw d v → v = true) ∧
    ¬ (∀ d v, twoStageDescriptiveLaw d v → v = false) := by
  have hInd : ParamIndep twoStageDescriptiveLaw :=
    paramIndepOfDynamics (fun d : TwoStageRecord =>
      causalTwoStageReward d.ε d.hε0 d.hε1 d.p = 1 ∧
      expect (twoStageDist d.ε d.hε0 d.hε1) (prophetMax (twoStageX d.ε)) = 2 - d.ε)
  let d₀ : TwoStageRecord :=
    ⟨1 / 2, by norm_num, by norm_num, 1 / 2, by norm_num, by norm_num⟩
  have hWit : twoStageDescriptiveLaw d₀ true := by
    obtain ⟨hM, hCausal, _⟩ := prophetHalfCeilingWitness d₀.hε0 d₀.hε1
    exact ⟨(hCausal d₀.p d₀.hp0 d₀.hp1).1, hM⟩
  have hRival : twoStageDescriptiveLaw d₀ false ∧ ¬ (false = true) :=
    hInd.admitsRival (Target := fun v => v = true) hWit (by decide)
  exact ⟨hInd,
    ⟨d₀, hWit, hRival.1⟩,
    hInd.cannotEntail (Target := fun v => v = true) hWit (v₀ := false) (by decide),
    hInd.cannotEntail (Target := fun v => v = false) hWit (v₀ := true) (by decide)⟩

end NormativeUnderdetermination

end Dao.Analysis.Decision.OnlineProphetStopping
