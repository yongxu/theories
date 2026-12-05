import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Becoming.EvaluativeIndependence
import AestheticCognitionMirror.FrustrationGluingCore
import HarmonyAesthetics.HarmonyPhaseTransitions

/-!
# Arbitrary-Length Cycle Holonomy, the Wolf Dichotomy, and the Interpolation Dead Zone (`FrustrationPhaseBridge`)

Mathlib L2 bridge of HA2 Track 3 (standard Lean axioms `{propext, Classical.choice, Quot.sound}`,
no custom axiom). HA1 proved, for twelve fifths and the Pythagorean comma, that some step must carry
at least a twelfth of the comma, that equal temperament attains it, and that eleven pure fifths
leave one wolf carrying all of it (`HarmonyAestheticsDynamics.temperament_minimax_lower_bound`,
`equal_temperament_attains_minimax`, `wolf_fifth_concentration_tradeoff`). Nothing in those proofs
uses twelve or the comma. This module states them for every cycle length and every real holonomy,
and adds what a frustrated system does to the average of two of its compromises.

* **§1 Cycle holonomy minimax and the wolf dichotomy.** For a cycle of `L` edges whose step errors
  must sum to the holonomy `h`: some edge carries at least `|h| / L`
  (`cycle_holonomy_exists_edge_ge`, `cycle_holonomy_minimax_lower_bound`); the equal spread
  attains it (`equalSpread_closes`, `equalSpread_worstEdgeError`), so `|h| / L` is the least
  attainable worst-edge error (`cycle_minimax_value_isLeast`); and keeping every edge but one pure
  forces that one to carry all of `h`, `L` times the minimax value
  (`wolf_edge_absorbs_holonomy`). The four are joined in
  `general_cycle_holonomy_minimax_and_wolf_dichotomy`, and HA1's three statements are its case
  `L = 12`, `h = pythagoreanComma` (`pythagorean_twelve_cycle_as_holonomy_case`).
* **§2 The interpolation dead zone.** The frustrated triangle of `FrustrationGluingCore`, with
  one voice pinned and the other two relaxed to real values, has the bilinear frustration
  `triangleFrustration p = 1 + (1 - p.1) * (1 - p.2) / 2`: its value at hard spins is the discrete
  count of unmet edges (`triangleFrustration_hard_spin_eq_discrete`), it never falls below one
  where both coordinates are at most one (`triangleFrustration_floor`), and it equals one exactly
  on the two lines `p.1 = 1` and `p.2 = 1` (`triangleFrustration_eq_floor_iff`): an L-shaped
  valley. Two optimal compromises on different arms of the valley have every strict convex
  combination strictly worse than both, the midpoint worst
  (`frustrated_pareto_interpolation_dead_zone`); the midpoint is Pareto-dominated on the three
  bond objectives while both endpoints are Pareto-optimal in the box
  (`interpolation_midpoint_pareto_dominated`, `compromise_endpoints_pareto_optimal`).
* **§3 Mechanics does not choose.** The closure and minimax facts hold of the equal spread and of
  the wolf tuning alike, and do not depend on which is preferred; so by
  `Becoming.EvaluativeIndependence.Independent.not_entails_dep` they entail neither preference
  (`frustration_mechanics_never_entails_value_selection`).

## Limitations & Failure Walls
What is not proved: (1) the worst-edge (`L∞`) error is the only cost treated; other costs (sum of
squares, weighted intervals, the purity of thirds against fifths) have other optima, and
nothing proved here ranks temperaments by them. (2) The dead zone is proved for one concrete bilinear
surface, the mean-field relaxation of one triangle with one voice pinned; for general graphs the
spike formula tested in the lab is not proved in Lean. The valley is connected through the corner
`(1, 1)`, so the dead zone concerns straight-line averaging, not every path, and the floor fails
outside the box (`triangleFrustration_floor_needs_box`). The dead zone also depends on the pinned
voice: with all three voices free, the first compromise and the global flip of the second differ
in one voice and their average stays on the floor (not stated in Lean; the lab's flat-valley
wall). (3) The step errors are real numbers
summing to a given holonomy; that an actual instrument, style or mind has such a cycle is a
recognition no theorem gives (Non-Entailment 1), and the lab's finite seeds certify nothing beyond
themselves. (4) No ethical or aesthetic preference is derived: §3 proves that the mechanics
entails neither tuning value (Non-Entailment 2).
-/

namespace AestheticCognitionMirrorDynamics

open HarmonyAestheticsDynamics

/-! ## §1. Cycle holonomy minimax and the wolf dichotomy, at every length -/

/-- A cycle with at least two edges has an edge. -/
theorem cycle_pos_of_two_le {L : ℕ} (hL : 2 ≤ L) : 0 < L := by omega

/-- The edges of a cycle with `0 < L` edges are not empty. -/
theorem cycleEdges_nonempty {L : ℕ} (hL : 0 < L) : (Finset.univ : Finset (Fin L)).Nonempty :=
  ⟨⟨0, hL⟩, Finset.mem_univ _⟩

/-- The worst-edge (`L∞`) error of a step-error vector on a cycle of `L` edges. -/
noncomputable def worstEdgeError {L : ℕ} (hL : 0 < L) (e : Fin L → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin L)).sup' (cycleEdges_nonempty hL) (fun i => |e i|)

/-- The equal spread: every edge carries `h / L`. -/
noncomputable def equalSpread (L : ℕ) (h : ℝ) : Fin L → ℝ := fun _ => h / (L : ℝ)

/-- **Some edge carries at least `|h| / L`.** For any step errors on a cycle of `L` edges that
close onto the holonomy `h`, at least one edge has absolute error at least `|h| / L`. -/
theorem cycle_holonomy_exists_edge_ge {L : ℕ} (hL : 0 < L) (h : ℝ) (e : Fin L → ℝ)
    (hSum : ∑ i : Fin L, e i = h) : ∃ i : Fin L, |h| / (L : ℝ) ≤ |e i| := by
  by_contra hAll
  have hLt : ∀ i : Fin L, |e i| < |h| / (L : ℝ) := fun i =>
    not_le.mp (fun hGe => hAll ⟨i, hGe⟩)
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hAbs : |h| ≤ ∑ i : Fin L, |e i| := by
    calc |h| = |∑ i : Fin L, e i| := by rw [hSum]
      _ ≤ ∑ i : Fin L, |e i| := Finset.abs_sum_le_sum_abs e Finset.univ
  have hStrict : ∑ i : Fin L, |e i| < ∑ _i : Fin L, (|h| / (L : ℝ)) := by
    apply Finset.sum_lt_sum
    · intro i _
      exact (hLt i).le
    · exact ⟨⟨0, hL⟩, Finset.mem_univ _, hLt ⟨0, hL⟩⟩
  have hConst : ∑ _i : Fin L, (|h| / (L : ℝ)) = |h| := by
    first
      | (rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_div_cancel₀ _ hLne)
      | (simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
         exact mul_div_cancel₀ _ hLne)
      | (simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
         field_simp)
  linarith

/-- **The minimax lower bound.** The worst-edge error of any closing step-error vector is at least
`|h| / L`. -/
theorem cycle_holonomy_minimax_lower_bound {L : ℕ} (hL : 0 < L) (h : ℝ) (e : Fin L → ℝ)
    (hSum : ∑ i : Fin L, e i = h) : |h| / (L : ℝ) ≤ worstEdgeError hL e := by
  obtain ⟨i, hi⟩ := cycle_holonomy_exists_edge_ge hL h e hSum
  first
    | exact Finset.le_sup'_of_le (fun j => |e j|) (Finset.mem_univ i) hi
    | (unfold worstEdgeError
       exact Finset.le_sup'_of_le (fun j => |e j|) (Finset.mem_univ i) hi)

/-- The equal spread closes onto the holonomy. -/
theorem equalSpread_closes {L : ℕ} (hL : 0 < L) (h : ℝ) :
    ∑ i : Fin L, equalSpread L h i = h := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  show ∑ _i : Fin L, (h / (L : ℝ)) = h
  first
    | (rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact mul_div_cancel₀ _ hLne)
    | (simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
       exact mul_div_cancel₀ _ hLne)
    | (simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
       field_simp)

/-- Every edge of the equal spread has absolute error `|h| / L`. -/
theorem equalSpread_abs {L : ℕ} (hL : 0 < L) (h : ℝ) (i : Fin L) :
    |equalSpread L h i| = |h| / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  show |h / (L : ℝ)| = |h| / (L : ℝ)
  rw [abs_div, abs_of_pos hLpos]

/-- **The equal spread attains the bound.** Its worst-edge error is exactly `|h| / L`. -/
theorem equalSpread_worstEdgeError {L : ℕ} (hL : 0 < L) (h : ℝ) :
    worstEdgeError hL (equalSpread L h) = |h| / (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hEdge : |h / (L : ℝ)| = |h| / (L : ℝ) := by
    rw [abs_div, abs_of_pos hLpos]
  have hConst : worstEdgeError hL (equalSpread L h) = |h / (L : ℝ)| := by
    first
      | exact Finset.sup'_const (cycleEdges_nonempty hL) (|h / (L : ℝ)|)
      | (unfold worstEdgeError equalSpread
         exact Finset.sup'_const (cycleEdges_nonempty hL) (|h / (L : ℝ)|))
      | (unfold worstEdgeError equalSpread
         simp)
  exact hConst.trans hEdge

/-- **The minimax value.** Among all step-error vectors closing onto `h`, the least worst-edge
error is exactly `|h| / L`. -/
theorem cycle_minimax_value_isLeast {L : ℕ} (hL : 0 < L) (h : ℝ) :
    IsLeast {r : ℝ | ∃ e : Fin L → ℝ, ∑ i : Fin L, e i = h ∧ worstEdgeError hL e = r}
      (|h| / (L : ℝ)) := by
  refine ⟨?_, fun r hr => ?_⟩
  · exact ⟨equalSpread L h, equalSpread_closes hL h, equalSpread_worstEdgeError hL h⟩
  · obtain ⟨e, hSum, hWorst⟩ := hr
    rw [← hWorst]
    exact cycle_holonomy_minimax_lower_bound hL h e hSum

/-- **The wolf edge.** If every edge but `i₀` is kept pure and the cycle closes onto `h`, then edge
`i₀` carries all of `h`: its absolute error is `L` times the minimax value, and it is the
worst-edge error. -/
theorem wolf_edge_absorbs_holonomy {L : ℕ} (hL : 0 < L) (h : ℝ) (e : Fin L → ℝ) (i₀ : Fin L)
    (hSum : ∑ i : Fin L, e i = h) (hPure : ∀ i : Fin L, i ≠ i₀ → e i = 0) :
    e i₀ = h ∧ |e i₀| = (L : ℝ) * (|h| / (L : ℝ)) ∧ worstEdgeError hL e = |h| := by
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hOnly : ∑ i : Fin L, e i = e i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hne => hPure i hne)
      (fun hNot => absurd (Finset.mem_univ i₀) hNot)
  have hWolf : e i₀ = h := hOnly.symm.trans hSum
  have hTimes : |e i₀| = (L : ℝ) * (|h| / (L : ℝ)) := by
    rw [hWolf]
    exact (mul_div_cancel₀ _ hLne).symm
  have hEdgeLe : ∀ i : Fin L, |e i| ≤ |h| := by
    intro i
    by_cases hi : i = i₀
    · exact le_of_eq (by rw [hi, hWolf])
    · rw [hPure i hi, abs_zero]
      exact abs_nonneg h
  have hUpper : worstEdgeError hL e ≤ |h| := by
    first
      | exact Finset.sup'_le (cycleEdges_nonempty hL) (fun i => |e i|) (fun i _ => hEdgeLe i)
      | (unfold worstEdgeError
         exact Finset.sup'_le _ _ (fun i _ => hEdgeLe i))
      | (unfold worstEdgeError
         simp only [Finset.sup'_le_iff]
         exact fun i _ => hEdgeLe i)
  have hWolfLe : |e i₀| ≤ worstEdgeError hL e := by
    first
      | exact Finset.le_sup' (fun j => |e j|) (Finset.mem_univ i₀)
      | (unfold worstEdgeError
         exact Finset.le_sup' (fun j => |e j|) (Finset.mem_univ i₀))
  have hLower : |h| ≤ worstEdgeError hL e := by
    calc |h| = |e i₀| := by rw [hWolf]
      _ ≤ worstEdgeError hL e := hWolfLe
  exact ⟨hWolf, hTimes, le_antisymm hUpper hLower⟩

/-- **General cycle holonomy minimax and the wolf dichotomy
(`general_cycle_holonomy_minimax_and_wolf_dichotomy`).** For any cycle length `L ≥ 2`, any real
holonomy `h`, and any step errors `e` closing onto `h`:
(a) some edge carries at least `|h| / L`, so the worst-edge error is at least `|h| / L`;
(b) the equal spread closes and has worst-edge error exactly `|h| / L`;
(c) if every edge but `i₀` is pure, edge `i₀` carries `|h|`, which is `L` times `|h| / L`;
(d) where `h ≠ 0` the two differ strictly: `|h| / L < |h|`. -/
theorem general_cycle_holonomy_minimax_and_wolf_dichotomy (L : ℕ) (hL : 2 ≤ L) (h : ℝ)
    (e : Fin L → ℝ) (hSum : ∑ i : Fin L, e i = h) :
    ((∃ i : Fin L, |h| / (L : ℝ) ≤ |e i|) ∧
      |h| / (L : ℝ) ≤ worstEdgeError (cycle_pos_of_two_le hL) e) ∧
    (∑ i : Fin L, equalSpread L h i = h ∧
      worstEdgeError (cycle_pos_of_two_le hL) (equalSpread L h) = |h| / (L : ℝ)) ∧
    (∀ i₀ : Fin L, (∀ i : Fin L, i ≠ i₀ → e i = 0) →
      |e i₀| = |h| ∧ |e i₀| = (L : ℝ) * (|h| / (L : ℝ)) ∧
        worstEdgeError (cycle_pos_of_two_le hL) e = |h|) ∧
    (h ≠ 0 → |h| / (L : ℝ) < |h|) := by
  have hPos : 0 < L := cycle_pos_of_two_le hL
  have hA : (∃ i : Fin L, |h| / (L : ℝ) ≤ |e i|) ∧ |h| / (L : ℝ) ≤ worstEdgeError hPos e :=
    ⟨cycle_holonomy_exists_edge_ge hPos h e hSum, cycle_holonomy_minimax_lower_bound hPos h e hSum⟩
  have hB : ∑ i : Fin L, equalSpread L h i = h ∧
      worstEdgeError hPos (equalSpread L h) = |h| / (L : ℝ) :=
    ⟨equalSpread_closes hPos h, equalSpread_worstEdgeError hPos h⟩
  have hC : ∀ i₀ : Fin L, (∀ i : Fin L, i ≠ i₀ → e i = 0) →
      |e i₀| = |h| ∧ |e i₀| = (L : ℝ) * (|h| / (L : ℝ)) ∧ worstEdgeError hPos e = |h| := by
    intro i₀ hPure
    obtain ⟨hWolf, hTimes, hWorst⟩ := wolf_edge_absorbs_holonomy hPos h e i₀ hSum hPure
    exact ⟨congrArg abs hWolf, hTimes, hWorst⟩
  have hD : h ≠ 0 → |h| / (L : ℝ) < |h| := by
    intro hh
    have hNat : 1 < L := by omega
    have hOne : (1 : ℝ) < (L : ℝ) := by exact_mod_cast hNat
    exact div_lt_self (abs_pos.mpr hh) hOne
  exact ⟨hA, hB, hC, hD⟩

/-- **HA1's twelve-fifth circle as the case `L = 12`, `h = pythagoreanComma`
(`pythagorean_twelve_cycle_as_holonomy_case`).** The three statements of HA1's
`temperament_minimax_lower_bound`, `equal_temperament_attains_minimax` and
`wolf_fifth_concentration_tradeoff`, each obtained here from the general theorems of this section
and the positivity of the comma, not from HA1's proofs. -/
theorem pythagorean_twelve_cycle_as_holonomy_case :
    (∀ e : Fin 12 → ℝ, ∑ i : Fin 12, e i = pythagoreanComma →
      ∃ i : Fin 12, pythagoreanComma / 12 ≤ |e i|) ∧
    ((∀ i : Fin 12, equalSpread 12 pythagoreanComma i = pythagoreanComma / 12) ∧
      ∑ i : Fin 12, equalSpread 12 pythagoreanComma i = pythagoreanComma ∧
      ∀ i : Fin 12, |equalSpread 12 pythagoreanComma i| = pythagoreanComma / 12) ∧
    (∀ e : Fin 12 → ℝ, (∀ i : Fin 12, i.val < 11 → e i = 0) →
      ∑ i : Fin 12, e i = pythagoreanComma →
      e ⟨11, by decide⟩ = pythagoreanComma ∧
        12 * (pythagoreanComma / 12) = |e ⟨11, by decide⟩|) := by
  have hAbs : |pythagoreanComma| = pythagoreanComma := abs_of_pos real_pythagorean_comma_pos
  have hCast : ((12 : ℕ) : ℝ) = 12 := by norm_num
  have h12 : 0 < 12 := by norm_num
  have hLower : ∀ e : Fin 12 → ℝ, ∑ i : Fin 12, e i = pythagoreanComma →
      ∃ i : Fin 12, pythagoreanComma / 12 ≤ |e i| := by
    intro e hSum
    obtain ⟨i, hi⟩ := cycle_holonomy_exists_edge_ge h12 pythagoreanComma e hSum
    rw [hAbs, hCast] at hi
    exact ⟨i, hi⟩
  have hSpread : ∀ i : Fin 12, equalSpread 12 pythagoreanComma i = pythagoreanComma / 12 := by
    intro i
    show pythagoreanComma / ((12 : ℕ) : ℝ) = pythagoreanComma / 12
    rw [hCast]
  have hEqual : ∀ i : Fin 12, |equalSpread 12 pythagoreanComma i| = pythagoreanComma / 12 := by
    intro i
    have hEdge := equalSpread_abs h12 pythagoreanComma i
    rw [hAbs, hCast] at hEdge
    exact hEdge
  have hWolfCase : ∀ e : Fin 12 → ℝ, (∀ i : Fin 12, i.val < 11 → e i = 0) →
      ∑ i : Fin 12, e i = pythagoreanComma →
      e ⟨11, by decide⟩ = pythagoreanComma ∧
        12 * (pythagoreanComma / 12) = |e ⟨11, by decide⟩| := by
    intro e hExact hSum
    have hPure : ∀ i : Fin 12, i ≠ ⟨11, by decide⟩ → e i = 0 := by
      intro i hne
      apply hExact i
      have hlt : i.val < 12 := i.isLt
      have hneVal : i.val ≠ 11 := fun hv => hne (Fin.ext hv)
      omega
    obtain ⟨hWolf, hTimes, -⟩ :=
      wolf_edge_absorbs_holonomy h12 pythagoreanComma e ⟨11, by decide⟩ hSum hPure
    rw [hAbs, hCast] at hTimes
    exact ⟨hWolf, hTimes.symm⟩
  exact ⟨hLower, ⟨hSpread, equalSpread_closes h12 pythagoreanComma, hEqual⟩, hWolfCase⟩

/-! ## §2. The interpolation dead zone of a frustrated triangle -/

/-- The mean-field discrepancy of the bond between voices one and two: `1` where they agree, `0`
where they are opposite, for spins `±1`, and bilinear between. -/
noncomputable def bondDiscrepancy12 (p : ℝ × ℝ) : ℝ := (1 + p.1 * p.2) / 2

/-- The discrepancy of the bond between voice two and the third voice, pinned at `-1`. -/
noncomputable def bondDiscrepancy23 (p : ℝ × ℝ) : ℝ := (1 - p.2) / 2

/-- The discrepancy of the bond between the pinned third voice and voice one. -/
noncomputable def bondDiscrepancy31 (p : ℝ × ℝ) : ℝ := (1 - p.1) / 2

/-- **The frustration surface.** The total discrepancy of the three bonds of a triangle on which
every bond demands disagreement, the third voice pinned at `-1` and the first two at `p`. -/
noncomputable def triangleFrustration (p : ℝ × ℝ) : ℝ :=
  bondDiscrepancy12 p + bondDiscrepancy23 p + bondDiscrepancy31 p

/-- The first compromise: voice one up, voice two down; only the second bond is unmet. -/
noncomputable def compromiseA : ℝ × ℝ := (1, -1)

/-- The second compromise: voice one down, voice two up; only the third bond is unmet. -/
noncomputable def compromiseB : ℝ × ℝ := (-1, 1)

/-- The value `±1` of a hard spin. -/
noncomputable def spinSign (b : Bool) : ℝ := cond b 1 (-1)

/-- The frustration is one plus half the product of the two distances below one. -/
theorem triangleFrustration_eq (p : ℝ × ℝ) :
    triangleFrustration p = 1 + (1 - p.1) * (1 - p.2) / 2 := by
  unfold triangleFrustration bondDiscrepancy12 bondDiscrepancy23 bondDiscrepancy31
  ring

/-- **At hard spins the surface is the discrete count.** For spins `±1` the frustration is the
number of unmet edges of `AestheticCognitionMirror.triangleDiscrepancy` on the triangle whose
three edges demand disagreement, the third spin being `false`. -/
theorem triangleFrustration_hard_spin_eq_discrete (a b : Bool) :
    triangleFrustration (spinSign a, spinSign b) =
      ((AestheticCognitionMirror.triangleDiscrepancy true true true a b false : ℕ) : ℝ) := by
  cases a <;> cases b
  · have hD : AestheticCognitionMirror.triangleDiscrepancy true true true false false false = 3 := by
      first
        | rfl
        | decide
    rw [hD, triangleFrustration_eq]
    show 1 + (1 - (-1 : ℝ)) * (1 - (-1 : ℝ)) / 2 = ((3 : ℕ) : ℝ)
    norm_num
  · have hD : AestheticCognitionMirror.triangleDiscrepancy true true true false true false = 1 := by
      first
        | rfl
        | decide
    rw [hD, triangleFrustration_eq]
    show 1 + (1 - (-1 : ℝ)) * (1 - (1 : ℝ)) / 2 = ((1 : ℕ) : ℝ)
    norm_num
  · have hD : AestheticCognitionMirror.triangleDiscrepancy true true true true false false = 1 := by
      first
        | rfl
        | decide
    rw [hD, triangleFrustration_eq]
    show 1 + (1 - (1 : ℝ)) * (1 - (-1 : ℝ)) / 2 = ((1 : ℕ) : ℝ)
    norm_num
  · have hD : AestheticCognitionMirror.triangleDiscrepancy true true true true true false = 1 := by
      first
        | rfl
        | decide
    rw [hD, triangleFrustration_eq]
    show 1 + (1 - (1 : ℝ)) * (1 - (1 : ℝ)) / 2 = ((1 : ℕ) : ℝ)
    norm_num

/-- **The frustration floor.** Where neither voice exceeds `1`, the frustration is at least one:
no point reaches zero discrepancy. -/
theorem triangleFrustration_floor (p : ℝ × ℝ) (hx : p.1 ≤ 1) (hy : p.2 ≤ 1) :
    1 ≤ triangleFrustration p := by
  have hProd : 0 ≤ (1 - p.1) * (1 - p.2) :=
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have hHalf : 0 ≤ (1 - p.1) * (1 - p.2) / 2 := div_nonneg hProd (by norm_num)
  rw [triangleFrustration_eq]
  linarith

/-- **The floor needs the box.** Outside it the bilinear surface falls below one. -/
theorem triangleFrustration_floor_needs_box :
    triangleFrustration ((3 : ℝ), (-3 : ℝ)) < 1 := by
  rw [triangleFrustration_eq]
  show 1 + (1 - (3 : ℝ)) * (1 - (-3 : ℝ)) / 2 < 1
  norm_num

/-- **The valley is L-shaped.** The frustration equals its floor exactly on the two lines
`p.1 = 1` and `p.2 = 1`. -/
theorem triangleFrustration_eq_floor_iff (p : ℝ × ℝ) :
    triangleFrustration p = 1 ↔ p.1 = 1 ∨ p.2 = 1 := by
  rw [triangleFrustration_eq]
  constructor
  · intro hEq
    have hZero : (1 - p.1) * (1 - p.2) = 0 := by linarith
    rcases mul_eq_zero.mp hZero with hx | hy
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · intro hOr
    rcases hOr with hx | hy
    · rw [hx]
      ring
    · rw [hy]
      ring

/-- The first coordinate of a combination of the two compromises. -/
theorem compromiseMix_fst (a b : ℝ) : (a • compromiseA + b • compromiseB).1 = a - b := by
  first
    | (show a * 1 + b * (-1) = a - b; ring)
    | (simp [compromiseA, compromiseB]; ring)
    | simp [compromiseA, compromiseB]

/-- The second coordinate of a combination of the two compromises. -/
theorem compromiseMix_snd (a b : ℝ) : (a • compromiseA + b • compromiseB).2 = b - a := by
  first
    | (show a * (-1) + b * 1 = b - a; ring)
    | (simp [compromiseA, compromiseB]; ring)
    | simp [compromiseA, compromiseB]

/-- The frustration of any combination of the two compromises. -/
theorem triangleFrustration_mix (a b : ℝ) :
    triangleFrustration (a • compromiseA + b • compromiseB) = (3 - (a - b) ^ 2) / 2 := by
  rw [triangleFrustration_eq, compromiseMix_fst, compromiseMix_snd]
  ring

/-- **The interpolation dead zone (`frustrated_pareto_interpolation_dead_zone`).** On the
frustrated triangle's bilinear surface:
1. where neither voice exceeds `1`, the frustration is at least one, so zero is unattainable;
2. the two compromises are distinct and both attain the floor;
3. every strict convex combination of them is strictly worse than both;
4. the midpoint has frustration `3 / 2`, strictly above both endpoints.
Averaging two optimal compromises of a frustrated system leaves its valley. -/
theorem frustrated_pareto_interpolation_dead_zone :
    (∀ p : ℝ × ℝ, p.1 ≤ 1 → p.2 ≤ 1 → 1 ≤ triangleFrustration p) ∧
    (triangleFrustration compromiseA = 1 ∧ triangleFrustration compromiseB = 1 ∧
      compromiseA ≠ compromiseB) ∧
    (∀ t : ℝ, 0 < t → t < 1 →
      triangleFrustration compromiseA <
          triangleFrustration ((1 - t) • compromiseA + t • compromiseB) ∧
        triangleFrustration compromiseB <
          triangleFrustration ((1 - t) • compromiseA + t • compromiseB)) ∧
    (triangleFrustration ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB) = 3 / 2 ∧
      triangleFrustration compromiseA <
        triangleFrustration ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB) ∧
      triangleFrustration compromiseB <
        triangleFrustration ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB)) := by
  have hA : triangleFrustration compromiseA = 1 :=
    (triangleFrustration_eq_floor_iff compromiseA).mpr (Or.inl rfl)
  have hB : triangleFrustration compromiseB = 1 :=
    (triangleFrustration_eq_floor_iff compromiseB).mpr (Or.inr rfl)
  have hNe : compromiseA ≠ compromiseB := by
    intro hEq
    have hFst : (1 : ℝ) = -1 := congrArg Prod.fst hEq
    linarith
  have hSeg : ∀ t : ℝ, 0 < t → t < 1 →
      triangleFrustration compromiseA <
          triangleFrustration ((1 - t) • compromiseA + t • compromiseB) ∧
        triangleFrustration compromiseB <
          triangleFrustration ((1 - t) • compromiseA + t • compromiseB) := by
    intro t ht0 ht1
    have hVal : triangleFrustration ((1 - t) • compromiseA + t • compromiseB) =
        1 + 2 * (t * (1 - t)) := by
      rw [triangleFrustration_mix]
      ring
    have hPos : 0 < t * (1 - t) := mul_pos ht0 (sub_pos.mpr ht1)
    rw [hA, hB, hVal]
    constructor <;> linarith
  have hMid : triangleFrustration ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB) =
      3 / 2 := by
    rw [triangleFrustration_mix]
    norm_num
  have hMidA : triangleFrustration compromiseA <
      triangleFrustration ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB) := by
    rw [hA, hMid]
    norm_num
  have hMidB : triangleFrustration compromiseB <
      triangleFrustration ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB) := by
    rw [hB, hMid]
    norm_num
  exact ⟨triangleFrustration_floor, ⟨hA, hB, hNe⟩, hSeg, hMid, hMidA, hMidB⟩

/-- `q` Pareto-dominates `p` on the three bond objectives: no worse on any, strictly better on
one. -/
def ParetoDominates (q p : ℝ × ℝ) : Prop :=
  bondDiscrepancy12 q ≤ bondDiscrepancy12 p ∧ bondDiscrepancy23 q ≤ bondDiscrepancy23 p ∧
    bondDiscrepancy31 q ≤ bondDiscrepancy31 p ∧
    (bondDiscrepancy12 q < bondDiscrepancy12 p ∨ bondDiscrepancy23 q < bondDiscrepancy23 p ∨
      bondDiscrepancy31 q < bondDiscrepancy31 p)

/-- **The midpoint is Pareto-dominated.** The point `(0, 1)` is no worse than the midpoint of the
two compromises on every bond and strictly better on the second. -/
theorem interpolation_midpoint_pareto_dominated :
    ParetoDominates ((0 : ℝ), (1 : ℝ))
      ((1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB) := by
  have hMid : (1 / 2 : ℝ) • compromiseA + (1 / 2 : ℝ) • compromiseB = ((0 : ℝ), (0 : ℝ)) := by
    first
      | exact Prod.ext (by rw [compromiseMix_fst]; norm_num) (by rw [compromiseMix_snd]; norm_num)
      | (ext <;> simp [compromiseA, compromiseB] <;> norm_num)
  rw [hMid]
  refine ⟨?_, ?_, ?_, Or.inr (Or.inl ?_)⟩
  · show (1 + (0 : ℝ) * 1) / 2 ≤ (1 + (0 : ℝ) * 0) / 2
    norm_num
  · show (1 - (1 : ℝ)) / 2 ≤ (1 - (0 : ℝ)) / 2
    norm_num
  · show (1 - (0 : ℝ)) / 2 ≤ (1 - (0 : ℝ)) / 2
    exact le_refl _
  · show (1 - (1 : ℝ)) / 2 < (1 - (0 : ℝ)) / 2
    norm_num

/-- **Both compromises are Pareto-optimal in the box.** No point with both voices in `[-1, 1]`
Pareto-dominates either compromise on the three bond objectives. -/
theorem compromise_endpoints_pareto_optimal (q : ℝ × ℝ) (hx1 : -1 ≤ q.1) (hx2 : q.1 ≤ 1)
    (hy1 : -1 ≤ q.2) (hy2 : q.2 ≤ 1) :
    ¬ ParetoDominates q compromiseA ∧ ¬ ParetoDominates q compromiseB := by
  have hA12 : bondDiscrepancy12 compromiseA = 0 := by
    show (1 + (1 : ℝ) * (-1)) / 2 = 0
    norm_num
  have hA23 : bondDiscrepancy23 compromiseA = 1 := by
    show (1 - (-1 : ℝ)) / 2 = 1
    norm_num
  have hA31 : bondDiscrepancy31 compromiseA = 0 := by
    show (1 - (1 : ℝ)) / 2 = 0
    norm_num
  have hB12 : bondDiscrepancy12 compromiseB = 0 := by
    show (1 + (-1 : ℝ) * 1) / 2 = 0
    norm_num
  have hB23 : bondDiscrepancy23 compromiseB = 0 := by
    show (1 - (1 : ℝ)) / 2 = 0
    norm_num
  have hB31 : bondDiscrepancy31 compromiseB = 1 := by
    show (1 - (-1 : ℝ)) / 2 = 1
    norm_num
  constructor
  · rintro ⟨h12, -, h31, hStrict⟩
    have h12' : (1 + q.1 * q.2) / 2 ≤ 0 := h12.trans_eq hA12
    have h31' : (1 - q.1) / 2 ≤ 0 := h31.trans_eq hA31
    have hq1 : q.1 = 1 := by linarith
    have hq2 : q.2 = -1 := by
      rw [hq1] at h12'
      linarith
    rcases hStrict with hS | hS | hS
    · have hS' : (1 + q.1 * q.2) / 2 < 0 := hS.trans_eq hA12
      rw [hq1, hq2] at hS'
      linarith
    · have hS' : (1 - q.2) / 2 < 1 := hS.trans_eq hA23
      rw [hq2] at hS'
      linarith
    · have hS' : (1 - q.1) / 2 < 0 := hS.trans_eq hA31
      rw [hq1] at hS'
      linarith
  · rintro ⟨h12, h23, -, hStrict⟩
    have h12' : (1 + q.1 * q.2) / 2 ≤ 0 := h12.trans_eq hB12
    have h23' : (1 - q.2) / 2 ≤ 0 := h23.trans_eq hB23
    have hq2 : q.2 = 1 := by linarith
    have hq1 : q.1 = -1 := by
      rw [hq2] at h12'
      linarith
    rcases hStrict with hS | hS | hS
    · have hS' : (1 + q.1 * q.2) / 2 < 0 := hS.trans_eq hB12
      rw [hq1, hq2] at hS'
      linarith
    · have hS' : (1 - q.2) / 2 < 0 := hS.trans_eq hB23
      rw [hq2] at hS'
      linarith
    · have hS' : (1 - q.1) / 2 < 1 := hS.trans_eq hB31
      rw [hq1] at hS'
      linarith

/-! ## §3. Holonomy mechanics never entails a tuning value -/

/-- A closed-cycle tuning on `L` edges: the holonomy to be absorbed and the step error each edge
carries. -/
structure CycleTuning (L : ℕ) where
  holonomy : ℝ
  stepError : Fin L → ℝ

/-- The evaluative parameter: which way of carrying the holonomy is preferred. -/
inductive TuningValue where
  | preferEqualSpread
  | preferPureWithWolf

/-- **The mechanics, free of the value.** The step errors close onto the holonomy, and some edge
carries at least `|h| / L`. The preferred value does not occur in it. -/
def HolonomyMechanics {L : ℕ} (d : CycleTuning L) (_ : TuningValue) : Prop :=
  (∑ i : Fin L, d.stepError i = d.holonomy) ∧
    ∃ i : Fin L, |d.holonomy| / (L : ℝ) ≤ |d.stepError i|

/-- What each value selects: the equal spread, or every edge pure but one wolf. -/
def Selects {L : ℕ} (d : CycleTuning L) : TuningValue → Prop
  | TuningValue.preferEqualSpread => ∀ i : Fin L, d.stepError i = d.holonomy / (L : ℝ)
  | TuningValue.preferPureWithWolf => ∃ i₀ : Fin L, ∀ i : Fin L, i ≠ i₀ → d.stepError i = 0

/-- The equal-spread tuning of holonomy `h`. -/
noncomputable def equalSpreadTuning (L : ℕ) (h : ℝ) : CycleTuning L :=
  ⟨h, equalSpread L h⟩

/-- The wolf tuning of holonomy `h`: every edge pure but `i₀`, which carries `h`. -/
noncomputable def wolfTuning (L : ℕ) (h : ℝ) (i₀ : Fin L) : CycleTuning L :=
  ⟨h, fun i => if i = i₀ then h else 0⟩

/-- The wolf edge carries the holonomy. -/
theorem wolfTuning_at {L : ℕ} (h : ℝ) (i₀ : Fin L) : (wolfTuning L h i₀).stepError i₀ = h := by
  show (if i₀ = i₀ then h else 0) = h
  exact if_pos rfl

/-- Every other edge of the wolf tuning is pure. -/
theorem wolfTuning_off {L : ℕ} (h : ℝ) (i₀ : Fin L) :
    ∀ i : Fin L, i ≠ i₀ → (wolfTuning L h i₀).stepError i = 0 := by
  intro i hne
  show (if i = i₀ then h else 0) = 0
  exact if_neg hne

/-- The wolf tuning closes onto the holonomy. -/
theorem wolfTuning_closes {L : ℕ} (h : ℝ) (i₀ : Fin L) :
    ∑ i : Fin L, (wolfTuning L h i₀).stepError i = h := by
  have hSingle :
      ∑ i : Fin L, (wolfTuning L h i₀).stepError i = (wolfTuning L h i₀).stepError i₀ :=
    Finset.sum_eq_single i₀ (fun i _ hne => wolfTuning_off h i₀ i hne)
      (fun hNot => absurd (Finset.mem_univ i₀) hNot)
  exact hSingle.trans (wolfTuning_at h i₀)

/-- On a cycle with at least two edges, every edge has another. -/
theorem exists_other_edge {L : ℕ} (hL : 2 ≤ L) (i₀ : Fin L) : ∃ j : Fin L, j ≠ i₀ := by
  by_cases h0 : i₀.val = 0
  · refine ⟨⟨1, by omega⟩, fun hEq => ?_⟩
    have hv : (1 : ℕ) = i₀.val := congrArg Fin.val hEq
    omega
  · refine ⟨⟨0, by omega⟩, fun hEq => ?_⟩
    have hv : (0 : ℕ) = i₀.val := congrArg Fin.val hEq
    omega

/-- **Holonomy mechanics never entails a tuning value
(`frustration_mechanics_never_entails_value_selection`).** On any cycle with at least two edges and
any nonzero holonomy:
1. the mechanics (closure and the minimax bound) is independent of the preferred value;
2. the equal spread satisfies the mechanics and is what the equal-spread value selects, and it is
   not what the wolf value selects;
3. the wolf tuning satisfies the same mechanics and is what the wolf value selects, and it is not
   what the equal-spread value selects;
4. so, by `Becoming.EvaluativeIndependence.Independent.not_entails_dep`, the mechanics does not
   entail what is selected.
Whether to spread a defect evenly or keep most intervals pure and bear one wolf is left open by
every theorem of §1. -/
theorem frustration_mechanics_never_entails_value_selection (L : ℕ) (hL : 2 ≤ L) (h : ℝ)
    (hh : h ≠ 0) :
    Becoming.EvaluativeIndependence.Independent (HolonomyMechanics (L := L)) ∧
    (HolonomyMechanics (equalSpreadTuning L h) TuningValue.preferEqualSpread ∧
      Selects (equalSpreadTuning L h) TuningValue.preferEqualSpread ∧
      ¬ Selects (equalSpreadTuning L h) TuningValue.preferPureWithWolf) ∧
    (HolonomyMechanics (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩)
        TuningValue.preferPureWithWolf ∧
      Selects (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩) TuningValue.preferPureWithWolf ∧
      ¬ Selects (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩) TuningValue.preferEqualSpread) ∧
    ¬ (∀ (d : CycleTuning L) (v : TuningValue), HolonomyMechanics d v → Selects d v) := by
  have hPos : 0 < L := cycle_pos_of_two_le hL
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPos.ne'
  have hIndep : Becoming.EvaluativeIndependence.Independent (HolonomyMechanics (L := L)) := by
    intro d v v' hLaw
    exact hLaw
  have hEqMech : HolonomyMechanics (equalSpreadTuning L h) TuningValue.preferEqualSpread :=
    ⟨equalSpread_closes hPos h,
      cycle_holonomy_exists_edge_ge hPos h (equalSpread L h) (equalSpread_closes hPos h)⟩
  have hEqSel : Selects (equalSpreadTuning L h) TuningValue.preferEqualSpread := by
    show ∀ i : Fin L,
      (equalSpreadTuning L h).stepError i = (equalSpreadTuning L h).holonomy / (L : ℝ)
    intro i
    rfl
  have hEqNotWolf : ¬ Selects (equalSpreadTuning L h) TuningValue.preferPureWithWolf := by
    intro hSel
    have hSel' : ∃ i₀ : Fin L, ∀ i : Fin L, i ≠ i₀ → (equalSpreadTuning L h).stepError i = 0 :=
      hSel
    obtain ⟨i₀, hPure⟩ := hSel'
    obtain ⟨j, hj⟩ := exists_other_edge hL i₀
    have hEdge : h / (L : ℝ) ≠ 0 := div_ne_zero hh hLne
    exact hEdge (hPure j hj)
  have hWolfMech : HolonomyMechanics (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩)
      TuningValue.preferPureWithWolf :=
    ⟨wolfTuning_closes h ⟨0, cycle_pos_of_two_le hL⟩,
      cycle_holonomy_exists_edge_ge hPos h (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩).stepError
        (wolfTuning_closes h ⟨0, cycle_pos_of_two_le hL⟩)⟩
  have hWolfSel : Selects (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩)
      TuningValue.preferPureWithWolf := by
    show ∃ i₁ : Fin L, ∀ i : Fin L, i ≠ i₁ →
      (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩).stepError i = 0
    exact ⟨⟨0, cycle_pos_of_two_le hL⟩, wolfTuning_off h ⟨0, cycle_pos_of_two_le hL⟩⟩
  have hWolfNotEq : ¬ Selects (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩)
      TuningValue.preferEqualSpread := by
    intro hSel
    have hSel' : ∀ i : Fin L,
        (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩).stepError i =
          (wolfTuning L h ⟨0, cycle_pos_of_two_le hL⟩).holonomy / (L : ℝ) := hSel
    have hEq : h = h / (L : ℝ) :=
      (wolfTuning_at h ⟨0, cycle_pos_of_two_le hL⟩).symm.trans
        (hSel' ⟨0, cycle_pos_of_two_le hL⟩)
    have hMul : h * (L : ℝ) = h := (eq_div_iff hLne).mp hEq
    have hNat : 1 < L := by omega
    have hOne : (1 : ℝ) < (L : ℝ) := by exact_mod_cast hNat
    have hFactor : h * ((L : ℝ) - 1) = 0 := by
      first
        | linarith
        | rw [mul_sub, mul_one, hMul, sub_self]
    rcases mul_eq_zero.mp hFactor with hZero | hLone
    · exact hh hZero
    · linarith
  have hNot :
      ¬ (∀ (d : CycleTuning L) (v : TuningValue), HolonomyMechanics d v → Selects d v) := by
    intro hEnt
    exact Becoming.EvaluativeIndependence.Independent.not_entails_dep hIndep hEnt
      (d := equalSpreadTuning L h) (v₀ := TuningValue.preferPureWithWolf) hEqNotWolf hEqMech
  exact ⟨hIndep, ⟨hEqMech, hEqSel, hEqNotWolf⟩, ⟨hWolfMech, hWolfSel, hWolfNotEq⟩, hNot⟩

end AestheticCognitionMirrorDynamics
