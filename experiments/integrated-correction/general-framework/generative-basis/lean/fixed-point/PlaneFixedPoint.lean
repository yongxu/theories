import Becoming.GridFixedPoint
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Brouwer's theorem for the square

Poincaré–Miranda on the unit square gives a common zero of continuous real
readings `u, v` when `u ≤ 0` on the left and `u ≥ 0` on the right, and
`v ≤ 0` on the bottom and `v ≥ 0` on the top. The readings `1` and `y − 1/2`
meet the other three side conditions and show why the left condition is needed.
Applied to coordinate displacements, the common-zero theorem gives Brouwer's
fixed point theorem for continuous self-maps of the square and of every
nonempty closed rectangle, including segments and singletons.

The proof is classical, using compactness and the three standard axioms.
Its grid step calls the core's degree law by proof term. The constructive content
stays with the core's finite approximate statement. Higher dimensions are outside this file.
-/

noncomputable section

namespace PlaneFixedPoint

open Becoming.GridFixedPoint
open Becoming.CircleAggregation (Near)
open scoped unitInterval

abbrev Square := I × I

/-- Weak boundary signs for the two real readings, in horizontal and vertical order. -/
structure SideSigns (u v : Square → ℝ) : Prop where
  left (y : I) : u (0, y) ≤ 0
  right (y : I) : 0 ≤ u (1, y)
  bottom (x : I) : v (x, 0) ≤ 0
  top (x : I) : 0 ≤ v (x, 1)

namespace Grid

/-- The three signs in the order negative, zero, positive. -/
def realSign (a : ℝ) : Fin 3 := if a < 0 then 0 else if a = 0 then 1 else 2

/-- Represent the three signs by the core's difference pairs. -/
def reading (s : Fin 3) : ℕ × ℕ :=
  if s = 0 then (0, 1) else if s = 1 then (0, 0) else (1, 0)

theorem reading_order (a : ℝ) :
    let p := reading (realSign a)
    (p.1 ≤ p.2 ↔ a ≤ 0) ∧ (p.2 ≤ p.1 ↔ 0 ≤ a) ∧ (p.1 = p.2 ↔ a = 0) := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · simp [realSign, reading, h, h.le, h.ne, not_le.mpr h]
  · norm_num [realSign, reading]
  · norm_num [realSign, reading, h.not_gt, h.ne', h.le, h.not_ge]
    decide

/-- A reading of magnitude at least ε keeps its strict sign under a change below ε. -/
theorem stable_sign {a b ε : ℝ} (hε : 0 < ε) (large : ε ≤ |a|)
    (close : |a - b| < ε) : realSign a = realSign b ∧ realSign a ≠ 1 := by
  have h := abs_lt.mp close
  rcases lt_or_ge a 0 with ha | ha
  · rw [abs_of_neg ha] at large
    have hb : b < 0 := by linarith [h.1]
    simp [realSign, ha, hb]
  · rw [abs_of_nonneg ha] at large
    have ha' : 0 < a := hε.trans_le large
    have hb : 0 < b := by linarith [h.2]
    norm_num [realSign, ha'.not_gt, ha'.ne', hb.not_gt, hb.ne']
    decide

/-- The core quadrant of two signs, bounded by the length of its cycle. -/
def place (s t : Fin 3) : Fin 4 :=
  ⟨quadS (signOf (reading s).1 (reading s).2) (signOf (reading t).1 (reading t).2),
   quadS_lt _ (signOf_lt _ _) _ (signOf_lt _ _)⟩

theorem near_of_shared_sign : ∀ s t s' t' : Fin 3,
    ((s = s' ∧ s ≠ 1) ∨ (t = t' ∧ t ≠ 1)) →
    Near 4 (place s t) (place s' t') := by decide

theorem all_places_excludes_near : ∀ a b c d : Fin 4,
    Near 4 a b → Near 4 a c → Near 4 a d → ¬ AllPlaces a b c d := by decide

/-- Grid coordinate with denominator n+1, held at the endpoint beyond the grid. -/
def coord (n i : ℕ) : I :=
  ⟨(min i (n+1) : ℕ) / ((n : ℝ) + 1),
    unitInterval.div_mem (by positivity) (by positivity)
      (by exact_mod_cast min_le_right i (n+1))⟩

@[simp] theorem coord_zero (n : ℕ) : coord n 0 = 0 := by
  apply Subtype.ext
  simp [coord]

@[simp] theorem coord_last (n : ℕ) : coord n (n+1) = 1 := by
  apply Subtype.ext
  simp [coord, show (n : ℝ) + 1 ≠ 0 by positivity]

theorem coord_dist {n i j : ℕ} (hij : i ≤ j) (hstep : j ≤ i+1) (hj : j ≤ n+1) :
    dist (coord n i) (coord n j) ≤ 1 / ((n : ℝ) + 1) := by
  change |((min i (n+1) : ℕ) : ℝ) / _ - ((min j (n+1) : ℕ) : ℝ) / _| ≤ _
  rw [min_eq_left (hij.trans hj), min_eq_left hj, ← sub_div, abs_div,
    abs_of_pos (show 0 < (n : ℝ) + 1 by positivity),
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : (j : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hstep
  linarith

end Grid

open Grid

/-- Two continuous readings with the four weak boundary signs are simultaneously
smaller in absolute value than any given positive tolerance somewhere on the square. -/
theorem approximate_common_zero {u v : Square → ℝ} (hu : Continuous u) (hv : Continuous v)
    (sides : SideSigns u v) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, |u p| < ε ∧ |v p| < ε := by
  obtain ⟨δ, hδ, mod_cont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (hu.prodMk hv)) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let pt (i j : ℕ) : Square := (coord n i, coord n j)
  let U (i j : ℕ) := reading (realSign (u (pt i j)))
  let V (i j : ℕ) := reading (realSign (v (pt i j)))
  let label (i j : ℕ) := place (realSign (u (pt i j))) (realSign (v (pt i j)))
  by_contra absent
  -- The product metric bounds the diagonal of a grid cell by the mesh as well.
  have near_corner (i j k l : ℕ) (hik : i ≤ k) (hki : k ≤ i+1) (hk : k ≤ n+1)
      (hjl : j ≤ l) (hlj : l ≤ j+1) (hl : l ≤ n+1) :
      Near 4 (label i j) (label k l) := by
    have close : dist (pt i j) (pt k l) < δ :=
      (max_le (coord_dist hik hki hk) (coord_dist hjl hlj hl)).trans_lt hn
    have both := max_lt_iff.mp (mod_cont close)
    apply near_of_shared_sign
    by_cases small : |u (pt i j)| < ε
    · have large : ε ≤ |v (pt i j)| := le_of_not_gt fun h => absent ⟨_, small, h⟩
      exact Or.inr (stable_sign hε large both.2)
    · exact Or.inl (stable_sign hε (le_of_not_gt small) both.1)
  have core := zero_or_sign_change_cell (N := n+1) U V
    (fun j _ => (reading_order _).1.mpr (by simpa [pt] using sides.left (coord n j)))
    (fun j _ => (reading_order _).2.1.mpr (by simpa [pt] using sides.right (coord n j)))
    (fun i _ => (reading_order _).1.mpr (by simpa [pt] using sides.bottom (coord n i)))
    (fun i _ => (reading_order _).2.1.mpr (by simpa [pt] using sides.top (coord n i)))
    (fun i j hi hj => near_corner i j (i+1) j (by omega) le_rfl hi le_rfl (by omega) hj)
    (fun i j hi hj => near_corner i j i (j+1) le_rfl (by omega) hi (by omega) le_rfl hj)
  rcases core with ⟨j, _, zu, zv⟩ | ⟨i, j, hi, hj, _, hall⟩
  · apply absent
    refine ⟨pt 0 j, ?_, ?_⟩
    · simpa [(reading_order _).2.2.mp zu] using hε
    · simpa [(reading_order _).2.2.mp zv] using hε
  · exact all_places_excludes_near (label i j) (label (i+1) j) (label (i+1) (j+1))
      (label i (j+1))
      (near_corner i j (i+1) j (by omega) le_rfl hi le_rfl (by omega) (by omega))
      (near_corner i j (i+1) (j+1) (by omega) le_rfl hi (by omega) le_rfl hj)
      (near_corner i j i (j+1) le_rfl (by omega) (by omega) (by omega) le_rfl hj) hall

/-- Poincaré–Miranda on the square: two continuous readings with the four weak
boundary signs have a common zero. -/
theorem poincare_miranda_square {u v : Square → ℝ} (hu : Continuous u) (hv : Continuous v)
    (sides : SideSigns u v) : ∃ p, u p = 0 ∧ v p = 0 := by
  let m (p : Square) := max |u p| |v p|
  have hm : Continuous m := hu.abs.max hv.abs
  obtain ⟨p, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hm.continuousOn
  have h : m p ≤ 0 := by
    by_contra! pos
    obtain ⟨q, hq⟩ := approximate_common_zero hu hv sides pos
    exact (max_lt hq.1 hq.2).not_ge (hmin (Set.mem_univ q))
  exact ⟨p, abs_nonpos_iff.mp ((le_max_left ..).trans h),
    abs_nonpos_iff.mp ((le_max_right ..).trans h)⟩

/-- The continuous readings `1` and `y − 1/2` satisfy the right, bottom and top
sign conditions, violate the left sign condition, and have no common zero. -/
theorem left_side_needed :
    let u (_ : Square) : ℝ := 1
    let v (p : Square) : ℝ := (p.2 : ℝ) - 1 / 2
    Continuous u ∧ Continuous v ∧
      (∀ y : I, 0 ≤ u (1, y)) ∧ (∀ x : I, v (x, 0) ≤ 0) ∧ (∀ x : I, 0 ≤ v (x, 1)) ∧
      (¬ ∀ y : I, u (0, y) ≤ 0) ∧ ¬ ∃ p, u p = 0 ∧ v p = 0 := by
  dsimp only
  refine ⟨continuous_const, by fun_prop, fun _ => zero_le_one, ?_, ?_, ?_, ?_⟩
  · intro x
    norm_num
  · intro x
    norm_num
  · exact fun h => (not_le_of_gt zero_lt_one) (h 0)
  · exact fun ⟨_, h, _⟩ => one_ne_zero h

/-- Every continuous self-map of the unit square has a fixed point. -/
theorem brouwer_square (f : Square → Square) (hf : Continuous f) : ∃ p, f p = p := by
  let u (p : Square) := (p.1 : ℝ) - (f p).1
  let v (p : Square) := (p.2 : ℝ) - (f p).2
  have hu : Continuous u := by dsimp [u]; fun_prop
  have hv : Continuous v := by dsimp [v]; fun_prop
  obtain ⟨p, h, k⟩ := poincare_miranda_square hu hv
    ⟨fun y => sub_nonpos.mpr (f (0, y)).1.2.1, fun y => sub_nonneg.mpr (f (1, y)).1.2.2,
     fun x => sub_nonpos.mpr (f (x, 0)).2.2.1, fun x => sub_nonneg.mpr (f (x, 1)).2.2.2⟩
  exact ⟨p, Prod.ext (Subtype.ext (sub_eq_zero.mp h).symm)
    (Subtype.ext (sub_eq_zero.mp k).symm)⟩

/-- Every continuous self-map of a nonempty closed rectangle has a fixed point,
including when either or both side lengths are zero. -/
theorem brouwer_rectangle {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f : Set.Icc a b × Set.Icc c d → Set.Icc a b × Set.Icc c d) (hf : Continuous f) :
    ∃ p, f p = p := by
  let x := Set.Icc.convexCombo (⟨a, le_rfl, hab⟩ : Set.Icc a b) ⟨b, hab, le_rfl⟩
  let y := Set.Icc.convexCombo (⟨c, le_rfl, hcd⟩ : Set.Icc c d) ⟨d, hcd, le_rfl⟩
  let point (p : Square) := (x p.1, y p.2)
  let u (p : Square) := ((point p).1 : ℝ) - (f (point p)).1
  let v (p : Square) := ((point p).2 : ℝ) - (f (point p)).2
  have hu : Continuous u := by dsimp only [u, point, x, y]; fun_prop
  have hv : Continuous v := by dsimp only [v, point, x, y]; fun_prop
  have sides : SideSigns u v := by
    constructor
    · intro t
      exact sub_nonpos.mpr (by simpa only [point, x, Set.Icc.convexCombo_zero]
        using (f (point (0, t))).1.2.1)
    · intro t
      exact sub_nonneg.mpr (by simpa only [point, x, Set.Icc.convexCombo_one]
        using (f (point (1, t))).1.2.2)
    · intro t
      exact sub_nonpos.mpr (by simpa only [point, y, Set.Icc.convexCombo_zero]
        using (f (point (t, 0))).2.2.1)
    · intro t
      exact sub_nonneg.mpr (by simpa only [point, y, Set.Icc.convexCombo_one]
        using (f (point (t, 1))).2.2.2)
  obtain ⟨p, h, k⟩ := poincare_miranda_square hu hv sides
  exact ⟨point p, Prod.ext (Subtype.ext (sub_eq_zero.mp h).symm)
    (Subtype.ext (sub_eq_zero.mp k).symm)⟩

/-- If either interval has reversed endpoints, every self-map of the rectangle
has no fixed point because the rectangle has no points. -/
theorem no_fixed_point_of_empty_rectangle {a b c d : ℝ} (empty : b < a ∨ d < c)
    (f : Set.Icc a b × Set.Icc c d → Set.Icc a b × Set.Icc c d) :
    ¬ ∃ p, f p = p := by
  intro ⟨p, _⟩
  exact empty.elim (fun h => h.not_ge (p.1.2.1.trans p.1.2.2))
    (fun h => h.not_ge (p.2.2.1.trans p.2.2.2))

end PlaneFixedPoint
