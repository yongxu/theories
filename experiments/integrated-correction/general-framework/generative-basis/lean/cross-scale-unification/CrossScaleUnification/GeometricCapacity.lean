import CrossScaleUnification.ExteriorCAR
import CrossScaleUnification.SplitDivergence
import CrossScaleUnification.MeasureLedger
import CrossScaleUnification.TwoLayerObstruction
import ProbabilityCore.FiniteProbKrylov
import OperationalSpace.SimplexBase
import Becoming.FinitePrefixFirewall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Third Mother Pillar — Geometric Capacity, `W₁` Duality, `CAT(0)` Geometry, & Cross-Pillar Coupling
(`CrossScaleUnification.GeometricCapacity`)

Row `CS3` (Third Mother Pillar welded into `CrossScaleUnification`, 6 December 2026).
Standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero `UniversalKernel`
imports; zero `sorry`; zero `private`/`lemma`/`class`/unnamed `instance`.

Implements the geometric capacity, transport, curvature, and exterior-CAR pillars from
Gate B (`gate-b-mean-width-and-noisy-bgkt.md`, `gate_b1_mean_width_geometry_lab.py`):

1. **Finite-Suite Mean Width (`dirWidth`, `meanWidth`) Intersecting-Hull Submodularity + Disjoint Break:**
   - `InConvexHull`, `inConvexHull_dot_bounds`, `dirWidth_intersecting_hull_submodular`.
   - `meanWidth_intersecting_hull_submodular`: whenever `conv(A) ∩ conv(B) ≠ ∅`, finite-suite
     mean width is submodular: `meanWidth dirs (A ∪ B) + meanWidth dirs (A ∩ B) ≤ meanWidth dirs A + meanWidth dirs B`.
   - `meanWidth_disjoint_hull_breaks_submodularity`: explicit `d = 2` disjoint-hull witness where
     submodularity fails strictly (`1 < 2`, Rule-2 sharpness without convex-hull overlap).
2. **`W₁` Path Duality, Equal-TV (`baseDist`) Separation, & `CAT(0)` vs `S²`:**
   - `w1PathDist` on unit-step path metrics `Fin (n + 1)` with exact 1-Lipschitz upper bound
     (`lip1_expectation_diff_le_w1PathDist`) and constructive dual attainment witness
     (`w1DualWitness`, `w1PathDist_attained_by_lip1`).
   - `w1_separates_equal_tv_and_baseDist`: explicit `Fin 6` witness tied at `tvDist = 1 / 2` and
     equal `OperationalSpace.SimplexBase` base seminorm (`1`), while `w1PathDist` separates
     `1 / 2 < 5 / 2` (refuting every TV-closed classifier via `agree_refutes_closed_cert`).
   - `euclidean_cat0_cn_identity`: exact Bruhat–Tits `CAT(0)` CN identity in all dimensions `d`.
   - `sphere_s2_breaks_cat0_cn_inequality`: exact symbolic `S²` unit-sphere triple failing CN strictly
     (`π² / 3 < π²`).
3. **Cross-Pillar Coupling & Two Proved Non-Entailments (`验 ⊭ / 独 ⊭`):**
   - `w1_tv_window_split_coarsens_to_kl_witness`: chains Pillar 3 (`W₁` vs equal-TV separation)
     through Pillar 1 (`fiberSplit_coarsen`) to Pillar 2 (`fiberSplit_iff_exists_kl_witness`).
   - `w1_prefix_monitor_cannot_certify_tail` (`验 ⊭`): instantiates
     `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` on infinite `Fin 6`
     distribution traces bounded in `w1PathDist`.
   - `geometric_capacity_not_entails_target` (`独 ⊭`): instantiates
     `Becoming.Kernel.Modal.ParamIndep.cannot_entail` on the Pillar-3 carrier bundle
     (`ExteriorCARLaw`, `TwoLayerObstructionWitness`, `w1PathDist`). Complexity-class
     separations (`P ≠ NP`, `P ≠ BQP`, `P ⊄ NC¹`) are out of scope here and are not entailed.
-/

namespace CrossScaleUnification

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open FiniteProb
open OperationalSpace.SimplexBase
open ScaleRenormalization.RenormalizationCore

/-! ## 1. Finite-Support Mean Width & Intersecting-Hull Submodularity (Theorem B1.1) -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def dotProd {d : Nat} (u x : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, u k * x k

/-- Directional width of a finite point set `S ⊂ ℝ^d` along direction `u` (`0` when `S = ∅`). -/
noncomputable def dirWidth {d : Nat} (u : Fin d → ℝ) (S : Finset (Fin d → ℝ)) : ℝ :=
  if h : S.Nonempty then S.sup' h (dotProd u) - S.inf' h (dotProd u) else 0

/-- Empirical mean width of `S` averaged uniformly over a finite direction suite `dirs`. -/
noncomputable def meanWidth {d : Nat} (dirs : Finset (Fin d → ℝ))
    (S : Finset (Fin d → ℝ)) : ℝ :=
  (1 / (dirs.card : ℝ)) * ∑ u ∈ dirs, dirWidth u S

/-- `p` lies in the convex hull of finite point set `S`. -/
def InConvexHull {d : Nat} (S : Finset (Fin d → ℝ)) (p : Fin d → ℝ) : Prop :=
  ∃ w : (Fin d → ℝ) → ℝ,
    (∀ x ∈ S, 0 ≤ w x) ∧
    (∑ x ∈ S, w x = 1) ∧
    (∀ k : Fin d, ∑ x ∈ S, w x * x k = p k)

theorem inConvexHull_nonempty {d : Nat} {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : InConvexHull S p) : S.Nonempty := by
  rcases hp with ⟨w, _, hSum, _⟩
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  rw [hEmpty, Finset.sum_empty] at hSum
  exact zero_ne_one hSum

theorem inConvexHull_dot_bounds {d : Nat} {S : Finset (Fin d → ℝ)} {p : Fin d → ℝ}
    (u : Fin d → ℝ) (hS : S.Nonempty) (hp : InConvexHull S p) :
    S.inf' hS (dotProd u) ≤ dotProd u p ∧ dotProd u p ≤ S.sup' hS (dotProd u) := by
  rcases hp with ⟨w, hwNonneg, hwSum, hCoord⟩
  have hDotEq : dotProd u p = ∑ x ∈ S, w x * dotProd u x := by
    calc dotProd u p
        = ∑ k : Fin d, u k * ∑ x ∈ S, w x * x k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hCoord k]
      _ = ∑ k : Fin d, ∑ x ∈ S, w x * (u k * x k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x ∈ S, ∑ k : Fin d, w x * (u k * x k) := Finset.sum_comm
      _ = ∑ x ∈ S, w x * dotProd u x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]
            rfl
  rw [hDotEq]
  constructor
  · calc S.inf' hS (dotProd u)
        = (∑ x ∈ S, w x) * S.inf' hS (dotProd u) := by rw [hwSum, one_mul]
      _ = ∑ x ∈ S, w x * S.inf' hS (dotProd u) := Finset.sum_mul S w (S.inf' hS (dotProd u))
      _ ≤ ∑ x ∈ S, w x * dotProd u x :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (Finset.inf'_le (dotProd u) hx) (hwNonneg x hx)
  · calc ∑ x ∈ S, w x * dotProd u x
        ≤ ∑ x ∈ S, w x * S.sup' hS (dotProd u) :=
            Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (Finset.le_sup' (dotProd u) hx) (hwNonneg x hx)
      _ = (∑ x ∈ S, w x) * S.sup' hS (dotProd u) := (Finset.sum_mul S w (S.sup' hS (dotProd u))).symm
      _ = S.sup' hS (dotProd u) := by rw [hwSum, one_mul]

/-- Directional width satisfies submodularity whenever `conv(A) ∩ conv(B) ≠ ∅`. -/
theorem dirWidth_intersecting_hull_submodular {d : Nat} (u : Fin d → ℝ)
    (A B : Finset (Fin d → ℝ)) (hOverlap : ∃ p, InConvexHull A p ∧ InConvexHull B p) :
    dirWidth u (A ∪ B) + dirWidth u (A ∩ B) ≤ dirWidth u A + dirWidth u B := by
  rcases hOverlap with ⟨p, hpA, hpB⟩
  have hA : A.Nonempty := inConvexHull_nonempty hpA
  have hB : B.Nonempty := inConvexHull_nonempty hpB
  have hU : (A ∪ B).Nonempty := hA.mono Finset.subset_union_left
  obtain ⟨hMinA, hMaxA⟩ := inConvexHull_dot_bounds u hA hpA
  obtain ⟨hMinB, hMaxB⟩ := inConvexHull_dot_bounds u hB hpB
  have hGapNonneg :
      max (A.inf' hA (dotProd u)) (B.inf' hB (dotProd u)) ≤
        min (A.sup' hA (dotProd u)) (B.sup' hB (dotProd u)) :=
    le_trans (max_le hMinA hMinB) (le_min hMaxA hMaxB)
  have hMaxSum :
      A.sup' hA (dotProd u) ⊔ B.sup' hB (dotProd u) +
          min (A.sup' hA (dotProd u)) (B.sup' hB (dotProd u)) =
        A.sup' hA (dotProd u) + B.sup' hB (dotProd u) :=
    max_add_min _ _
  have hMinSum :
      A.inf' hA (dotProd u) ⊓ B.inf' hB (dotProd u) +
          max (A.inf' hA (dotProd u)) (B.inf' hB (dotProd u)) =
        A.inf' hA (dotProd u) + B.inf' hB (dotProd u) :=
    min_add_max _ _
  have hSupUnion : (A ∪ B).sup' hU (dotProd u) = A.sup' hA (dotProd u) ⊔ B.sup' hB (dotProd u) :=
    Finset.sup'_union hA hB (dotProd u)
  have hInfUnion : (A ∪ B).inf' hU (dotProd u) = A.inf' hA (dotProd u) ⊓ B.inf' hB (dotProd u) :=
    Finset.inf'_union hA hB (dotProd u)
  by_cases hI : (A ∩ B).Nonempty
  · have hSupInter :
        (A ∩ B).sup' hI (dotProd u) ≤ min (A.sup' hA (dotProd u)) (B.sup' hB (dotProd u)) :=
      Finset.sup'_le hI (dotProd u) fun x hx =>
        le_min
          (Finset.le_sup' (dotProd u) (Finset.mem_inter.mp hx).1)
          (Finset.le_sup' (dotProd u) (Finset.mem_inter.mp hx).2)
    have hInfInter :
        max (A.inf' hA (dotProd u)) (B.inf' hB (dotProd u)) ≤ (A ∩ B).inf' hI (dotProd u) :=
      Finset.le_inf' hI (dotProd u) fun x hx =>
        max_le
          (Finset.inf'_le (dotProd u) (Finset.mem_inter.mp hx).1)
          (Finset.inf'_le (dotProd u) (Finset.mem_inter.mp hx).2)
    unfold dirWidth
    rw [dif_pos hU, dif_pos hI, dif_pos hA, dif_pos hB, hSupUnion, hInfUnion]
    linarith
  · unfold dirWidth
    rw [dif_pos hU, dif_neg hI, dif_pos hA, dif_pos hB, hSupUnion, hInfUnion]
    linarith

/-- **Theorem B1.1 (`meanWidth_intersecting_hull_submodular`):**
Whenever `conv(A) ∩ conv(B) ≠ ∅`, finite-suite `meanWidth` obeys intersecting submodularity:
`meanWidth dirs (A ∪ B) + meanWidth dirs (A ∩ B) ≤ meanWidth dirs A + meanWidth dirs B`. -/
theorem meanWidth_intersecting_hull_submodular {d : Nat} (dirs : Finset (Fin d → ℝ))
    (A B : Finset (Fin d → ℝ)) (hOverlap : ∃ p, InConvexHull A p ∧ InConvexHull B p) :
    meanWidth dirs (A ∪ B) + meanWidth dirs (A ∩ B) ≤
      meanWidth dirs A + meanWidth dirs B := by
  unfold meanWidth
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun u _ => dirWidth_intersecting_hull_submodular u A B hOverlap

def geomE0 (i : Fin 2) : ℝ := if i.val = 0 then 1 else 0

def geomE1 (i : Fin 2) : ℝ := if i.val = 0 then 0 else 1

noncomputable def geomDirs : Finset (Fin 2 → ℝ) := {geomE0, geomE1}

def disjPtA0 (_ : Fin 2) : ℝ := 0

def disjPtA1 (i : Fin 2) : ℝ := if i.val = 0 then 0 else 1

def disjPtB0 (i : Fin 2) : ℝ := if i.val = 0 then 3 else 0

def disjPtB1 (i : Fin 2) : ℝ := if i.val = 0 then 3 else 1

noncomputable def disjHullA : Finset (Fin 2 → ℝ) := {disjPtA0, disjPtA1}
noncomputable def disjHullB : Finset (Fin 2 → ℝ) := {disjPtB0, disjPtB1}

/-- **Rule-2 Disjoint-Hull Submodularity Counter-Witness (`meanWidth_disjoint_hull_breaks_submodularity`):**
Without `conv(A) ∩ conv(B) ≠ ∅`, `disjHullA = {(0,0),(0,1)}` and `disjHullB = {(3,0),(3,1)}`
have disjoint convex hulls (`¬ ∃ p, InConvexHull disjHullA p ∧ InConvexHull disjHullB p`) and
strictly violate submodularity (`1 < 2`, i.e., `W(A) + W(B) < W(A ∪ B) + W(A ∩ B)`). -/
theorem meanWidth_disjoint_hull_breaks_submodularity :
    (¬ ∃ p, InConvexHull disjHullA p ∧ InConvexHull disjHullB p) ∧
    meanWidth geomDirs disjHullA + meanWidth geomDirs disjHullB <
      meanWidth geomDirs (disjHullA ∪ disjHullB) + meanWidth geomDirs (disjHullA ∩ disjHullB) := by
  have hDisj : ¬ ∃ p, InConvexHull disjHullA p ∧ InConvexHull disjHullB p := by
    rintro ⟨p, ⟨wA, _, _, hCoordA⟩, ⟨wB, _, hwSumB, hCoordB⟩⟩
    have hNeAB : disjPtA0 ≠ disjPtA1 := fun h => by
      have h1 := congrFun h 1
      simp [disjPtA0, disjPtA1] at h1
    have hNeBB : disjPtB0 ≠ disjPtB1 := fun h => by
      have h1 := congrFun h 1
      simp [disjPtB0, disjPtB1] at h1
    have hA0 : p 0 = 0 := by
      have hc := (hCoordA 0).symm
      rw [disjHullA, Finset.sum_pair hNeAB] at hc
      simpa [disjPtA0, disjPtA1] using hc
    have hB0 : p 0 = 3 := by
      have hc := (hCoordB 0).symm
      rw [disjHullB, Finset.sum_pair hNeBB] at hc
      simp only [disjPtB0, disjPtB1, Fin.val_zero] at hc
      rw [disjHullB, Finset.sum_pair hNeBB] at hwSumB
      linarith
    linarith
  have hNeE : geomE0 ≠ geomE1 := fun h => by
    have h0 := congrFun h 0
    simp [geomE0, geomE1] at h0
  have hDirsCard : (geomDirs.card : ℝ) = 2 := by
    rw [geomDirs, Finset.card_pair hNeE]
    norm_num
  have hEmptyInter : disjHullA ∩ disjHullB = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxA, hxB⟩
    have h0 : x 0 = 0 := by
      rcases Finset.mem_insert.mp hxA with rfl | hxA'
      · simp [disjPtA0]
      · rw [Finset.mem_singleton.mp hxA']
        simp [disjPtA1]
    have h3 : x 0 = 3 := by
      rcases Finset.mem_insert.mp hxB with rfl | hxB'
      · simp [disjPtB0]
      · rw [Finset.mem_singleton.mp hxB']
        simp [disjPtB1]
    linarith
  have hDotA0_e0 : dotProd geomE0 disjPtA0 = 0 := by simp [dotProd, Fin.sum_univ_two, geomE0, disjPtA0]
  have hDotA1_e0 : dotProd geomE0 disjPtA1 = 0 := by simp [dotProd, Fin.sum_univ_two, geomE0, disjPtA1]
  have hDotB0_e0 : dotProd geomE0 disjPtB0 = 3 := by
    simp [dotProd, Fin.sum_univ_two, geomE0, disjPtB0]
  have hDotB1_e0 : dotProd geomE0 disjPtB1 = 3 := by
    simp [dotProd, Fin.sum_univ_two, geomE0, disjPtB1]
  have hDotA0_e1 : dotProd geomE1 disjPtA0 = 0 := by simp [dotProd, Fin.sum_univ_two, geomE1, disjPtA0]
  have hDotA1_e1 : dotProd geomE1 disjPtA1 = 1 := by simp [dotProd, Fin.sum_univ_two, geomE1, disjPtA1]
  have hDotB0_e1 : dotProd geomE1 disjPtB0 = 0 := by simp [dotProd, Fin.sum_univ_two, geomE1, disjPtB0]
  have hDotB1_e1 : dotProd geomE1 disjPtB1 = 1 := by simp [dotProd, Fin.sum_univ_two, geomE1, disjPtB1]
  have hWA : meanWidth geomDirs disjHullA = 1 / 2 := by
    have hA_ne : disjHullA.Nonempty := ⟨disjPtA0, Finset.mem_insert_self _ _⟩
    have he0 : dirWidth geomE0 disjHullA = 0 := by
      unfold dirWidth
      rw [dif_pos hA_ne]
      have hs : disjHullA.sup' hA_ne (dotProd geomE0) = 0 :=
        le_antisymm (Finset.sup'_le hA_ne _ fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hDotA0_e0.le
          · rw [Finset.mem_singleton.mp hx']; exact hDotA1_e0.le)
          (le_trans hDotA0_e0.ge (Finset.le_sup' (dotProd geomE0) (Finset.mem_insert_self _ _)))
      have hi : disjHullA.inf' hA_ne (dotProd geomE0) = 0 :=
        le_antisymm (le_trans (Finset.inf'_le (dotProd geomE0) (Finset.mem_insert_self _ _)) hDotA0_e0.le)
          (Finset.le_inf' hA_ne _ fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hDotA0_e0.ge
            · rw [Finset.mem_singleton.mp hx']; exact hDotA1_e0.ge)
      rw [hs, hi, sub_self]
    have he1 : dirWidth geomE1 disjHullA = 1 := by
      unfold dirWidth
      rw [dif_pos hA_ne]
      have hs : disjHullA.sup' hA_ne (dotProd geomE1) = 1 :=
        le_antisymm (Finset.sup'_le hA_ne _ fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · linarith [hDotA0_e1]
          · rw [Finset.mem_singleton.mp hx']; exact hDotA1_e1.le)
          (le_trans hDotA1_e1.ge (Finset.le_sup' (dotProd geomE1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have hi : disjHullA.inf' hA_ne (dotProd geomE1) = 0 :=
        le_antisymm (le_trans (Finset.inf'_le (dotProd geomE1) (Finset.mem_insert_self _ _)) hDotA0_e1.le)
          (Finset.le_inf' hA_ne _ fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hDotA0_e1.ge
            · rw [Finset.mem_singleton.mp hx']; linarith [hDotA1_e1])
      rw [hs, hi, sub_zero]
    unfold meanWidth
    rw [hDirsCard, geomDirs, Finset.sum_pair hNeE, he0, he1]
    norm_num
  have hWB : meanWidth geomDirs disjHullB = 1 / 2 := by
    have hB_ne : disjHullB.Nonempty := ⟨disjPtB0, Finset.mem_insert_self _ _⟩
    have he0 : dirWidth geomE0 disjHullB = 0 := by
      unfold dirWidth
      rw [dif_pos hB_ne]
      have hs : disjHullB.sup' hB_ne (dotProd geomE0) = 3 :=
        le_antisymm (Finset.sup'_le hB_ne _ fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hDotB0_e0.le
          · rw [Finset.mem_singleton.mp hx']; exact hDotB1_e0.le)
          (le_trans hDotB0_e0.ge (Finset.le_sup' (dotProd geomE0) (Finset.mem_insert_self _ _)))
      have hi : disjHullB.inf' hB_ne (dotProd geomE0) = 3 :=
        le_antisymm (le_trans (Finset.inf'_le (dotProd geomE0) (Finset.mem_insert_self _ _)) hDotB0_e0.le)
          (Finset.le_inf' hB_ne _ fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hDotB0_e0.ge
            · rw [Finset.mem_singleton.mp hx']; exact hDotB1_e0.ge)
      rw [hs, hi, sub_self]
    have he1 : dirWidth geomE1 disjHullB = 1 := by
      unfold dirWidth
      rw [dif_pos hB_ne]
      have hs : disjHullB.sup' hB_ne (dotProd geomE1) = 1 :=
        le_antisymm (Finset.sup'_le hB_ne _ fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · linarith [hDotB0_e1]
          · rw [Finset.mem_singleton.mp hx']; exact hDotB1_e1.le)
          (le_trans hDotB1_e1.ge (Finset.le_sup' (dotProd geomE1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      have hi : disjHullB.inf' hB_ne (dotProd geomE1) = 0 :=
        le_antisymm (le_trans (Finset.inf'_le (dotProd geomE1) (Finset.mem_insert_self _ _)) hDotB0_e1.le)
          (Finset.le_inf' hB_ne _ fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hDotB0_e1.ge
            · rw [Finset.mem_singleton.mp hx']; linarith [hDotB1_e1])
      rw [hs, hi, sub_zero]
    unfold meanWidth
    rw [hDirsCard, geomDirs, Finset.sum_pair hNeE, he0, he1]
    norm_num
  have hWI : meanWidth geomDirs (disjHullA ∩ disjHullB) = 0 := by
    unfold meanWidth dirWidth
    rw [hEmptyInter]
    simp
  have hWU : meanWidth geomDirs (disjHullA ∪ disjHullB) = 2 := by
    have hU_ne : (disjHullA ∪ disjHullB).Nonempty := ⟨disjPtA0, Finset.mem_union_left _ (Finset.mem_insert_self _ _)⟩
    have he0 : dirWidth geomE0 (disjHullA ∪ disjHullB) = 3 := by
      unfold dirWidth
      rw [dif_pos hU_ne]
      have hs : (disjHullA ∪ disjHullB).sup' hU_ne (dotProd geomE0) = 3 :=
        le_antisymm (Finset.sup'_le hU_ne _ fun x hx => by
          rcases Finset.mem_union.mp hx with hxA | hxB
          · rcases Finset.mem_insert.mp hxA with rfl | hxA'
            · linarith [hDotA0_e0]
            · rw [Finset.mem_singleton.mp hxA']; linarith [hDotA1_e0]
          · rcases Finset.mem_insert.mp hxB with rfl | hxB'
            · exact hDotB0_e0.le
            · rw [Finset.mem_singleton.mp hxB']; exact hDotB1_e0.le)
          (le_trans hDotB0_e0.ge (Finset.le_sup' (dotProd geomE0) (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
      have hi : (disjHullA ∪ disjHullB).inf' hU_ne (dotProd geomE0) = 0 :=
        le_antisymm (le_trans (Finset.inf'_le (dotProd geomE0) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) hDotA0_e0.le)
          (Finset.le_inf' hU_ne _ fun x hx => by
            rcases Finset.mem_union.mp hx with hxA | hxB
            · rcases Finset.mem_insert.mp hxA with rfl | hxA'
              · exact hDotA0_e0.ge
              · rw [Finset.mem_singleton.mp hxA']; exact hDotA1_e0.ge
            · rcases Finset.mem_insert.mp hxB with rfl | hxB'
              · linarith [hDotB0_e0]
              · rw [Finset.mem_singleton.mp hxB']; linarith [hDotB1_e0])
      rw [hs, hi, sub_zero]
    have he1 : dirWidth geomE1 (disjHullA ∪ disjHullB) = 1 := by
      unfold dirWidth
      rw [dif_pos hU_ne]
      have hs : (disjHullA ∪ disjHullB).sup' hU_ne (dotProd geomE1) = 1 :=
        le_antisymm (Finset.sup'_le hU_ne _ fun x hx => by
          rcases Finset.mem_union.mp hx with hxA | hxB
          · rcases Finset.mem_insert.mp hxA with rfl | hxA'
            · linarith [hDotA0_e1]
            · rw [Finset.mem_singleton.mp hxA']; exact hDotA1_e1.le
          · rcases Finset.mem_insert.mp hxB with rfl | hxB'
            · linarith [hDotB0_e1]
            · rw [Finset.mem_singleton.mp hxB']; exact hDotB1_e1.le)
          (le_trans hDotA1_e1.ge (Finset.le_sup' (dotProd geomE1) (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      have hi : (disjHullA ∪ disjHullB).inf' hU_ne (dotProd geomE1) = 0 :=
        le_antisymm (le_trans (Finset.inf'_le (dotProd geomE1) (Finset.mem_union_left _ (Finset.mem_insert_self _ _))) hDotA0_e1.le)
          (Finset.le_inf' hU_ne _ fun x hx => by
            rcases Finset.mem_union.mp hx with hxA | hxB
            · rcases Finset.mem_insert.mp hxA with rfl | hxA'
              · exact hDotA0_e1.ge
              · rw [Finset.mem_singleton.mp hxA']; linarith [hDotA1_e1]
            · rcases Finset.mem_insert.mp hxB with rfl | hxB'
              · exact hDotB0_e1.ge
              · rw [Finset.mem_singleton.mp hxB']; linarith [hDotB1_e1])
      rw [hs, hi, sub_zero]
    unfold meanWidth
    rw [hDirsCard, geomDirs, Finset.sum_pair hNeE, he0, he1]
    norm_num
  refine ⟨hDisj, ?_⟩
  rw [hWA, hWB, hWI, hWU]
  norm_num

/-! ## 2. `W₁` Path Duality, Equal-TV Separation, & `CAT(0)` vs `S²` Geometry -/

/-- Cumulative mass of `p` on path vertices `{0, ..., k.val}`. -/
def cdfAt {n : Nat} (p : FinDist (Fin (n + 1))) (k : Fin n) : ℝ :=
  ∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i else 0

/-- 1-Wasserstein CDF-L1 distance on the unit-step path metric `{0, ..., n}`, matching the
Kantorovich–Rubinstein dual supremum over 1-Lipschitz observables (`lip1_expectation_diff_le_w1PathDist`
and `w1PathDist_attained_by_lip1`). -/
noncomputable def w1PathDist {n : Nat} (p q : FinDist (Fin (n + 1))) : ℝ :=
  ∑ k : Fin n, |cdfAt p k - cdfAt q k|

/-- Constructive 1-Lipschitz witness achieving equality in `w1PathDist p q`. -/
noncomputable def w1DualWitness {n : Nat} (p q : FinDist (Fin (n + 1))) (i : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n, if k.val < i.val then (if cdfAt q k ≤ cdfAt p k then (-1 : ℝ) else 1) else 0

theorem w1DualWitness_step {n : Nat} (p q : FinDist (Fin (n + 1))) (k : Fin n) :
    w1DualWitness p q k.succ - w1DualWitness p q k.castSucc =
      if cdfAt q k ≤ cdfAt p k then (-1 : ℝ) else 1 := by
  unfold w1DualWitness
  rw [← Finset.sum_sub_distrib]
  have hSingle :
      ∀ j ∈ (Finset.univ : Finset (Fin n)), j ≠ k →
        (if j.val < k.succ.val then (if cdfAt q j ≤ cdfAt p j then (-1 : ℝ) else 1) else 0) -
          (if j.val < k.castSucc.val then (if cdfAt q j ≤ cdfAt p j then (-1 : ℝ) else 1) else 0) = 0 := by
    intro j _ hne
    have hneVal : j.val ≠ k.val := fun h => hne (Fin.ext h)
    cases lt_or_gt_of_ne hneVal with
    | inl hlt =>
      have hlt1 : j.val < k.succ.val := Nat.lt_succ_of_lt hlt
      have hlt2 : j.val < k.castSucc.val := by
        rw [Fin.val_castSucc]
        exact hlt
      rw [if_pos hlt1, if_pos hlt2, sub_self]
    | inr hgt =>
      have hnot1 : ¬ j.val < k.succ.val := Nat.not_lt_of_ge hgt
      have hnot2 : ¬ j.val < k.castSucc.val := by
        rw [Fin.val_castSucc]
        exact Nat.not_lt_of_ge hgt.le
      rw [if_neg hnot1, if_neg hnot2, sub_self]
  rw [Finset.sum_eq_single k hSingle (fun h => absurd (Finset.mem_univ k) h)]
  have hk1 : k.val < k.succ.val := Nat.lt_succ_self k.val
  have hk2 : ¬ k.val < k.castSucc.val := by
    rw [Fin.val_castSucc]
    exact Nat.lt_irrefl k.val
  rw [if_pos hk1, if_neg hk2, sub_zero]

theorem w1DualWitness_lip1 {n : Nat} (p q : FinDist (Fin (n + 1))) (k : Fin n) :
    |w1DualWitness p q k.succ - w1DualWitness p q k.castSucc| ≤ 1 := by
  rw [w1DualWitness_step]
  split_ifs <;> norm_num

/-- Exact finite Abel summation-by-parts identity on `Fin (n + 1)`. -/
theorem abel_summation_fin : ∀ (n : Nat) (w f : Fin (n + 1) → ℝ),
    ∑ i : Fin (n + 1), w i * f i =
      (∑ i : Fin (n + 1), w i) * f ⟨n, Nat.lt_succ_self n⟩ -
        ∑ k : Fin n,
          (∑ i : Fin (n + 1), if i.val ≤ k.val then w i else 0) *
            (f k.succ - f k.castSucc)
  | 0, w, f => by
    simp
  | n + 1, w, f => by
    have hIH := abel_summation_fin n (fun i => w i.castSucc) (fun i => f i.castSucc)
    rw [Fin.sum_univ_castSucc (n := n + 1) (f := fun i => w i * f i)]
    rw [hIH]
    have hSumW :
        ∑ i : Fin (n + 2), w i =
          (∑ i : Fin (n + 1), w i.castSucc) + w (Fin.last (n + 1)) :=
      Fin.sum_univ_castSucc (n := n + 1) (f := w)
    rw [hSumW]
    rw [Fin.sum_univ_castSucc (n := n + 1)
      (f := fun k : Fin (n + 1) =>
        (∑ i : Fin (n + 2), if i.val ≤ k.val then w i else 0) * (f k.succ - f k.castSucc))]
    have hTail :
        ∑ k : Fin n,
            (∑ i : Fin (n + 2), if i.val ≤ k.castSucc.val then w i else 0) *
              (f k.castSucc.succ - f k.castSucc.castSucc) =
          ∑ k : Fin n,
            (∑ i : Fin (n + 1), if i.val ≤ k.val then w i.castSucc else 0) *
              (f k.succ.castSucc - f k.castSucc.castSucc) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hCdfEq :
          (∑ i : Fin (n + 2), if i.val ≤ k.castSucc.val then w i else 0) =
            ∑ i : Fin (n + 1), if i.val ≤ k.val then w i.castSucc else 0 := by
        rw [Fin.sum_univ_castSucc (n := n + 1)]
        have hLastFalse : ¬ (Fin.last (n + 1)).val ≤ k.castSucc.val := by
          rw [Fin.val_last, Fin.val_castSucc]
          exact Nat.not_le_of_gt (Nat.lt_succ_of_lt k.isLt)
        rw [if_neg hLastFalse, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_castSucc, Fin.val_castSucc]
      have hSuccEq : k.castSucc.succ = k.succ.castSucc := by
        ext
        simp
      rw [hCdfEq, hSuccEq]
    have hLastCdf :
        (∑ i : Fin (n + 2), if i.val ≤ (Fin.last n).val then w i else 0) =
          ∑ i : Fin (n + 1), w i.castSucc := by
      rw [Fin.sum_univ_castSucc (n := n + 1)]
      have hLastFalse : ¬ (Fin.last (n + 1)).val ≤ (Fin.last n).val := by
        rw [Fin.val_last, Fin.val_last]
        exact Nat.not_succ_le_self n
      rw [if_neg hLastFalse, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_castSucc, Fin.val_last]
      exact if_pos (Nat.le_of_lt_succ i.isLt)
    have hLastSucc : (Fin.last n).succ = (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) := by
      ext
      simp
    have hLastCast : (Fin.last n).castSucc = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc := by
      ext
      simp
    rw [hTail, hLastCdf, hLastSucc, hLastCast]
    have hLastEq : Fin.last (n + 1) = (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) := rfl
    rw [hLastEq]
    ring

/-- **Dual 1-Lipschitz Upper Bound (`lip1_expectation_diff_le_w1PathDist`):**
Every 1-Lipschitz observable on the path metric `Fin (n + 1)` has expectation gap bounded
above by `w1PathDist p q`. -/
theorem lip1_expectation_diff_le_w1PathDist {n : Nat}
    (p q : FinDist (Fin (n + 1))) (f : Fin (n + 1) → ℝ)
    (hLip : ∀ k : Fin n, |f k.succ - f k.castSucc| ≤ 1) :
    |∑ i : Fin (n + 1), p.w i * f i - ∑ i : Fin (n + 1), q.w i * f i| ≤
      w1PathDist p q := by
  have hDiff :
      ∑ i : Fin (n + 1), p.w i * f i - ∑ i : Fin (n + 1), q.w i * f i =
        ∑ i : Fin (n + 1), (p.w i - q.w i) * f i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hZero : ∑ i : Fin (n + 1), (p.w i - q.w i) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self]
  rw [hDiff, abel_summation_fin n (fun i => p.w i - q.w i) f, hZero, zero_mul, zero_sub, abs_neg]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  unfold w1PathDist cdfAt
  refine Finset.sum_le_sum fun k _ => ?_
  have hSub :
      (∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i - q.w i else 0) =
        (∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i else 0) -
          (∑ i : Fin (n + 1), if i.val ≤ k.val then q.w i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hSub, abs_mul]
  calc |∑ i : Fin (n + 1), (if i.val ≤ k.val then p.w i else 0) -
          ∑ i : Fin (n + 1), (if i.val ≤ k.val then q.w i else 0)| * |f k.succ - f k.castSucc|
      ≤ |∑ i : Fin (n + 1), (if i.val ≤ k.val then p.w i else 0) -
          ∑ i : Fin (n + 1), (if i.val ≤ k.val then q.w i else 0)| * 1 :=
        mul_le_mul_of_nonneg_left (hLip k) (abs_nonneg _)
    _ = |∑ i : Fin (n + 1), (if i.val ≤ k.val then p.w i else 0) -
          ∑ i : Fin (n + 1), (if i.val ≤ k.val then q.w i else 0)| := mul_one _

/-- **Kantorovich–Rubinstein Dual Attainment (`w1PathDist_attained_by_lip1`):**
The constructive 1-Lipschitz witness `w1DualWitness p q` attains `w1PathDist p q` with equality,
establishing that `w1PathDist p q` is the exact dual supremum over 1-Lipschitz observables. -/
theorem w1PathDist_attained_by_lip1 {n : Nat} (p q : FinDist (Fin (n + 1))) :
    (∀ k : Fin n, |w1DualWitness p q k.succ - w1DualWitness p q k.castSucc| ≤ 1) ∧
    ∑ i : Fin (n + 1), p.w i * w1DualWitness p q i -
      ∑ i : Fin (n + 1), q.w i * w1DualWitness p q i = w1PathDist p q := by
  refine ⟨w1DualWitness_lip1 p q, ?_⟩
  have hDiff :
      ∑ i : Fin (n + 1), p.w i * w1DualWitness p q i -
          ∑ i : Fin (n + 1), q.w i * w1DualWitness p q i =
        ∑ i : Fin (n + 1), (p.w i - q.w i) * w1DualWitness p q i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hZero : ∑ i : Fin (n + 1), (p.w i - q.w i) = 0 := by
    rw [Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self]
  rw [hDiff, abel_summation_fin n (fun i => p.w i - q.w i) (w1DualWitness p q),
    hZero, zero_mul, zero_sub, ← Finset.sum_neg_distrib]
  unfold w1PathDist cdfAt
  refine Finset.sum_congr rfl fun k _ => ?_
  have hSub :
      (∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i - q.w i else 0) =
        (∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i else 0) -
          (∑ i : Fin (n + 1), if i.val ≤ k.val then q.w i else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [hSub, w1DualWitness_step p q k]
  by_cases h : cdfAt q k ≤ cdfAt p k
  · rw [if_pos h]
    unfold cdfAt at h
    have hNonneg :
        0 ≤ (∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i else 0) -
          ∑ i : Fin (n + 1), if i.val ≤ k.val then q.w i else 0 :=
      sub_nonneg.mpr h
    rw [abs_of_nonneg hNonneg]
    ring
  · rw [if_neg h]
    unfold cdfAt at h
    have hNeg :
        (∑ i : Fin (n + 1), if i.val ≤ k.val then p.w i else 0) -
          ∑ i : Fin (n + 1), if i.val ≤ k.val then q.w i else 0 < 0 :=
      sub_neg.mpr (lt_of_not_ge h)
    rw [abs_of_neg hNeg]
    ring

noncomputable def pathP0 : FinDist (Fin 6) where
  w i := if i.val = 0 then 1 / 2 else if i.val = 1 then 1 / 2 else 0
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by
    have h3 : (3 : Fin 6).val = 3 := rfl
    have h4 : (4 : Fin 6).val = 4 := rfl
    have h5 : (5 : Fin 6).val = 5 := rfl
    simp [Fin.sum_univ_six, h3, h4, h5]
    norm_num

noncomputable def pathQNear : FinDist (Fin 6) where
  w i := if i.val = 1 then 1 else 0
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by
    have h3 : (3 : Fin 6).val = 3 := rfl
    have h4 : (4 : Fin 6).val = 4 := rfl
    have h5 : (5 : Fin 6).val = 5 := rfl
    simp [Fin.sum_univ_six, h3, h4, h5]

noncomputable def pathQFar : FinDist (Fin 6) where
  w i := if i.val = 1 then 1 / 2 else if i.val = 5 then 1 / 2 else 0
  nonneg i := by split_ifs <;> norm_num
  sum_eq_one := by
    have h3 : (3 : Fin 6).val = 3 := rfl
    have h4 : (4 : Fin 6).val = 4 := rfl
    have h5 : (5 : Fin 6).val = 5 := rfl
    simp [Fin.sum_univ_six, h3, h4, h5]
    norm_num

/-- **`W₁`-Agree vs. Equal-TV (`baseDist`) Separation (`w1_separates_equal_tv_and_baseDist`):**
`pathQNear` and `pathQFar` are tied at `tvDist pathP0 · = 1 / 2` and equal
`classicalBaseNormSpace.baseSeminorm (pathP0.w - ·.w) = 1`, refuting every TV-closed classifier,
while `w1PathDist pathP0 pathQNear = 1 / 2 < 5 / 2 = w1PathDist pathP0 pathQFar`. -/
theorem w1_separates_equal_tv_and_baseDist :
    (tvDist pathP0 pathQNear = 1 / 2 ∧ tvDist pathP0 pathQFar = 1 / 2) ∧
    ((classicalBaseNormSpace (Fin 6)).baseSeminorm (pathP0.w - pathQNear.w) =
      (classicalBaseNormSpace (Fin 6)).baseSeminorm (pathP0.w - pathQFar.w)) ∧
    (w1PathDist pathP0 pathQNear = 1 / 2 ∧ w1PathDist pathP0 pathQFar = 5 / 2 ∧
      w1PathDist pathP0 pathQNear < w1PathDist pathP0 pathQFar) ∧
    (∀ cert : FinDist (Fin 6) → Prop,
      Closed (fun μ ν => tvDist pathP0 μ = tvDist pathP0 ν) cert →
      ¬ ((∀ μ, w1PathDist pathP0 μ ≤ 1 → cert μ) ∧
          (∀ μ, cert μ → w1PathDist pathP0 μ ≤ 1))) := by
  have h3_6 : (3 : Fin 6).val = 3 := rfl
  have h4_6 : (4 : Fin 6).val = 4 := rfl
  have h5_6 : (5 : Fin 6).val = 5 := rfl
  have h3_5 : (3 : Fin 5).val = 3 := rfl
  have h4_5 : (4 : Fin 5).val = 4 := rfl
  have hTVNear : tvDist pathP0 pathQNear = 1 / 2 := by
    unfold tvDist
    simp [Fin.sum_univ_six, pathP0, pathQNear, h3_6, h4_6, h5_6]
    norm_num
  have hTVFar : tvDist pathP0 pathQFar = 1 / 2 := by
    unfold tvDist
    simp [Fin.sum_univ_six, pathP0, pathQFar, h3_6, h4_6, h5_6]
    norm_num
  have hBaseEq :
      (classicalBaseNormSpace (Fin 6)).baseSeminorm (pathP0.w - pathQNear.w) =
        (classicalBaseNormSpace (Fin 6)).baseSeminorm (pathP0.w - pathQFar.w) := by
    rw [classical_baseSeminorm_eq_l1, classical_baseSeminorm_eq_l1]
    simp [Fin.sum_univ_six, Pi.sub_apply, pathP0, pathQNear, pathQFar, h3_6, h4_6, h5_6]
    norm_num
  have hW1Near : w1PathDist pathP0 pathQNear = 1 / 2 := by
    unfold w1PathDist cdfAt
    rw [Fin.sum_univ_five]
    simp [Fin.sum_univ_six, pathP0, pathQNear, h3_6, h4_6, h5_6, h3_5, h4_5]
    norm_num
  have hW1Far : w1PathDist pathP0 pathQFar = 5 / 2 := by
    unfold w1PathDist cdfAt
    rw [Fin.sum_univ_five]
    simp [Fin.sum_univ_six, pathP0, pathQFar, h3_6, h4_6, h5_6, h3_5, h4_5]
    norm_num
  have hW1Lt : w1PathDist pathP0 pathQNear < w1PathDist pathP0 pathQFar := by
    rw [hW1Near, hW1Far]
    norm_num
  have hCert :
      ∀ cert : FinDist (Fin 6) → Prop,
        Closed (fun μ ν => tvDist pathP0 μ = tvDist pathP0 ν) cert →
        ¬ ((∀ μ, w1PathDist pathP0 μ ≤ 1 → cert μ) ∧
            (∀ μ, cert μ → w1PathDist pathP0 μ ≤ 1)) := by
    intro cert hCl
    have hYes : w1PathDist pathP0 pathQNear ≤ 1 := by linarith
    have hNo : ¬ w1PathDist pathP0 pathQFar ≤ 1 := by linarith
    exact (agree_refutes_closed_cert
      (PropU := fun μ => w1PathDist pathP0 μ ≤ 1)
      (Agree := fun μ ν => tvDist pathP0 μ = tvDist pathP0 ν)
      (hTVNear.trans hTVFar.symm) hYes hNo cert hCl).2.2
  exact ⟨⟨hTVNear, hTVFar⟩, hBaseEq, ⟨hW1Near, hW1Far, hW1Lt⟩, hCert⟩

/-- Squared Euclidean distance on `Fin d → ℝ`. -/
def sqDist {d : Nat} (x y : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (x k - y k) ^ 2

/-- **Exact `CAT(0)` Bruhat–Tits CN Identity in `ℝ^d` (`euclidean_cat0_cn_identity`):**
`d(z, (x+y)/2)^2 = (1/2) d(z, x)^2 + (1/2) d(z, y)^2 - (1/4) d(x, y)^2` in every dimension `d`. -/
theorem euclidean_cat0_cn_identity {d : Nat} (x y z : Fin d → ℝ) :
    sqDist z (fun k => (x k + y k) / 2) =
      (1 / 2 : ℝ) * sqDist z x + (1 / 2 : ℝ) * sqDist z y - (1 / 4 : ℝ) * sqDist x y := by
  unfold sqDist
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Unit-sphere geodesic distance `arccos ⟨u, v⟩` on `S² ⊂ ℝ³`. -/
noncomputable def sphereDist (u v : Fin 3 → ℝ) : ℝ :=
  Real.arccos (dotProd u v)

noncomputable def spherePtX (i : Fin 3) : ℝ :=
  if i.val = 0 then 1 / 2 else if i.val = 1 then Real.sqrt 3 / 2 else 0

noncomputable def spherePtY (i : Fin 3) : ℝ :=
  if i.val = 0 then 1 / 2 else if i.val = 1 then -(Real.sqrt 3 / 2) else 0

def spherePtM (i : Fin 3) : ℝ :=
  if i.val = 0 then 1 else 0

def spherePtZ (i : Fin 3) : ℝ :=
  if i.val = 0 then -1 else 0

/-- **Positive-Curvature `S²` CN Counter-Witness (`sphere_s2_breaks_cat0_cn_inequality`):**
`spherePtM = (1, 0, 0)` is the exact unit-sphere geodesic midpoint of `spherePtX = (1/2, √3/2, 0)`
and `spherePtY = (1/2, -√3/2, 0)` (all distance `π / 3` from `spherePtM`, `2π / 3` apart), yet
from antipode `spherePtZ = (-1, 0, 0)` the `CAT(0)` CN inequality fails strictly (`π² / 3 < π²`). -/
theorem sphere_s2_breaks_cat0_cn_inequality :
    (dotProd spherePtX spherePtX = 1 ∧ dotProd spherePtY spherePtY = 1 ∧
      dotProd spherePtM spherePtM = 1 ∧ dotProd spherePtZ spherePtZ = 1) ∧
    (sphereDist spherePtX spherePtM = Real.pi / 3 ∧
      sphereDist spherePtY spherePtM = Real.pi / 3 ∧
      sphereDist spherePtX spherePtY = 2 * Real.pi / 3) ∧
    ((1 / 2 : ℝ) * (sphereDist spherePtZ spherePtX) ^ 2 +
        (1 / 2 : ℝ) * (sphereDist spherePtZ spherePtY) ^ 2 -
        (1 / 4 : ℝ) * (sphereDist spherePtX spherePtY) ^ 2 <
      (sphereDist spherePtZ spherePtM) ^ 2) := by
  have hSq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hUnitX : dotProd spherePtX spherePtX = 1 := by
    simp only [dotProd, Fin.sum_univ_three, spherePtX, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [hSq3]
  have hUnitY : dotProd spherePtY spherePtY = 1 := by
    simp only [dotProd, Fin.sum_univ_three, spherePtY, Fin.val_zero, Fin.val_one, Fin.val_two]
    nlinarith [hSq3]
  have hUnitM : dotProd spherePtM spherePtM = 1 := by
    simp [dotProd, Fin.sum_univ_three, spherePtM]
  have hUnitZ : dotProd spherePtZ spherePtZ = 1 := by
    simp [dotProd, Fin.sum_univ_three, spherePtZ]
  have hArccosHalf : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  have hArccosNegHalf : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    rw [Real.arccos_neg, hArccosHalf]
    ring
  have hXM : sphereDist spherePtX spherePtM = Real.pi / 3 := by
    unfold sphereDist dotProd
    rw [Fin.sum_univ_three]
    have hDot : spherePtX 0 * spherePtM 0 + spherePtX 1 * spherePtM 1 +
        spherePtX 2 * spherePtM 2 = 1 / 2 := by
      simp [spherePtX, spherePtM]
    rw [hDot, hArccosHalf]
  have hYM : sphereDist spherePtY spherePtM = Real.pi / 3 := by
    unfold sphereDist dotProd
    rw [Fin.sum_univ_three]
    have hDot : spherePtY 0 * spherePtM 0 + spherePtY 1 * spherePtM 1 +
        spherePtY 2 * spherePtM 2 = 1 / 2 := by
      simp [spherePtY, spherePtM]
    rw [hDot, hArccosHalf]
  have hXY : sphereDist spherePtX spherePtY = 2 * Real.pi / 3 := by
    unfold sphereDist dotProd
    rw [Fin.sum_univ_three]
    have hDot : spherePtX 0 * spherePtY 0 + spherePtX 1 * spherePtY 1 +
        spherePtX 2 * spherePtY 2 = -(1 / 2 : ℝ) := by
      simp only [spherePtX, spherePtY, Fin.val_zero, Fin.val_one, Fin.val_two]
      nlinarith [hSq3]
    rw [hDot, hArccosNegHalf]
  have hZX : sphereDist spherePtZ spherePtX = 2 * Real.pi / 3 := by
    unfold sphereDist dotProd
    rw [Fin.sum_univ_three]
    have hDot : spherePtZ 0 * spherePtX 0 + spherePtZ 1 * spherePtX 1 +
        spherePtZ 2 * spherePtX 2 = -(1 / 2 : ℝ) := by
      simp [spherePtZ, spherePtX]
    rw [hDot, hArccosNegHalf]
  have hZY : sphereDist spherePtZ spherePtY = 2 * Real.pi / 3 := by
    unfold sphereDist dotProd
    rw [Fin.sum_univ_three]
    have hDot : spherePtZ 0 * spherePtY 0 + spherePtZ 1 * spherePtY 1 +
        spherePtZ 2 * spherePtY 2 = -(1 / 2 : ℝ) := by
      simp [spherePtZ, spherePtY]
    rw [hDot, hArccosNegHalf]
  have hZM : sphereDist spherePtZ spherePtM = Real.pi := by
    unfold sphereDist dotProd
    rw [Fin.sum_univ_three]
    have hDot : spherePtZ 0 * spherePtM 0 + spherePtZ 1 * spherePtM 1 +
        spherePtZ 2 * spherePtM 2 = -1 := by
      simp [spherePtZ, spherePtM]
    rw [hDot, Real.arccos_neg_one]
  refine ⟨⟨hUnitX, hUnitY, hUnitM, hUnitZ⟩, ⟨hXM, hYM, hXY⟩, ?_⟩
  rw [hZX, hZY, hXY, hZM]
  have hPiSq : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

/-! ## 3. Cross-Pillar Coupling & Two Proved Non-Entailments (`验 ⊭ / 独 ⊭`) -/

/-- Two-point distribution family witnessing `W₁`-near (`false`) vs `W₁`-far (`true`) at equal TV. -/
noncomputable def w1Pair (b : Bool) : FinDist (Fin 6) :=
  if b then pathQFar else pathQNear

/-- Boolean `W₁ ≤ 1` predicate along `w1Pair`. -/
def w1NearBool (b : Bool) : Bool := !b

theorem w1NearBool_iff_le_one (b : Bool) :
    w1NearBool b = true ↔ w1PathDist pathP0 (w1Pair b) ≤ 1 := by
  have hNear := w1_separates_equal_tv_and_baseDist.2.2.1.1
  have hFar := w1_separates_equal_tv_and_baseDist.2.2.1.2.1
  cases b
  · show true = true ↔ w1PathDist pathP0 pathQNear ≤ 1
    exact ⟨fun _ => by linarith, fun _ => rfl⟩
  · show false = true ↔ w1PathDist pathP0 pathQFar ≤ 1
    exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => by linarith⟩

/-- **Cross-Pillar Coupling (`w1_tv_window_split_coarsens_to_kl_witness`):**
Chains Pillar 3 (`W₁`-agree vs equal-TV separation on `Fin 6`, via `w1NearBool_iff_le_one`)
through Pillar 1 (`fiberSplit_coarsen`) to Pillar 2 (`fiberSplit_iff_exists_kl_witness`): any
TV-factoring window `q : FinDist (Fin 6) → Q` both splits the `W₁ ≤ 1` fiber AND admits a
full-support prior witness whose `q`-pushforward `klDiv` vanishes while the `W₁ ≤ 1` `klDiv`
stays strictly positive. -/
theorem w1_tv_window_split_coarsens_to_kl_witness {Q : Type} [DecidableEq Q]
    (q : FinDist (Fin 6) → Q)
    (hFactor : ∀ μ ν, tvDist pathP0 μ = tvDist pathP0 ν → q μ = q ν)
    (ν : Bool → ℝ) (hν : ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ ν) :
    FiberSplit q (fun μ => w1PathDist pathP0 μ ≤ 1) ∧
    (∃ μ : Bool → ℝ, ProbabilityCore.DonskerVaradhan.IsFullSupportPrior Finset.univ μ ∧
      ProbabilityCore.klDiv (Finset.univ.image (fun b => q (w1Pair b)))
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun b => q (w1Pair b)) μ)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ (fun b => q (w1Pair b)) ν) = 0 ∧
      0 < ProbabilityCore.klDiv (Finset.univ.image w1NearBool)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ w1NearBool μ)
        (ProbabilityCore.RelativeEntropyDPI.push Finset.univ w1NearBool ν)) := by
  have hTVEq : tvDist pathP0 pathQNear = tvDist pathP0 pathQFar :=
    w1_separates_equal_tv_and_baseDist.1.1.trans w1_separates_equal_tv_and_baseDist.1.2.symm
  have hNearLe : w1PathDist pathP0 pathQNear ≤ 1 :=
    (w1NearBool_iff_le_one false).mp rfl
  have hFarGt : ¬ w1PathDist pathP0 pathQFar ≤ 1 := fun hLe =>
    Bool.false_ne_true ((w1NearBool_iff_le_one true).mpr hLe)
  have hTVSplit : FiberSplit (fun μ => tvDist pathP0 μ) (fun μ => w1PathDist pathP0 μ ≤ 1) :=
    ⟨pathQNear, pathQFar, hTVEq, hNearLe, hFarGt⟩
  have hQSplit : FiberSplit q (fun μ => w1PathDist pathP0 μ ≤ 1) :=
    fiberSplit_coarsen hFactor hTVSplit
  have hTVBoolSplit :
      FiberSplit (fun b => tvDist pathP0 (w1Pair b)) (fun b => w1NearBool b = true) :=
    ⟨false, true, hTVEq, rfl, Bool.false_ne_true⟩
  have hBoolSplit : FiberSplit (fun b => q (w1Pair b)) (fun b => w1NearBool b = true) :=
    fiberSplit_coarsen (fun _ _ h => hFactor _ _ h) hTVBoolSplit
  exact ⟨hQSplit, (fiberSplit_iff_exists_kl_witness (fun b => q (w1Pair b)) w1NearBool ν hν).mp hBoolSplit⟩

/-- Finite prefix of an infinite trace of `Fin 6` path distributions up to horizon `T`. -/
def w1Prefix (T : Nat) (t : Nat → FinDist (Fin 6)) (k : Nat) : Option (FinDist (Fin 6)) :=
  if k ≤ T then some (t k) else none

/-- Stationary good trace staying within `w1PathDist ≤ 1` for all `k`. -/
noncomputable def w1StayNear : Nat → FinDist (Fin 6) := fun _ => pathQNear

/-- Adversarial trace agreeing with `w1StayNear` up to `T`, then jumping to `pathQFar` (`5/2 > 1`). -/
noncomputable def w1JumpAfter (T : Nat) (k : Nat) : FinDist (Fin 6) :=
  if k ≤ T then pathQNear else pathQFar

/-- **Verification Non-Entailment on Pillar 3 Traces (`验 ⊭`, `w1_prefix_monitor_cannot_certify_tail`):**
For every prefix horizon `T`, `w1StayNear` stays within `w1PathDist pathP0 · ≤ 1` forever while
`w1JumpAfter T` breaches it after step `T`; hence by `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`,
any sound finite-prefix Boolean refuter must pass `w1JumpAfter T`. -/
theorem w1_prefix_monitor_cannot_certify_tail (T : Nat) :
    (∀ k : Nat, w1PathDist pathP0 (w1StayNear k) ≤ 1) ∧
    (¬ ∀ k : Nat, w1PathDist pathP0 (w1JumpAfter T k) ≤ 1) ∧
    (∀ refutes : (Nat → Option (FinDist (Fin 6))) → Bool,
      (∀ t, (∀ k : Nat, w1PathDist pathP0 (t k) ≤ 1) → refutes (w1Prefix T t) = false) →
        refutes (w1Prefix T (w1JumpAfter T)) = false) := by
  have hStay : ∀ k : Nat, w1PathDist pathP0 (w1StayNear k) ≤ 1 := fun _ => by
    dsimp only [w1StayNear]
    linarith [w1_separates_equal_tv_and_baseDist.2.2.1.1]
  have hJump : ¬ ∀ k : Nat, w1PathDist pathP0 (w1JumpAfter T k) ≤ 1 := by
    intro hAll
    have hBad := hAll (T + 1)
    unfold w1JumpAfter at hBad
    rw [if_neg (Nat.not_succ_le_self T)] at hBad
    linarith [w1_separates_equal_tv_and_baseDist.2.2.1.2.1]
  have hAgree : w1Prefix T w1StayNear = w1Prefix T (w1JumpAfter T) := by
    funext k
    unfold w1Prefix w1StayNear w1JumpAfter
    by_cases hk : k ≤ T <;> simp [hk]
  exact ⟨hStay, hJump, fun refutes hSound =>
    sound_prefix_monitor_passes_bad w1Prefix T
      (TailProp := fun t => ∀ k : Nat, w1PathDist pathP0 (t k) ≤ 1)
      hAgree hStay refutes hSound⟩

/-- **Independence Non-Entailment from Pillar 3 Carriers (`独 ⊭`, `geometric_capacity_not_entails_target`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, the Third Mother Pillar carrier
conjunction (`ExteriorCARLaw 2`, `TwoLayerObstructionWitness 2 1`, and `w1PathDist` separation)
does NOT entail any evaluative predicate `Target : V → Prop` having a counter-witness `¬ Target v₀`.
Complexity-class separations (`P ≠ NP`, `P ≠ BQP`, `P ⊄ NC¹`) lie outside this scope. -/
theorem geometric_capacity_not_entails_target {V : Type} (Target : V → Prop)
    {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ (_ : Unit) (v : V),
      (ExteriorCARLaw 2 ∧ TwoLayerObstructionWitness 2 1 ∧
        w1PathDist pathP0 pathQNear < w1PathDist pathP0 pathQFar) → Target v) := by
  have hHold :
      ExteriorCARLaw 2 ∧ TwoLayerObstructionWitness 2 1 ∧
        w1PathDist pathP0 pathQNear < w1PathDist pathP0 pathQFar :=
    ⟨exterior_car_holds 2,
      two_layer_obstruction_synthesis (n := 2) (δ := 1) (Nat.lt_succ_self 1),
      w1_separates_equal_tv_and_baseDist.2.2.1.2.2⟩
  have hInd :
      ParamIndep (fun (_ : Unit) (_ : V) =>
        ExteriorCARLaw 2 ∧ TwoLayerObstructionWitness 2 1 ∧
          w1PathDist pathP0 pathQNear < w1PathDist pathP0 pathQFar) :=
    paramIndep_of_dynamics (fun _ =>
      ExteriorCARLaw 2 ∧ TwoLayerObstructionWitness 2 1 ∧
        w1PathDist pathP0 pathQNear < w1PathDist pathP0 pathQFar)
  exact hInd.cannot_entail (d := ()) (v := v₀) hHold hFails

end CrossScaleUnification
