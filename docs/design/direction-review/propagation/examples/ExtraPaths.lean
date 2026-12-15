import SplitFrame
import ReadingDimension

/-! Projection discards a nonpositive term but preserves time.
Lift a path at fixed hidden point or project any path, including
one which makes an excursion and returns to the common slice. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)

namespace Split
variable (P : Split g h)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  (F : LocalFrame U (ℝ × V)) (μ : ℝ)

open LocalFrame

theorem time_part (x v : U × Plane) :
    ((P.frame F μ).back x v).1 = (F.back x.1 v.1).1 := by
  rw [← P.time ((P.frame F μ).back x v)]
  exact congrArg Prod.fst (P.base_both _ _)

theorem measured (x u v : U × Plane) :
    (P.frame F μ).metricAt h x u v =
    F.metricAt g x.1 u.1 v.1 - dot ((cap μ).back x.2 u.2) ((cap μ).back x.2 v.2) := by
  rw [metric_read,P.units,P.back,P.back,P.base_both,P.base_both,P.side_both,P.side_both]
  rfl

theorem intrinsic (z : Plane) (x v w : U) :
    (P.frame F μ).metricAt h (x,z) (v,0) (w,0) = F.metricAt g x v w := by
  rw [P.measured]
  simp [dot]

theorem project {x v : U × Plane} (a : (P.frame F μ).causal h x v) : F.causal g x.1 v.1 := by
  rw [causal,P.time_part,P.measured] at a
  refine ⟨a.1,le_trans ?_ (sub_nonneg.mp a.2)⟩
  unfold dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem lift {x v : U} (z : Plane) (a : F.causal g x v) :
    (P.frame F μ).causal h (x,z) (v,0) := by
  rw [causal,P.time_part,P.intrinsic]
  exact a

theorem projected {x y : U × Plane} (p : (P.frame F μ).Reaches h x y) : F.Reaches g x.1 y.1 := by
  induction p with
  | join _ _ a b => exact a.join b
  | segment c d i a b =>
    refine Joined.segment (fun t => (c t).1) (fun t => (d t).1)
      (fun t j => (i t j).1) ?_ (fun t j => P.project F μ (b t j))
    intro t j
    exact (ContinuousLinearMap.fst ℝ U Plane).hasFDerivAt.comp_hasDerivAt t (a t j)

theorem stay {x y : U} {z : Plane} (s : z ∈ part μ) (p : F.Reaches g x y) :
    (P.frame F μ).Reaches h (x,z) (y,z) := by
  induction p with
  | join _ _ a b => exact a.join b
  | segment c d i a b =>
    exact Joined.segment (fun t => (c t,z)) (fun t => (d t,0))
      (fun t j => ⟨i t j,s⟩) (fun t j => (a t j).prodMk (hasDerivAt_const t z))
      (fun t j => P.lift F μ z (b t j))

theorem routes (x y : U) {z : Plane} (s : z ∈ part μ) :
    (P.frame F μ).Reaches h (x,z) (y,z) ↔ F.Reaches g x y :=
  ⟨fun p => P.projected F μ p,P.stay F μ s⟩

theorem control {τ : U → ℝ} (t : F.TimeControl g τ) :
    (P.frame F μ).TimeControl h (fun y => τ y.1) := by
  refine ⟨fun y i => (t.diff _ i.1).comp y differentiableAt_fst,?_⟩
  intro x i
  obtain ⟨c,p,n⟩ := t.bounds _ i.1
  let G := P.frame F μ
  let a := ‖G.vec x‖ + 1
  let b := ‖F.back x.1‖ + 1
  have ap : 0 < a := by unfold a; positivity
  have bp : 0 < b := by unfold b; positivity
  have m : ContinuousAt G.vec x := (G.smooth _ i).continuousAt
  have d : ContinuousAt F.back x.1 := (F.dual _ i.1).continuousAt
  have u : ContinuousAt (@Prod.fst U Plane) x := continuousAt_fst
  refine ⟨a*b*c,by positivity,?_⟩
  filter_upwards [m.norm.eventually (gt_mem_nhds (lt_add_one _)),
    u.eventually (d.norm.eventually (gt_mem_nhds (lt_add_one _))),
    u.eventually n,u.eventually (F.opened.mem_nhds i.1)] with y q r k j
  intro v w
  have go := P.project F μ w
  have val : ‖G.back y v‖ = ‖F.back y.1 v.1‖ := by
    rw [simple_norm ((G.causal_iff h _ _).mp w),simple_norm ((F.causal_iff g _ _).mp go)]
    exact P.time_part F μ _ _
  have e : ‖v‖ ≤ a*‖G.back y v‖ :=
    (congrArg norm (G.onto y v)).ge.trans (((G.vec y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right q.le (norm_nonneg _)))
  have f : ‖F.back y.1 v.1‖ ≤ b*‖v.1‖ := ((F.back y.1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right r.le (norm_nonneg _))
  have D := (t.diff _ j).hasFDerivAt.comp y (ContinuousLinearMap.fst ℝ U Plane).hasFDerivAt
  have E : fderiv ℝ (fun z : U × Plane => τ z.1) y v = fderiv ℝ τ y.1 v.1 :=
    DFunLike.congr_fun D.fderiv v
  rw [val] at e
  rw [E,mul_assoc,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left (f.trans
    (mul_le_mul_of_nonneg_left (k _ go) bp.le)) ap.le)

end Split
end
end Radar.Optics.Extra
