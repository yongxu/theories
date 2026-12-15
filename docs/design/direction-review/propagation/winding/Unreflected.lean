import FlatCover

/-! A causal path from the first emission to a different lift of
the last event predicts a direct light return to the same central
observer if the path is left unobstructed. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {D : Type*} [Group D] {A : Ruler (ℝ × V)}
variable (Q : Cover A g D) {x y z : ℝ × V}
  {C R : Clock A.flat.frame p} {s u j k r v : ℝ}

namespace Cover

/-- The equality and the direction specify a straight null segment
in the convex cover. No reflected leg or relay is involved. -/
def SelfReturn (C : Clock A.flat.frame p) (s k : ℝ) :=
  s ∈ C.duration ∧ ∃ t ∈ C.duration, s < t ∧ t ≤ k ∧
    ∃ n : D, n ≠ 1 ∧
      let z := (Q.step n).atPoint (C.pos t) - C.pos s
      z ≠ 0 ∧ Future z ∧ g.tensor z z = 0

variable {Q}

theorem clean (no : ¬ Q.SelfReturn C s k) (i : s ∈ C.duration) (j : k ∈ C.duration)
    (h : s ≤ k) {n : D}
    (path : LocalFrame.Joined A.flat.region (A.flat.frame.causal g)
      (C.pos s) ((Q.step n).atPoint (C.pos k))) : n = 1 := by
  by_contra ne
  let z (t) := (Q.step n).atPoint (C.pos t) - C.pos s
  let a (t) := (z t).1 - ‖(z t).2‖
  have b : a s < 0 := sub_neg.mpr (not_le.mp (Q.apart n ne _ (C.inside _ i)))
  have e : 0 ≤ a k := sub_nonneg.mpr (needed p (A := A.flat) path)
  have subset : Icc s k ⊆ C.duration := (convex_iff_ordConnected.mp C.interval).out i j
  have cont : ContinuousOn a (Icc s k) := by
    intro t ht
    have v := subset ht
    have c : ContinuousAt z t :=
      (((Q.step n).smooth _ (C.inside _ v)).continuousAt.comp
        (C.time _ v).continuousAt).sub_const _
    exact (c.fst.sub c.snd.norm).continuousWithinAt
  obtain ⟨t,r,v⟩ := intermediate_value_Icc h cont (show 0 ∈ Icc (a s) (a k) from ⟨b.le,e⟩)
  have st : s < t := lt_of_le_of_ne r.1 (by intro m; rw [← m] at v; exact b.ne v)
  have eq : (z t).1 = ‖(z t).2‖ := sub_eq_zero.mp v
  apply no
  refine ⟨i,t,subset r,st,r.2,n,ne,?_,eq.ge,?_⟩
  · intro same
    have u : (Q.step n).atPoint (C.pos t) = C.pos s := sub_eq_zero.mp same
    have w : (Q.step n⁻¹).atPoint (C.pos s) = C.pos t := by
      rw [← u,← Q.mul _ _ _ (C.inside _ (subset r)),inv_mul_cancel,Q.id _ (C.inside _ (subset r))]
    exact Q.apart n⁻¹ (inv_ne_one.mpr ne) _ (C.inside _ i)
      (by rw [w]; exact (C.strict i (subset r) st).le)
  · change g.tensor (z t) (z t) = 0
    rw [Metric.tensor_apply,g.square,eq,sq,sub_self]

end Cover
end
end Radar.Gradiometer
