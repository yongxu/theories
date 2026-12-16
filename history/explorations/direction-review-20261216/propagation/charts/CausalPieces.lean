import Overlap

/-! Subsegments and order intervals for the actual, finitely joined
paths. The relation includes events that can only be reached by a detour. -/
namespace Radar.LocalFrame
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

abbrev Reaches (F : LocalFrame U (W)) (g : Metric V) (x y : U) :=
  Joined F.region (F.causal g) x y

theorem endpoints (h : F.Reaches g x y) : x ∈ F.region ∧ y ∈ F.region := by
  induction h with
  | join _ _ a b => exact ⟨a.1,b.2⟩
  | segment _ _ i _ _ =>
    exact ⟨i _ (left_mem_Icc.mpr zero_le_one),i _ (right_mem_Icc.mpr zero_le_one)⟩

theorem stationary (g : Metric V) (i : x ∈ F.region) : F.Reaches g x x := by
  apply Joined.segment (fun _ => x) (fun _ => 0) (fun _ _ => i)
    (fun t _ => hasDerivAt_const t _)
  intro _ _
  rw [causal_iff,map_zero]
  simp [Future]

theorem causal_scale (h : F.causal g x v) {a : ℝ} (p : 0 ≤ a) :
    F.causal g x (a • v) := by
  rw [causal_iff,map_smul]
  exact Future.stretch p ((F.causal_iff g x v).mp h)

theorem piece {c d : ℝ → U} {a b : ℝ}
    (i : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ F.region)
    (r : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt c (d t) t)
    (h : ∀ t ∈ Icc (0:ℝ) 1, F.causal g (c t) (d t))
    (p : 0 ≤ a) (q : a ≤ b) (s : b ≤ 1) :
    F.Reaches g (c a) (c b) := by
  let f := fun t : ℝ => a + t * (b-a)
  have e (t) (j : t ∈ Icc (0:ℝ) 1) : f t ∈ Icc (0:ℝ) 1 :=
    ⟨add_nonneg p (mul_nonneg j.1 (sub_nonneg.mpr q)),
      (show f t ≤ b by unfold f; nlinarith [j.2]).trans s⟩
  have z : F.Reaches g ((c ∘ f) 0) ((c ∘ f) 1) := by
    refine .segment _ (fun t => (b-a) • d (f t)) (fun t j => i _ (e t j)) ?_
      (fun t j => causal_scale (h _ (e t j)) (sub_nonneg.mpr q))
    intro t j
    have df : HasDerivAt f (b-a) t := by
      simpa [f] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a
    exact (r _ (e t j)).scomp t df
  simpa [f] using z

/-- Every order interval with initial point x and endpoint sufficiently close
to x fits inside the prescribed neighborhood. -/
def Tight (F : LocalFrame U (W)) (g : Metric V) :=
  ∀ x ∈ F.region, ∀ N ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, ∀ z,
    F.Reaches g x z → F.Reaches g z y → z ∈ N

end
end Radar.LocalFrame
