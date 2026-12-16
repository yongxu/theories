import ObserversLight

/-! A two-sided causal rereading cannot collapse its clock, even in
zero or infinite spatial dimension. No surjectivity is required. -/
namespace Radar
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
theorem Chart.injective (F : Chart V) (h : F.Reflects) : Function.Injective F.act := by
  intro z w eq
  have d : F.act (z-w) = 0 := by rw [map_sub,eq,sub_self]
  exact sub_eq_zero.mp (Relay.pointed (h _ (by rw [d]; simp [Future]))
    (h _ (by rw [map_neg,d]; simp [Future])))

namespace Metric
variable (g : Metric V)

theorem positive_scale (F : Chart V) (h : F.Reflects) :
    0 < g.tensor (F.act (1,0)) (F.act (1,0)) := by
  have ok := F.moves (1,0) (by simp [Future])
  have w : 0 ≤ g.tensor (F.act (1,0)) (F.act (1,0)) := ((g.future_iff _).mp ok).2
  refine w.lt_of_ne ?_
  intro z
  have future (x : V) : Future (0,x) ∨ Future (-(0,x) : ℝ × V) := by
    have b : 0 ≤ g.tensor (F.act (0,x)) (F.act (0,x)) := by
      rw [g.change_form F h,← z,zero_mul]
    rcases g.oriented.covers _ b with u|u
    · exact .inl (h _ u)
    · exact .inr (h _ (by rwa [map_neg]))
  have xr : (F.act (1,0)).2 = 0 := by
    have q := future (F.act (1,0)).2
    simpa [Future] using q
  have tr : (F.act (1,0)).1 = 0 := by
    simpa [tensor_apply,xr,eq_comm] using z
  have eq := F.injective h ((Prod.ext tr xr).trans (map_zero F.act).symm)
  exact one_ne_zero (congrArg Prod.fst eq : (1:ℝ) = 0)

end Metric
end
end Radar
