import FiniteReading

/-! A handoff may accidentally reverse handedness. Test just
one extra family of relabellings, reflections fixing the axis,
without even requiring them to be available future operations. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

open Dao.Core.Continuation

def LostHand (g : Metric V) (e : V) (ask : End V → Prop) :=
  ∀ {P Q}, g.Reach e P → g.Reach e Q → ∀ n, g.dot n n = 1 → g.dot n e = 0 →
    (∀ x, g.mirror n (P x) = Q (g.mirror n x)) → g.Agrees e ask P Q

variable {ask : End V → Prop}

theorem LostHand.pair_lost (quiet : g.LostHand e ask)
    (uu : g.dot u u = 1) (vv : g.dot v v = 1)
    (ue : g.dot u e = 0) (ve : g.dot v e = 0) :
    g.Agrees e ask (g.pair u v) LinearMap.id := by
  by_cases d : ∃ x, g.area u v x ≠ 0
  · have nz : u+v ≠ 0 := by
      intro eq
      have a : u = -v := eq_neg_of_add_eq_zero_left eq
      obtain ⟨x,z⟩ := d
      exact z (by simp [a,area])
    let b := unit (u+v)
    have bb : g.dot b b = 1 := g.dot_unit nz
    have be : g.dot b e = 0 := g.unit_normal (by simp [ue,ve])
    have forward := (pair_turn uu bb ue be).reach
    have rev := (pair_turn bb uu be ue).reach
    have eq : g.Agrees e ask (g.pair u b) (g.pair b u) := by
      exact quiet forward rev u uu ue (fun _ => rfl)
    have d := sameStep eq (⟨_,forward⟩ : g.Action e)
    have first : g.follow e (g.pair u b) ⟨_,forward⟩ = g.pair u v := by
      ext x
      exact halves uu vv nz x
    have other : g.follow e (g.pair b u) ⟨_,forward⟩ = LinearMap.id := by
      ext x
      simp only [follow,pair,LinearMap.comp_apply,LinearMap.id_apply,g.twice uu,g.twice bb]
    rw [first,other] at d
    exact d
  · push Not at d
    have eq : g.pair u v = LinearMap.id := LinearMap.ext (trivial_pair uu vv d)
    rw [eq]
    exact fun _ => Iff.rfl

theorem LostHand.collapse (quiet : g.LostHand e ask)
    {P : V →ₗ[ℝ] V} (r : g.Reach e P) : g.Agrees e ask P LinearMap.id := by
  have start := r.turn
  clear r
  induction start with
  | still => exact fun _ => Iff.rfl
  | pair _ u v uu vv ue ve ih =>
    have next := sameStep ih (⟨_,(pair_turn uu vv ue ve).reach⟩ : g.Action e)
    have tail := quiet.pair_lost uu vv ue ve
    exact fun query => (next query).trans (tail query)

theorem LostHand.finite (h : g.LostHand e ask) (f : g.Frame e) (F : Finset V) :
    ∃ P, g.Reach e P ∧ (∀ x ∈ F, P x = f.atTime 1 x) ∧ (ask P ↔ ask LinearMap.id) := by
  obtain ⟨P,r,m⟩ := interpolate f F
  exact ⟨P,r,m,sameNow (h.collapse r) ()⟩

end
end Radar.Metric
