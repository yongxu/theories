import Dao.Core.Continuation
import TurnPaths

/-! A question about the net turn of a device. If two possible states
only differ by a continuous relabelling of the transverse apparatus,
do they still agree after *the same* future operations? Use the
project's actual continuation relation. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Dao.Core.Continuation

abbrev Action (e : V) := {P : V →ₗ[ℝ] V // g.Reach e P}

def follow (e : V) (P : V →ₗ[ℝ] V) (Q : g.Action e) := Q.val.comp P

abbrev Agrees (e : V) (ask : (V →ₗ[ℝ] V) → Prop) :=
  Dao.Core.Continuation.Same (g.follow e) (fun _ : Unit => ask)

def Forgets (e : V) (ask : (V →ₗ[ℝ] V) → Prop) :=
  ∀ {P Q}, g.Reach e P → g.Reach e Q → ∀ {R}, g.Reach e R →
    (∀ x, R (P x) = Q (R x)) → g.Agrees e ask P Q

/-- The reading may have any meaning. There is at least one reachable
net turn that it distinguishes from doing nothing. -/
def Remembers := ∃ (e : V) (ask : (V →ₗ[ℝ] V) → Prop),
  e ≠ 0 ∧ g.Forgets e ask ∧ ∃ P, g.Reach e P ∧ ¬(ask P ↔ ask LinearMap.id)

variable {g} {e u v : V} {ask : (V →ₗ[ℝ] V) → Prop}

theorem Forgets.pair_lost (quiet : g.Forgets e ask) (n : e ≠ 0) (h : ¬g.Three)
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
    obtain ⟨w,ww,we,wu,wv⟩ := spare_normal h n ue ve d
    have wb : g.dot w b = 0 := g.unit_right (by simp [wu,wv])
    have relabel := (pair_turn uu ww ue we).reach
    have forward := (pair_turn uu bb ue be).reach
    have rev := (pair_turn bb uu be ue).reach
    have eq : g.Agrees e ask (g.pair u b) (g.pair b u) := by
      apply quiet forward rev relabel
      intro x
      simp only [pair,LinearMap.comp_apply,g.mirror_comm wu,g.mirror_comm wb]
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

theorem Forgets.collapse (quiet : g.Forgets e ask) (n : e ≠ 0) (h : ¬g.Three)
    {P : V →ₗ[ℝ] V} (r : g.Reach e P) : g.Agrees e ask P LinearMap.id := by
  have start := r.turn
  clear r
  induction start with
  | still => exact fun _ => Iff.rfl
  | pair _ u v uu vv ue ve ih =>
    have next := sameStep ih (⟨_,(pair_turn uu vv ue ve).reach⟩ : g.Action e)
    have tail := quiet.pair_lost n h uu vv ue ve
    exact fun query => (next query).trans (tail query)

theorem remembers_three (m : g.Remembers) : g.Three := by
  obtain ⟨_,_,n,quiet,_,r,z⟩ := m
  by_contra h
  exact z (sameNow (quiet.collapse n h r) ())

end
end Radar.Metric
