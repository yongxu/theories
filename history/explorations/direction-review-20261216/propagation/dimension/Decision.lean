import HandoffCode

/-! A threshold reading has a large margin at two reachable settings.
It does not follow that a bit suffices for arbitrary subsequent use.
Any two distinct turns are separated after just one chosen turn. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : Metric V)

open Dao.Core.Observation Dao.Core.Continuation

def reading (a : V) (P : End V) := g.dot a (P a)
def positive (a : V) (P : End V) := 0 < g.reading a P

variable {g} {e a b : V} {P Q : End V}

theorem Basis3.robust (p : g.Basis3 e a b) :
    g.Complete e (g.positive a) ∧ g.reading a LinearMap.id = 1 ∧
      ∃ R, g.Reach e R ∧ g.reading a R = -1 := by
  refine ⟨complete_iff.mpr (p.forgets _),p.aa,_,p.moves.1.reach,?_⟩
  rw [reading,pair,LinearMap.comp_apply,g.reversed p.aa,map_neg,
    g.fixed ((g.sym _ _).trans p.ab : g.dot b a = 0),map_neg,p.aa]

theorem Basis3.align (p : g.Basis3 e a b) {z : V} (ze : g.dot z e = 0)
    (nz : z ≠ 0) : ∃ W, g.Reach e W ∧ W z = ‖z‖ • a := by
  by_cases h : unit z = a
  · exact ⟨_,Turn.still.reach,by rw [← h,recover]; rfl⟩
  have n : unit z + -a ≠ 0 := by simpa [← sub_eq_add_neg,sub_eq_zero] using h
  let u := unit (unit z + -a)
  have uu : g.dot u u = 1 := g.dot_unit n
  have ue : g.dot u e = 0 := by
    apply g.unit_normal
    rw [map_add,LinearMap.add_apply,g.unit_normal ze,map_neg,LinearMap.neg_apply,g.sym a e,p.ea]
    norm_num
  have r := pair_turn uu p.bb ue ((g.sym _ _).trans p.eb)
  have m : g.pair u b (unit z) = a := by
    have eq : g.dot (unit z) (unit z) = g.dot (-a) (-a) := by
      simp [g.dot_unit nz,p.aa]
    rw [pair,LinearMap.comp_apply,g.bisect_equal eq n,neg_neg,
      g.fixed ((g.sym _ _).trans p.ab : g.dot b a = 0)]
  refine ⟨_,r.reach,?_⟩
  have eq := congrArg (g.pair u b) (recover z)
  rw [map_smul,m] at eq
  exact eq.symm

theorem Basis3.determined_by_one (p : g.Basis3 e a b) (r : g.Reach e P)
    (s : g.Reach e Q) (eq : P a = Q a) : P = Q := by
  have h : g.area a b a = -b := by simp [area,g.sym b a,p.aa,p.ab]
  have l := p.unchanged r.turn a
  have m := p.unchanged s.turn a
  rw [h,eq,map_neg] at l
  rw [h,map_neg] at m
  have same : P b = Q b := neg_injective (l.trans m.symm)
  ext x
  rw [p.covers x]
  simp only [map_add,map_smul,r.turn.axis,s.turn.axis,eq,same]

theorem Basis3.separate (p : g.Basis3 e a b) (r : g.Reach e P)
    (s : g.Reach e Q) (ne : P ≠ Q) :
    ∃ W, g.Reach e W ∧ g.reading a (W.comp P) = ‖P a - Q a‖ / 2 ∧
      g.reading a (W.comp Q) = -‖P a - Q a‖ / 2 := by
  let z := P a - Q a
  have nz : z ≠ 0 := sub_ne_zero.mpr (fun eq => ne (p.determined_by_one r s eq))
  have side (U : End V) (u : g.Reach e U) : g.dot (U a) e = 0 := by
    have d := u.turn.preserves a e
    rw [u.turn.axis,g.sym a e,p.ea] at d
    exact d
  have perp : g.dot z e = 0 := by
    unfold z
    rw [map_sub,LinearMap.sub_apply,side P r,side Q s,sub_zero]
  obtain ⟨W,t,eq⟩ := p.align perp nz
  have len : ‖z‖^2 = 2 - 2*g.dot (P a) (Q a) := by
    simp only [← g.square,z,map_sub,LinearMap.sub_apply,r.turn.preserves,s.turn.preserves,
      g.sym (Q a) (P a),p.aa]
    ring
  have a₁ := t.turn.preserves z (P a)
  have a₂ := t.turn.preserves z (Q a)
  rw [eq,map_smul,LinearMap.smul_apply,smul_eq_mul] at a₁ a₂
  have e₁ : g.dot z (P a) = 1 - g.dot (P a) (Q a) := by
    simp [z,map_sub,g.sym (Q a) (P a),r.turn.preserves,p.aa]
  have e₂ : g.dot z (Q a) = g.dot (P a) (Q a) - 1 := by
    simp [z,map_sub,s.turn.preserves,p.aa]
  refine ⟨W,t,?_,?_⟩
  · change g.dot a (W (P a)) = ‖z‖ / 2
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr nz)
    linarith
  · change g.dot a (W (Q a)) = -‖z‖ / 2
    apply mul_left_cancel₀ (norm_ne_zero_iff.mpr nz)
    linarith

theorem Basis3.exact (p : g.Basis3 e a b) (r : g.Reach e P) (s : g.Reach e Q) :
    g.Agrees e (g.positive a) P Q ↔ P = Q := by
  refine ⟨?_,by rintro rfl; exact fun _ => Iff.rfl⟩
  intro h
  by_contra ne
  obtain ⟨W,t,u,v⟩ := p.separate r s ne
  have d := one_more.mp h W t
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => ne (p.determined_by_one r s e)))
  unfold positive at d
  rw [u,v] at d
  linarith [d.mp (by linarith)]

end
end Radar.Metric
