import Exchange
import Reconstruction

/-! No labels, reverse dynamics, graph, or choice of a clock in the input.
A lower corner is a *comparison* of histories, not a primitive backwards step. -/
namespace Intrinsic.System
variable {S : Type _} {D : System S} {x a b c u v : S}

def Below (D : System S) (a b x : S) := D.step x a ∧ D.step x b
def Above (D : System S) (a b x : S) := D.step a x ∧ D.step b x

/-- Off-diagonal, unmatched lower corner of the one-step relation. -/
def Neighbor (D : System S) (a b : S) :=
  a ≠ b ∧ (∃ x, D.Below a b x) ∧ ¬∃ y, D.Above a b y

theorem Neighbor.symm (h : D.Neighbor a b) : D.Neighbor b a :=
  let ⟨ne,⟨x,p,q⟩,n⟩ := h
  ⟨ne.symm,⟨x,q,p⟩,fun ⟨y,r,s⟩ => n ⟨y,s,r⟩⟩

namespace Laws

theorem exclusive (h : D.Laws) (p : D.step x a) (q : D.step x b) :
    D.Neighbor a b ↔ ¬D.Bounded a b := by
  constructor
  · exact fun e f => e.2.2 ((h.square_iff p q e.1).mp f)
  · intro n
    have ne : a ≠ b := by
      rintro rfl
      exact n ⟨a,.refl _,.refl _⟩
    exact ⟨ne,⟨x,p,q⟩,fun e => n ((h.square_iff p q ne).mpr e)⟩

/-- There cannot be two distinct lower corners. -/
theorem lower_unique (h : D.Laws) (ne : a ≠ b)
    (p : D.Below a b x) (q : D.Below a b c) : x = c := by
  obtain ⟨y,j⟩ := h.joins (x := x) (y := c) ⟨a,.ofStep p.1,.ofStep q.1⟩
  have ya := j.2.2 a (.ofStep p.1) (.ofStep q.1)
  have yb := j.2.2 b (.ofStep p.2) (.ofStep q.2)
  have e : y = x := ((h.atomic p.1).2.2 y j.1 ya).resolve_right
    (fun k => h.fork_not_reach p.1 p.2 ne (k ▸ yb))
  have f : y = c := ((h.atomic q.1).2.2 y j.2.1 ya).resolve_right
    (fun k => h.fork_not_reach q.1 q.2 ne (k ▸ yb))
  exact e.symm.trans f

/-- Every upper corner of distinct alternatives has a matching lower corner. -/
theorem lower_of_upper (h : D.Laws) (ne : a ≠ b) (p : D.Above a b c) :
    ∃ x, D.Below a b x := by
  let P := h.presentation
  obtain ⟨i,ni,hi⟩ := (P.step_iff a c).mp p.1
  obtain ⟨j,nj,hj⟩ := (P.step_iff b c).mp p.2
  have diff : i ≠ j := by
    rintro rfl
    apply ne
    apply P.ext
    intro t
    by_cases e : t = i
    · subst t; exact iff_of_false ni nj
    · simpa only [e, or_false] using (hi t).symm.trans (hj t)
  have aj : P.seen a j := ((hi j).mp ((hj j).mpr (.inr rfl))).resolve_right diff.symm
  have bi : P.seen b i := ((hj i).mp ((hi i).mpr (.inr rfl))).resolve_right diff
  obtain ⟨x,g⟩ := P.realize a (fun f => P.seen a f ∧ P.seen b f) (fun _ z => z.1)
    (fun _ _ e z => ⟨P.down a e z.1, P.down b e z.2⟩)
  refine ⟨x, (P.step_iff _ _).mpr ⟨j,fun z => nj ((g _).mp z).2,fun t => ?_⟩,
    (P.step_iff _ _).mpr ⟨i,fun z => ni ((g _).mp z).1,fun t => ?_⟩⟩
  · rw [g]
    constructor
    · intro at'
      exact ((hj t).mp ((hi t).mpr (.inl at'))).imp_left (fun bt => ⟨at',bt⟩)
    · exact fun z => z.elim And.left (fun e => e.symm ▸ aj)
  · rw [g]
    constructor
    · intro bt
      exact ((hi t).mp ((hj t).mpr (.inl bt))).imp_left (fun at' => ⟨at',bt⟩)
    · exact fun z => z.elim And.right (fun e => e.symm ▸ bi)

/-- Transport the alternatives a,b across the same third step c. -/
theorem birth (h : D.Laws) (pa : D.step x a) (pb : D.step x b) (pc : D.step x c)
    (ac : a ≠ c) (bc : b ≠ c) (au : D.Above a c u) (bv : D.Above b c v) :
    (¬D.Neighbor a b ∧ D.Neighbor u v) ↔
      D.Bounded a b ∧ ¬∃ t, D.Reach a t ∧ D.Reach b t ∧ D.Reach c t := by
  have ja := h.square_join pa pc ac au.1 au.2
  have jb := h.square_join pb pc bc bv.1 bv.2
  have eq : D.Bounded u v ↔ ∃ t, D.Reach a t ∧ D.Reach b t ∧ D.Reach c t := by
    constructor
    · rintro ⟨t,hu,hv⟩
      exact ⟨t,ja.1.trans hu,jb.1.trans hv,ja.2.1.trans hu⟩
    · rintro ⟨t,ha,hb,hc⟩
      exact ⟨t,ja.2.2 _ ha hc,jb.2.2 _ hb hc⟩
  rw [h.exclusive pa pb,h.exclusive au.2 bv.2,eq,Classical.not_not]

end Laws
end Intrinsic.System
