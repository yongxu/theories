import Decision

/-! No irreversible targets and no deadline. Which conditions can be
kept in force while the system continues to move? -/
set_option autoImplicit false

namespace Change
open Dao.Core.Unfolding Dao.Core.Persistence
universe u v
variable {S A : Type u} {I : Type v} (P : Process S A)

def renewal (p K : S → Prop) (s : S) := p s ∧ ∃ a, Plays P s a K
def Live (p : S → Prop) := Gfp (renewal P p)
def Sustaining (K : S → Prop) := ∀ s, K s → ∃ a, Plays P s a K

theorem fixed (p : S → Prop) (s : S) :
    Live P p s ↔ p s ∧ ∃ a, Plays P s a (Live P p) := by
  apply gfpFixed (F := renewal P p)
  rintro K L sub x ⟨good,a,on,ok⟩
  exact ⟨good,a,on,fun y e => sub y (ok y e)⟩

theorem sustains (p : S → Prop) : Sustaining P (Live P p) :=
  fun s h => ((fixed P p s).mp h).2

theorem sustainsIff (K : S → Prop) : Sustaining P K ↔ ∀ s, K s ↔ Live P K s :=
  ⟨fun keep x => ⟨fun h => ⟨K,fun s k => ⟨k,keep s k⟩,h⟩,
      fun h => ((fixed P K x).mp h).1⟩, by
    intro eq x h
    obtain ⟨a,on,all⟩ := sustains P K x ((eq x).mp h)
    exact ⟨a,on,fun t e => (eq t).mpr (all t e)⟩⟩

/-- The left side quantifies only over sets closed by some enabled
move at every point. The right side compares all pairs of requirements. -/
theorem intersectionIff :
    (∀ K L, Sustaining P K → Sustaining P L → Sustaining P (fun s => K s ∧ L s)) ↔
    ∀ p q s, Live P p s → Live P q s → Live P (fun t => p t ∧ q t) s := by
  constructor
  · intro close p q s hp hq
    refine ⟨fun t => Live P p t ∧ Live P q t,?_,hp,hq⟩
    intro t h
    exact ⟨⟨((fixed P p t).mp h.1).1,((fixed P q t).mp h.2).1⟩,
      close _ _ (sustains P p) (sustains P q) t h⟩
  · intro join K L k l s h
    obtain ⟨_,a,on,ok⟩ := (fixed P _ s).mp
      (join K L s (((sustainsIff P K).mp k s).mp h.1)
        (((sustainsIff P L).mp l s).mp h.2))
    exact ⟨a,on,fun t e => ((fixed P _ t).mp (ok t e)).1⟩

variable (g : I → S → Prop)
def Each (s : S) := ∀ i, Live P (g i) s
def Crisis (s : S) := Each P g s ∧ ¬ Live P (Together g) s

/-- If the combined guarantee fails, any move that keeps each
individual guarantee has a possible outcome with the same conflict. -/
theorem response {s : S} (h : Crisis P g s) {a : A}
    (keep : Plays P s a (Each P g)) :
    ∃ t, P.step s a t ∧ Crisis P g t := by
  apply Classical.byContradiction
  intro none
  apply h.2
  refine (fixed P _ s).mpr ⟨fun i => ((fixed P _ s).mp (h.1 i)).1,a,keep.1,?_⟩
  intro t e
  exact Classical.byContradiction fun no => none ⟨t,e,keep.2 t e,no⟩

/-- Only follow steps that preserve every individual capacity and
still cannot be resolved jointly. -/
def during : Process S A :=
  ⟨fun s a t => P.step s a t ∧ Plays P s a (Each P g) ∧ Crisis P g t⟩

theorem underlying {s t : S} {w : List A} (tr : Trace (during P g) s w t) :
    Trace P s w t := by
  induction tr with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e.1 ih

/-- No bound on the time until a forced choice is assumed. The
witness is a finite branch, not a uniform time limit. -/
theorem crisisPoint {s : S} (h : Crisis P g s) :
    ∃ w t, Trace (during P g) s w t ∧ Crisis P g t ∧
      ¬ ∃ a, Plays P t a (Each P g) := by
  apply Classical.byContradiction
  intro none
  let K := fun t => (Reach (during P g) s t ∧ Crisis P g t) ∨ Live P (Together g) t
  apply h.2
  refine ⟨K,?_,Or.inl ⟨.refl _ _,h⟩⟩
  intro t held
  by_cases joint : Live P (Together g) t
  · obtain ⟨yes,a,on,all⟩ := (fixed P _ _).mp joint
    exact ⟨yes,a,on,fun u e => .inr (all u e)⟩
  obtain ⟨⟨w,path⟩,bad⟩ := held.resolve_right joint
  have move : ∃ a, Plays P t a (Each P g) :=
    Classical.byContradiction fun no => none ⟨w,t,path,bad,no⟩
  obtain ⟨a,go⟩ := move
  refine ⟨fun i => ((fixed P _ t).mp (bad.1 i)).1,a,go.1,?_⟩
  intro u e
  -- A successor may already be jointly viable. The invariant
  -- therefore has to include that region as well.
  by_cases ok : Live P (Together g) u
  · exact .inr ok
  have nextBad : Crisis P g u := ⟨go.2 u e,ok⟩
  exact .inl ⟨Reach.trans ⟨w,path⟩ (.ofStep (a := a) ⟨e,go,nextBad⟩),nextBad⟩

end Change
