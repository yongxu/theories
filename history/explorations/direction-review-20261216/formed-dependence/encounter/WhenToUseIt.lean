import ReceiverPair
import JustTheLiveBirths

/-! Which break can this response repair? An exact order-two test,
then a second, independent question about events since the break.
Repair here means re-creating the missing element, not its links. -/
namespace Composite.Ties.Return.Interval
open Finset
variable {H : Type*} [Group H] [DecidableEq H]
  {s : Scene H} {k c p : H} {e g f : Call H} {l : Script H}

theorem second_use (a : touches p g) :
    child (substitute p g) = p ↔ otherEnd p g * otherEnd p g = 1 := by
  rcases g with ⟨x,y⟩
  by_cases v : x = p
  · subst x
    simp only [child,substitute,place,otherEnd,decide_true,if_true,mul_assoc]
    exact ⟨fun h => mul_left_cancel (h.trans (mul_one p).symm),fun h => by rw [h,mul_one]⟩
  · have b : y = p := Or.resolve_left a v
    subst y
    simp [child,substitute,place,otherEnd,v,← mul_assoc]

theorem AtStep.repairs_iff (a : AtStep s e k c f) :
    child f = child e ↔ k*k = 1 := by
  obtain ⟨_,_,g,_,t,y,_,d⟩ := no_wrong_addressee a.1 (present_occurrence a).2
  rw [← d,second_use t,y]

theorem AtStep.removed (a : AtStep s e k c f) :
    enabled s.here e.1 e.2 ∧ child e ∈ s.here ∧ child e ∉ (act s e).here := by
  obtain ⟨_,_,_,g,m,n,_⟩ := (sends_iff _).mp a.1
  obtain ⟨u,v,_⟩ := losing_a_birth m n
  exact ⟨u,v,by rw [act,if_pos u,if_pos v];exact notMem_erase (child e) s.here⟩

theorem AtStep.immediate (b : Made s) (a : AtStep s e k c f) (u : k*k = 1) :
    child e ∉ (act s e).here ∧ enabled (act s e).here f.1 f.2 ∧
    Visible (asScene (net (act s e))) f ∧ child e ∈ (act (act s e) f).here := by
  have d := a.repairs_iff.mpr u
  have y := a.removed.2.2
  have h : StillOurs k c f s [e] := .inl ⟨a,trivial⟩
  have x : enabled (act s e).here f.1 f.2 := StillOurs.available b h
  refine ⟨y,x,fun _ m => (y (d ▸ (show child f ∈ (act s e).here from m))).elim,?_⟩
  rw [act,if_pos x,d,if_neg y]
  simp only [born,d,mem_insert_self]

def Reappeared (p : H) (s : Scene H) (l : Script H) :=
  ∃ before g after, l = before ++ g::after ∧
    enabled (sceneAfter s before).here g.1 g.2 ∧ child g = p ∧
    p ∉ (sceneAfter s before).here ∧ Unbroken p (act (sceneAfter s before) g) after

theorem present_since (p : H) (s : Scene H) (l : Script H) :
    p ∈ (sceneAfter s l).here ↔ Unbroken p s l ∨ Reappeared p s l := by
  constructor
  · induction l generalizing s with
    | nil => exact Or.inl
    | cons g l ih =>
      intro h
      rcases ih (s := act s g) h with u|⟨a,b,d,rfl,m⟩
      · by_cases t : p ∈ s.here
        · exact .inl ⟨t,u⟩
        · have v := u.start
          rw [matter,step] at v
          split at v
          next y =>
            have z : child g = p := by
              by_contra n; exact t ((other _ (Ne.symm n)).mp v)
            exact .inr ⟨[],g,l,rfl,y,z,t,u⟩
          · exact (t v).elim
      · exact .inr ⟨g::a,b,d,rfl,m⟩
  · rintro (u|⟨a,b,d,rfl,_,_,_,u⟩)
    · exact u.last
    · rw [after_append,sceneAfter]; exact u.last

theorem AtStep.delayed (b : Made s) (a : AtStep s e k c f) (u : k*k = 1)
    (q : togetherFrom k c (act s e) l) :
    let now := sceneAfter (act s e) l
    enabled now.here f.1 f.2 ∧
    (child e ∈ (act now f).here ↔ ¬ Reappeared (child e) (act s e) l) := by
  have h : StillOurs k c f s (e::l) := .inl ⟨a,q⟩
  have x : enabled (sceneAfter (act s e) l).here f.1 f.2 := StillOurs.available (l := e::l) b h
  have y : ¬Unbroken (child e) (act s e) l := fun m => a.removed.2.2 m.start
  refine ⟨x,?_⟩
  dsimp only
  rw [matter,step,if_pos x,show f.1*f.2 = child e from a.repairs_iff.mpr u,
    target,present_since,or_iff_right y]

end Composite.Ties.Return.Interval
