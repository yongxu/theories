import Turns
import Availability

/-! Positive joint enablement. No exclusion, exchange dynamics, labels,
or prior division into sites is needed for this question. -/
namespace Intrinsic.System
variable {S : Type _} {D : System S}

def Before (D : System S) (e f : D.Event) := D.Reach e.val f.val ∧ e ≠ f
def Parent (D : System S) (e f : D.Event) := D.Before e f ∧
  ¬∃ g, D.Before e g ∧ D.Before g f

def LastStep (D : System S) (a t : S) (e : D.Event) :=
  D.step a t ∧ ¬D.Present a e ∧ D.Present t e

/-- Two swappable last steps; their common successor can make f happen
in one more step, but neither partial result can. -/
def Meeting (D : System S) (e g f : D.Event) :=
  ∃ x a b t, D.step x a ∧ D.step x b ∧ a ≠ b ∧
    D.LastStep a t e ∧ D.LastStep b t g ∧ D.Next D.Present t f ∧
    ¬D.Next D.Present a f ∧ ¬D.Next D.Present b f ∧ ¬D.Next D.Present x f

namespace Laws
variable (h : D.Laws) {a b t : S} {e g f : D.Event}
include h

/-- A single actual step first enables an immediately ensuing event
iff it supplies a direct prerequisite. -/
theorem enables (s : D.LastStep a t e) (next : D.Next D.Present t f) :
    ¬D.Next D.Present a f ↔ D.Parent e f := by
  have ready := ((h.presentation.next_iff t f).mp next).1
  have less : D.Reach a t := .ofStep s.1
  have split := ((h.step_iff_adds _ _).mp s.1).of_fresh s.2.1 s.2.2
  constructor
  · intro n
    have pred : D.Before e f := by
      apply Classical.byContradiction
      intro no
      apply n
      apply (h.presentation.next_iff a f).mpr
      obtain ⟨u,p,_,hu⟩ := next
      refine ⟨⟨fun q => ready.1 (Reach.trans q less),fun i r => ?_⟩,u,.tail less p,hu⟩
      exact ((split i).mp (ready.2 i r)).resolve_right (fun eq => no (eq ▸ r))
    refine ⟨pred,?_⟩
    rintro ⟨i,ei,it⟩
    have ai := ((split i).mp (ready.2 i it)).resolve_right ei.2.symm
    exact s.2.1 (ei.1.trans ai)
  · exact fun p q => s.2.1 (((h.presentation.next_iff a f).mp q).1.2 e p.1)

/-- A direct prerequisite can always be reserved until last, in the
smallest possible history preceding f. -/
theorem reserve (step : D.step t f.val)
    (all : ∀ u, D.Reach u f.val → u ≠ f.val → D.Reach u t)
    (p : D.Parent e f) : ∃ a, D.LastStep a t e := by
  have prior : D.Present t e := all _ p.1.1 (fun eq => p.1.2 (Subtype.ext eq))
  have nf := h.no_return step
  obtain ⟨a,m⟩ := h.presentation.realize t (fun i => D.Present t i ∧ i ≠ e)
    (fun _ u => u.1) (by
      intro i j ij hj
      refine ⟨h.presentation.down _ ij hj.1,?_⟩
      intro eq
      subst i
      exact p.2 ⟨j,ij,hj.1.trans (.ofStep step),fun je => nf (je ▸ hj.1 : D.Present t f)⟩)
  have n : ¬D.Present a e := fun r => ((m e).mp r).2 rfl
  refine ⟨a,(h.step_iff_adds _ _).mpr ⟨e,n,fun i => ?_⟩,n,prior⟩
  change D.Present t i ↔ h.presentation.seen a i ∨ i = e
  rw [m]
  by_cases eq : i = e
  · subst i; exact iff_of_true prior (.inr rfl)
  · simp [eq]

theorem joint_iff : D.Meeting e g f ↔ e ≠ g ∧ D.Parent e f ∧ D.Parent g f := by
  constructor
  · rintro ⟨x,a,b,t,_,_,diff,s,r,next,na,nb,_⟩
    refine ⟨?_,(h.enables s next).mp na,(h.enables r next).mp nb⟩
    rintro rfl
    have left := ((h.step_iff_adds _ _).mp s.1).of_fresh s.2.1 s.2.2
    have right := ((h.step_iff_adds _ _).mp r.1).of_fresh r.2.1 r.2.2
    apply diff
    apply h.presentation.ext
    intro i
    by_cases eq : i = e
    · subst i; exact iff_of_false s.2.1 r.2.1
    · simpa only [eq,or_false] using (left i).symm.trans (right i)
  · rintro ⟨ne,p,q⟩
    obtain ⟨t,step,all⟩ := h.event_prior f
    obtain ⟨a,s⟩ := h.reserve step all p
    obtain ⟨b,r⟩ := h.reserve step all q
    have next : D.Next D.Present t f := ⟨f.val,step,h.no_return step,.refl _⟩
    have diff : a ≠ b := by
      rintro rfl
      exact ne (((h.step_iff_adds _ _).mp r.1).of_fresh r.2.1 r.2.2 e |>.mp s.2.2
        |>.resolve_left s.2.1)
    obtain ⟨x,l,m⟩ := h.lower_of_upper diff ⟨s.1,r.1⟩
    refine ⟨x,a,b,t,l,m,diff,s,r,next,(h.enables s next).mpr p,(h.enables r next).mpr q,?_⟩
    intro z
    exact s.2.1 (Reach.tail (((h.presentation.next_iff x f).mp z).1.2 e p.1) l)

/-- Look only at the original one-step diagram. If the earliest state
of f has two steps into its immediate past, those steps supply a meeting.
No participants are designated in advance. -/
theorem raw (f : D.Event) :
    (∃ e g, D.Meeting e g f) ↔
      ∃ t a b, D.step t f.val ∧ a ≠ b ∧ D.Above a b t := by
  constructor
  · rintro ⟨e,g,w⟩
    obtain ⟨ne,p,q⟩ := h.joint_iff.mp w
    obtain ⟨t,step,all⟩ := h.event_prior f
    obtain ⟨a,s⟩ := h.reserve step all p
    obtain ⟨b,r⟩ := h.reserve step all q
    refine ⟨t,a,b,step,?_,s.1,r.1⟩
    rintro rfl
    exact ne (((h.step_iff_adds _ _).mp r.1).of_fresh r.2.1 r.2.2 e |>.mp s.2.2
      |>.resolve_left s.2.1)
  · rintro ⟨t,a,b,step,ne,p,q⟩
    have next : D.Next D.Present t f := ⟨f.val,step,h.no_return step,.refl _⟩
    have blocked (u : S) (later : D.step u t) : ¬D.Next D.Present u f := by
      intro z
      have reach : D.Reach t u := by
        apply (h.reach_iff_present _ _).mpr
        intro i m
        have diff : i ≠ f := fun eq => h.no_return step (eq ▸ m : D.Present t f)
        exact ((h.presentation.next_iff u f).mp z).1.2 i ⟨m.trans (.ofStep step),diff⟩
      exact h.no_return later reach
    obtain ⟨e,n,g⟩ := (h.step_iff_adds _ _).mp p
    obtain ⟨i,m,k⟩ := (h.step_iff_adds _ _).mp q
    have r : D.LastStep a t e := ⟨p,n,(g e).mpr (.inr rfl)⟩
    have v : D.LastStep b t i := ⟨q,m,(k i).mpr (.inr rfl)⟩
    refine ⟨e,i,h.joint_iff.mpr ⟨?_,(h.enables r next).mp (blocked a p),
      (h.enables v next).mp (blocked b q)⟩⟩
    rintro rfl
    apply ne
    apply h.presentation.ext
    intro j
    by_cases eq : j = e
    · subst j; exact iff_of_false n m
    · simpa only [eq,or_false] using (g j).symm.trans (k j)

/-- The two lower steps in the recovered square really are the other
two occurrences, with the same event identities. -/
theorem orders (w : D.Meeting e g f) :
    ∃ x a b t, D.LastStep x a g ∧ D.LastStep x b e ∧
      D.LastStep a t e ∧ D.LastStep b t g ∧ D.Next D.Present t f ∧
      ¬D.Next D.Present a f ∧ ¬D.Next D.Present b f ∧ ¬D.Next D.Present x f := by
  have ne := (h.joint_iff.mp w).1
  obtain ⟨x,a,b,t,p,q,_,l,r,u,v,z,m⟩ := w
  have left := ((h.step_iff_adds _ _).mp l.1).of_fresh l.2.1 l.2.2
  have right := ((h.step_iff_adds _ _).mp r.1).of_fresh r.2.1 r.2.2
  exact ⟨x,a,b,t,⟨p,fun y => r.2.1 (Reach.tail y q),
      ((left g).mp r.2.2).resolve_right ne.symm⟩,
    ⟨q,fun y => l.2.1 (Reach.tail y p),((right e).mp l.2.2).resolve_right ne⟩,
    l,r,u,v,z,m⟩

omit h in
theorem compatible_arms (w : D.Meeting e g f) :
    ∃ a b t, D.LastStep a t e ∧ D.LastStep b t g ∧ ¬D.Neighbor a b := by
  obtain ⟨_,a,b,t,_,_,_,p,q,_,_⟩ := w
  exact ⟨a,b,t,p,q,fun z => z.2.2 ⟨t,p.1,q.1⟩⟩

end Laws
end Intrinsic.System
