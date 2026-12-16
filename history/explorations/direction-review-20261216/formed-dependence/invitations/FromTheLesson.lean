import WhatWillForm
import SameSchedule

/-! Recover the previous four cases by executing the actual old history,
including the attempts made during the observations. Registers are
initially empty all the way back at the three original operations. -/
namespace Composite.Invitation
open Finset Mark

section Memory
variable {H : Type*} [Group H] [DecidableEq H]
  {s : World H} {x y : H}

def Clear (s : World H) := ∀ a, a ∉ s.here → s.note a = blank

omit [Group H] [DecidableEq H] in
theorem clear_bare (a : State H) : Clear (bare a) := fun _ _ => rfl

theorem clear_meet (m : Clear s) : Clear (meet s x y) := by
  by_cases h : enabled s.here x y
  · intro a n
    by_cases e : a = x*y
    · subst a; exact newborn h
    have u := stay h
    rw [off_site (show a ≠ x from fun b => n (b.symm ▸ u.1))
      (show a ≠ y from fun b => n (b.symm ▸ u.2.1)) e]
    apply m
    change a ∉ step s.here x y at n
    rwa [step,if_pos h,other _ e] at n
  rw [idle h]
  exact m

theorem clear_history (m : Clear s) (l : Script H) : Clear (history s l) := by
  induction l generalizing s with
  | nil => exact m
  | cons a l ih => rcases a with ⟨_,_⟩; exact ih (clear_meet m)

omit [Group H] [DecidableEq H] in
theorem same_world {t : World H} (p : Clear s) (q : Clear t) (e : s.here = t.here)
    (m : ∀ a ∈ t.here, s.note a = t.note a) : s = t := by
  have f : s.note = t.note := by
    funext a
    by_cases h : a ∈ t.here
    · exact m a h
    rw [p a (by rwa [e]),q a h]
  cases s; cases t; congr
def touch (n : H → Mark H) (x y a : H) :=
  if a = x ∨ a = y then made (x*y) else if a = x*y then blank else n a

theorem two_made (e : enabled s.here x y) (p : x*y ∈ s.here) :
    meet (meet s x y) x y = ⟨s.here,touch s.note x y⟩ := by
  have f : enabled (meet s x y).here x y := stay e
  have n : x*y ∉ (meet s x y).here := by
    change x*y ∉ step s.here x y
    rw [step,if_pos e,target]
    exact not_not.mpr p
  have u := writes f n
  have h : (meet (meet s x y) x y).here = s.here := undo _ _ _
  have g : (meet (meet s x y) x y).note = touch s.note x y := by
    funext a
    unfold touch
    split
    next b =>
      rcases b with rfl|rfl
      · exact u.1
      · exact u.2
    next b =>
      split
      next c => rw [c,newborn f]
      next c =>
        have l : a ≠ x := fun k => b (.inl k)
        have r : a ≠ y := fun k => b (.inr k)
        rw [off_site l r c,off_site l r c]
  exact (show meet (meet s x y) x y = ⟨_,_⟩ from rfl).trans (congrArg₂ World.mk h g)

end Memory

end Composite.Invitation
namespace Composite.Possibility.Four.Echo
open Composite.Invitation Composite.Invitation.Mark Finset

def scanSteps : Script G := [(V,K),(V,K),(K,J),(K,J)]

theorem pulse_history (s : Scene) : run s scanSteps = s := by
  simp only [scanSteps,run,undo]

def measuredSteps : List Bool → Script G
  | [] => []
  | a::l => scanSteps ++ [act a] ++ scanSteps ++ measuredSteps l

theorem same_collection (s : Scene) (as : List Bool) :
    run s (measuredSteps as) = (collect s as).2 := by
  induction as generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [measuredSteps,append,append,append,pulse_history,pulse_history,ih]
    simp only [collect,restored]
    rfl

def past : Script G := firstW ++ [(U,T)] ++ measuredSteps shortTour ++ [again]
def point : Invitation.World G := history (bare old) past

theorem physical_past : point.here = initial true := by
  rw [point,same_matter,past,append,append,append]
  change run (run (step (run old firstW) U T) (measuredSteps shortTour)) [again] = _
  rw [same_collection,from_the_same_past.1]
  rfl

theorem wiped (n : G → Mark G) :
    history ⟨scene true full,n⟩ scanSteps =
    ⟨scene true full,touch (touch n V K) K J⟩ := by
  unfold scanSteps
  simp only [history]
  rw [two_made (x := V) (y := K) (by dsimp; decide) (by dsimp; decide),
    two_made (x := K) (y := J) (by dsimp; decide) (by dsimp; decide)]

/-- The last two double pulses touched every member of this scene.
Consequently the following calculations need no information about the
registers before the pulses. -/
theorem overwritten (s : Invitation.World G) (c : Clear s) (e : s.here = scene true full) :
    history s scanSteps = history (bare (scene true full)) scanSteps := by
  apply same_world (clear_history c _) (clear_history (clear_bare _) _)
  · rw [same_matter,same_matter,e]; rfl
  rw [same_matter,pulse_history]
  obtain ⟨here,note⟩ := s
  change here = _ at e
  subst here
  unfold bare
  rw [wiped,wiped]
  change ∀ a ∈ scene true full, _
  simp only [scene,full,place,if_true,mem_insert,mem_singleton]
  intro a m
  rcases m with rfl|rfl|rfl|rfl|rfl <;> rfl

def finishLesson : Script G := [(T,V)] ++ scanSteps ++ [again]

theorem short_cut :
    point = history (bare (scene true full)) (scanSteps ++ finishLesson) := by
  let earlier := firstW ++ [(U,T)] ++ measuredSteps [false,true,false]
  have e : past = earlier ++ (scanSteps ++ finishLesson) := rfl
  have c : (history (bare old) earlier).here = scene true full := by
    rw [same_matter]
    change run old ((firstW ++ [(U,T)]) ++ measuredSteps [false,true,false]) = _
    rw [append,append,same_collection]
    change (collect (step (run old firstW) U T) _).2 = _
    rw [start.2.2.1,measured]
    rfl
  rw [point,e,history_append,history_append _ scanSteps,history_append _ scanSteps,
    overwritten _ (clear_history (clear_bare old) earlier) c]

/-- These marks are a checked description, never an initial endowment. -/
def near : Invitation.World G := ⟨initial true,fun a =>
  if a = T then Mark.ask true U else
  if a = U ∨ a = K then made X else
  if a = V then made U else blank⟩

def postB := meet (⟨scene true full,touch (touch (fun _ => blank) V K) K J⟩ :
    Invitation.World G) T V

theorem last_scan :
    history postB scanSteps = ⟨postB.here,touch postB.note V K⟩ := by
  simp only [scanSteps,history]
  rw [two_made (x := V) (y := K) (by decide) (by decide)]
  have k : ¬enabled postB.here K J := by decide
  rw [idle (s := ⟨postB.here,touch postB.note V K⟩) (x := K) (y := J) k,
    idle (s := ⟨postB.here,touch postB.note V K⟩) (x := K) (y := J) k]

def afterPulses : Invitation.World G := ⟨postB.here,touch postB.note V K⟩

private theorem after_t : afterPulses.note T = Mark.ask true U := by
  have e : afterPulses.note T = Mark.ask true (V*K) := by rfl
  rw [e,show V*K = U by decide]

private theorem after_v : afterPulses.note V = made U := by
  have e : afterPulses.note V = made (V*K) := by rfl
  rw [e,show V*K = U by decide]
private theorem checked_near :
    ∀ a ∈ near.here, (history afterPulses [again]).note a = near.note a := by
  have e : enabled afterPulses.here U K := by decide
  have b := writes e (by decide)
  have f := newborn e
  have a := off_site (s := afterPulses) (x := U) (y := K) (i := T)
    (by decide) (by decide) (by decide)
  have c := off_site (s := afterPulses) (x := U) (y := K) (i := V)
    (by decide) (by decide) (by decide)
  rw [show U*K = X by decide] at b f
  intro g h
  have d : g = X ∨ g = V ∨ g = K ∨ g = T ∨ g = U := by
    exact (by decide : ∀ g ∈ near.here, g = X ∨ g = V ∨ g = K ∨ g = T ∨ g = U) _ h
  change (meet afterPulses U K).note g = near.note g
  rcases d with rfl|rfl|rfl|rfl|rfl
  · rw [f]; decide
  · rw [c,after_v]; decide
  · rw [b.2]; decide
  · rw [a,after_t]; decide
  · rw [b.1]; decide

theorem recovered_past : point = near := by
  have hc : Clear point := clear_history (clear_bare old) past
  refine same_world hc ?_ physical_past ?_
  · unfold Clear near
    intro a m
    simp only at m
    dsimp
    split_ifs with h k l
    · subst a; exact (m (by decide)).elim
    · rcases k with rfl|rfl <;> exact (m (by decide)).elim
    · subst a; exact (m (by decide)).elim
    · rfl
  · rw [short_cut,history_append _ scanSteps]
    unfold bare
    rw [wiped,finishLesson,history_append,history_append]
    change ∀ a ∈ near.here, (history (history postB scanSteps) [again]).note a = near.note a
    rw [last_scan]
    exact checked_near

end Composite.Possibility.Four.Echo
