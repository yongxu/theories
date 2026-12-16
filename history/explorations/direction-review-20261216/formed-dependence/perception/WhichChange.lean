import LearnByReturning

/-! Compare two ways to extrapolate. Choose a mask of current replies
that suffices to predict the *changes* on the actual log. No simulator
access, inventory query or desired answer is used by fit. -/
namespace Composite.Possibility.Four.Echo

def keep (m b : Bits) : Bits := (m.1 && b.1,m.2 && b.2)
def diff (b c : Bits) : Bits := (xor b.1 c.1,xor b.2 c.2)
def changes (m : Bits) (l : Log) : Log :=
  l.map (fun (x,a,y) => (keep m x,a,diff x y))
def fits (m : Bits) (l : Log) : Bool :=
  let tab := changes m l
  tab.all (fun (x,a,y) => lookup x a tab == some y)
def fit (l : Log) : Bits :=
  ([(false,false),(false,true),(true,false),full].find? (fun m => fits m l)).getD full
def estimate (l : Log) (b : Bits) (a : Bool) : Option Bits :=
  let m := fit l
  (lookup (keep m b) a (changes m l)).map (diff b)

def shortTour : List Bool := [false,true,false,true]
def lesson := collect (step (run old firstW) U T) shortTour
def notes : Log := lesson.1
def forkPoint : Bits := (true,false)

theorem observed :
    notes = [(full,false,(false,true)),((false,true),true,(false,true)),
      ((false,true),false,full),(full,true,forkPoint)] ∧ lesson.2 = scene true forkPoint := by
  unfold notes lesson
  rw [start.2.2.1,measured]
  exact ⟨rfl,rfl⟩

theorem chosen_input :
    fit notes = (true,false) ∧ ¬fits (false,true) notes ∧ ¬fits (false,false) notes := by
  rw [observed.1]; decide

/-- On every state missing from the left side of these four rows,
the exact-key table has no answer. The change model predicts both
controls, including how each affects later access. -/
theorem held_out (v a : Bool) :
    lookup (v,false) a notes = none ∧
    estimate notes (v,false) a = some (sense (doAct (scene true (v,false)) a)).1 := by
  rw [observed.1,(transition _ _ _).1,response]
  cases a <;> cases v <;> decide

theorem exact_here (b : Bits) (a : Bool) : estimate notes b a = some (delta b a) := by
  rw [observed.1]
  obtain ⟨v,j⟩ := b; cases v <;> cases j <;> cases a <;> decide

/-- This search uses the model learned from four rows to pick a
single action. Only the response at the end of the episode is read. -/
def restoreWith (l : Log) (b goal : Bits) :=
  [false,true].find? (fun a => estimate l b a == some goal)

theorem acting_on_the_unseen :
    let b := (sense lesson.2).1
    restoreWith notes b reference = some true ∧
    (restoreWith notes b reference).map (doAct lesson.2) = some (scene true full) ∧
    restoreWith [] b reference = none := by
  have h : restoreWith notes (sense lesson.2).1 reference = some true := by
    rw [observed.2,response,observed.1,show reference = full from response true full]
    decide
  refine ⟨h,?_,?_⟩
  · rw [h,Option.map_some,observed.2,(transition _ _ _).1]
    rfl
  · rfl

/-- Even given the action, a single affine threshold on the two
current returns cannot predict the second return after B. -/
theorem affine_fails (u v c : ℤ) :
    ¬ ∀ x y : Bool, ((sense (doAct (scene true (x,y)) true)).1.2 = true ↔
      0 < (if x then u else 0) + (if y then v else 0) + c) := by
  intro h
  have a := h false false
  have b := h true false
  have d := h false true
  have e := h true true
  simp [(transition _ _ _).1,response,delta] at a b d e
  omega

end Composite.Possibility.Four.Echo
