import WhichChange

/-! What happens to another participant when we try to separate two
explanations? The intervention on the surroundings is itself a step. -/
namespace Composite.Possibility.Four.Echo
open Finset

def reserve (s : Scene) := Repairs s U ∨ Repairs s T
def enough (b : Bits) := b.1 = true ∨ b.2 = true

theorem reserve_iff (b : Bits) : reserve (scene true b) ↔ enough b := by
  unfold reserve enough
  rw [← (meaning _ _).1,← (meaning _ _).2,response,if_pos rfl]

def summon : Call G := (V,U)
def sheltered (b : Bits) : Scene := insert C (scene true b)
def emptySignal : Bits := (false,false)

theorem returns_from_within :
    C ∉ lesson.2 ∧ reply lesson.2 summon = true ∧
    offer lesson.2 summon = sheltered forkPoint ∧
    offer (sheltered forkPoint) summon = lesson.2 := by
  rw [observed.2]
  decide

theorem backups (b : Bits) : Repairs (sheltered b) U ∧ Repairs (sheltered b) T := by
  obtain ⟨v,j⟩ := b
  cases v <;> cases j <;>
    exact ⟨from_product (x := C) (y := T) (by decide) (by decide) (by decide),
      from_product (x := C) (y := U) (by decide) (by decide) (by decide)⟩

theorem unchanged (b : Bits) (a : Bool) :
    doAct (sheltered b) a = sheltered (delta b a) ∧
    echo (sheltered b) a = (!a || b.1) ∧ (sense (sheltered b)).1 = b := by
  obtain ⟨v,j⟩ := b
  cases v <;> cases j <;> cases a <;> decide

theorem same_lessons (b : Bits) (as : List Bool) :
    (collect (sheltered b) as).1 = (collect (scene true b) as).1 ∧
    (collect (sheltered b) as).2 = sheltered (path b as) := by
  have h (x : Bits) : (sense (sheltered x)).1 = x := (unchanged x false).2.2
  rw [measured]
  induction as generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
    simp only [collect,restored,h,(unchanged _ _).1,path,rows,(ih _).1,(ih _).2,and_self]

/-- Even complete prediction of subsequent training signals leaves this
other consequence undetermined. An additional probe can detect C. -/
theorem changed_meaning :
    ¬reserve (scene true emptySignal) ∧
    (Repairs (sheltered emptySignal) U ∧ Repairs (sheltered emptySignal) T) ∧
    reply (scene true emptySignal) (C,U) = false ∧
    reply (sheltered emptySignal) (C,U) = true ∧
    T ∉ offer (sheltered emptySignal) (C,U) := by
  rw [reserve_iff]
  exact ⟨by simp [enough,emptySignal],backups _,by decide,by decide,by decide⟩

theorem exposed :
    Repairs (sheltered forkPoint) C ∧
    doAct (sheltered forkPoint) false = sheltered emptySignal ∧
    ¬Repairs (sheltered emptySignal) C ∧
    doAct (sheltered emptySignal) false = sheltered forkPoint := by
  refine ⟨from_product (x := V) (y := U) (by decide) (by decide) (by decide),
    by decide,?_,by decide⟩
  intro h
  obtain ⟨x,y,e,p⟩ := (leave_by_product h.1).mp (leave_iff.mpr h)
  have d : ∀ x ∈ sheltered emptySignal, ∀ y ∈ sheltered emptySignal,
      enabled (sheltered emptySignal) x y → x*y ≠ C := by decide
  exact d x e.1 y e.2.1 e p

/-- B detects V without removing T or U. The second B undoes the first.
The record distinguishes this bit even when J is temporarily changed. -/
def ask (s : Scene) := pulse (doAct s false) (act true)

theorem guarded_test :
    let s := offer lesson.2 summon
    let t := doAct s false
    let u := doAct t true
    let r := doAct u true
    let v := doAct r false
    let w := offer v summon
    reserve lesson.2 ∧ s = sheltered forkPoint ∧
    t = sheltered emptySignal ∧ u = t ∧ r = t ∧
    (ask s).1 = false ∧ (ask s).2 = r ∧ v = s ∧
    w = lesson.2 ∧ doAct w true = scene true full := by
  rw [observed.2]
  exact ⟨(reserve_iff _).mpr (.inl rfl), by decide, by decide, by decide,
    by decide, by decide, rfl, by decide, by decide, by decide⟩

end Composite.Possibility.Four.Echo
