import LimitsOfInquiry

/-! The earlier price is relative to an action repertoire. Reopen an
ordered pair already licensed by the same law and test it from the
same post-lesson state. -/
namespace Composite.Possibility.Four.Echo
open Finset

def again : Call G := (U,K)
def house (b : Bits) := insert X (scene true b)
def allBack (s : Scene) := ∀ z ∈ s, Repairs s z
def checkAll (s : Scene) := ∀ z ∈ s, removable s z

theorem checked (s : Scene) : allBack s ↔ checkAll s := by
  unfold allBack checkAll removable
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  rw [← leave_iff,leave_by_product hz]
  exact ⟨fun ⟨x,y,h,p⟩ => ⟨x,h.1,y,h.2.1,h,p⟩,
    fun ⟨x,_,y,_,h,p⟩ => ⟨x,y,h,p⟩⟩

/-- We cannot ensure this when starting at the fork itself. After the
preparation it holds for all configurations visited, even in the
competing experiment where B temporarily restores J. -/
theorem every_one :
    ¬allBack lesson.2 ∧ allBack (house forkPoint) ∧ allBack (house emptySignal) ∧
    allBack (house full) ∧ allBack (scene true full) := by
  rw [observed.2]
  simp only [checked,checkAll,removable]
  decide

theorem from_the_pair :
    X ∈ old ∧ X ∉ lesson.2 ∧ enabled lesson.2 U K ∧ U*K = X ∧
    offer lesson.2 again = house forkPoint ∧
    offer (house full) again = scene true full ∧
    U*X = T ∧ T*X = U ∧ U*T = K := by
  rw [observed.2]; decide

/-- The physical commands and the probes retain their effect. -/
theorem in_house (b : Bits) (a : Bool) :
    doAct (house b) a = house (delta b a) ∧
    echo (house b) a = (!a || b.1) ∧ (sense (house b)).1 = b := by
  obtain ⟨v,j⟩ := b
  cases v <;> cases j <;> cases a <;> decide

def suitable (t : Scene) :=
  enabled t T U ∧ V ∈ t ∧ J ∉ t ∧ Repairs (doAct t false) U ∧ Repairs (doAct t false) T

theorem criterion (s : Scene) (a : G) :
    Repairs s a ↔ a ∈ s ∧ removable s a := by
  rw [← leave_iff]
  constructor
  · intro h
    obtain ⟨x,y,e,p⟩ := (leave_by_product h.1).mp h
    exact ⟨h.1,x,e.1,y,e.2.1,e,p⟩
  · rintro ⟨m,x,_,y,_,e,p⟩
    exact (leave_by_product m).mpr ⟨x,y,e,p⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
/-- No additional pair is excluded here. Preserve the discriminating
question (A can act, V present, J absent). Require both repairs after
the challenge, not just at the end of a restoration script. -/
theorem only_two :
    (¬suitable lesson.2) ∧
    ∀ x ∈ lesson.2, ∀ y ∈ lesson.2, suitable (step lesson.2 x y) ↔ (x = U ∧ y = K) ∨ (x = V ∧ y = U) := by
  rw [observed.2]
  simp only [suitable,criterion,removable]
  decide

set_option maxRecDepth 4096 in
theorem unique_all (x y : G) (h : x ∈ lesson.2) (k : y ∈ lesson.2) :
    (suitable (step lesson.2 x y) ∧ allBack (doAct (step lesson.2 x y) false)) ↔
    x = U ∧ y = K := by
  constructor
  · rintro ⟨q,p⟩
    rcases (only_two.2 x h y k).mp q with e | ⟨rfl,rfl⟩
    · exact e
    · change allBack (doAct (offer lesson.2 summon) false) at p
      rw [returns_from_within.2.2.1,exposed.2.1] at p
      exact (exposed.2.2.1 (p C (by decide))).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨(only_two.2 _ h _ k).mpr (.inl ⟨rfl,rfl⟩),?_⟩
    change allBack (doAct (offer lesson.2 again) false)
    rw [from_the_pair.2.2.2.2.1,(in_house _ _).1]
    exact every_one.2.2.1

/-- The new experimental contrast uses only the first reply to B after A.
A no-op attempt stays in the record. -/
def execute (f : Bits → Bool → Bits) (b : Bits) : List Bool → List Bits
  | [] => []
  | a::as => f b a :: execute f (f b a) as

def question : List Bool := [false,true,true,false,true]

theorem under_both :
    execute delta forkPoint question = [emptySignal,emptySignal,emptySignal,forkPoint,full] ∧
    execute rival forkPoint question = [forkPoint,full,forkPoint,forkPoint,full] ∧
    (∀ b ∈ execute delta forkPoint question ++ execute rival forkPoint question, allBack (house b)) := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := every_one
  have d : execute delta forkPoint question =
      [emptySignal,emptySignal,emptySignal,forkPoint,full] := rfl
  have r : execute rival forkPoint question = [forkPoint,full,forkPoint,forkPoint,full] := rfl
  refine ⟨d,r,?_⟩
  rw [d,r]
  simp only [List.forall_mem_append,List.forall_mem_cons]
  exact ⟨⟨h₂,h₂,h₂,h₁,h₃,by simp⟩,⟨h₁,h₃,h₁,h₁,h₃,by simp⟩⟩

theorem real_trial :
    let s := offer lesson.2 again
    let t := (ask s).2
    (ask s).1 = false ∧ t = house emptySignal ∧
    doAct (doAct t false) true = house full ∧
    offer (doAct (doAct t false) true) again = scene true full := by
  rw [observed.2]
  decide

/-- A single unobserved repeat has a recoverable intermediate state,
too. Agreement on four rows does not imply equal evidence here. -/
theorem even_midway :
    doAct (house forkPoint) false = house emptySignal ∧
    doAct (house emptySignal) false = house forkPoint ∧
    echo (house emptySignal) true = false ∧ echo (house forkPoint) true = true := by
  decide

end Composite.Possibility.Four.Echo
