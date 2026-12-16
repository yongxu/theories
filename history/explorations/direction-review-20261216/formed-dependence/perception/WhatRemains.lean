import AnotherPartner

/-! A difference can be retained, used and handed on without consulting
an observer's log. The order of the attempts is still supplied. -/
namespace Composite.Possibility
open Finset

/-- When x is its own inverse, the new product can affect the very input
that created it. No storage cells or conditional scheduler are added. -/
theorem move_difference {G : Type*} [Group G] [DecidableEq G]
    {s : State G} {x y : G} (inv : x*x = 1) (m : x ∈ s)
    (nc : x*y ≠ y*x) (fresh : x*y ∉ s) :
    step (step s x y) x (x*y) =
      if y ∈ s then insert (x*y) (s.erase y) else s := by
  by_cases h : y ∈ s
  · have e : enabled s x y := ⟨m,h,nc⟩
    have q : enabled (insert (x*y) s) x (x*y) :=
      ⟨mem_insert_of_mem m,mem_insert_self ..,(new_partners nc).1⟩
    have f : step s x y = insert (x*y) s := by rw [step,if_pos e,flip,if_neg fresh]
    rw [if_pos h,f,step,if_pos q,← mul_assoc,inv,one_mul,
      flip,if_pos (mem_insert_of_mem h : y ∈ insert (x*y) s),erase_insert_of_ne (Ne.symm (different nc).2)]
  · have n : ¬enabled s x y := fun a => h a.2.1
    have r : ¬enabled s x (x*y) := fun a => fresh a.2.1
    have f : step s x y = s := by rw [step,if_neg n]
    rw [if_neg h,f,step,if_neg r]

namespace Four.Echo

def M := X*V
def initial (v : Bool) := offer (scene true (v,false)) again
def store (s : Scene) := step (step s X V) X M
def marked (v : Bool) (b : Bits) := place (house b) M v

theorem from_the_same_past :
    initial true = offer lesson.2 again ∧
    initial false = offer (doAct lesson.2 false) again ∧
    initial false = doAct (initial true) false := by
  rw [observed.2]; decide

/-- The concrete transfer is an instance of the general argument. -/
theorem written (v : Bool) :
    M ∉ initial v ∧ store (initial v) = marked v emptySignal := by
  have m : X ∈ initial v := by cases v <;> decide
  have f : X*V ∉ initial v := by cases v <;> decide
  refine ⟨f,?_⟩
  unfold store M
  rw [move_difference (by decide) m (by decide) f]
  cases v <;> decide

def commonFinish : Script G := [(X,V),(X,M),(T,U),(T,V)]

/-- The very same four attempts work for both inputs. Erasing the newly
created M before its first use blocks the restoration in the positive
case. The output still differs somewhere, as reversibility requires. -/
theorem restoration (v : Bool) :
    run (initial v) commonFinish = marked v full ∧
    allBack (marked v full) ∧
    (M ∈ marked v full ↔ v = true) ∧
    (sense (marked v full)).1 = full := by
  rw [show run (initial v) commonFinish = doAct (doAct (store (initial v)) false) true
    from rfl,(written v).2,checked]
  simp only [checkAll,removable]
  cases v <;> decide

theorem block_first_use :
    let t := step (initial true) X V
    M ∈ t ∧ t.erase M = initial true ∧
    run (t.erase M) [(X,M),(T,U),(T,V)] = house emptySignal ∧
    run t [(X,M),(T,U),(T,V)] = house full ∪ {M} := by decide

/-- Every old A,B prediction remains correct for both results. But the
same later attempt with U has a different effect on J and the next
percept. The chart is sufficient only relative to the available acts. -/
theorem old_questions (v : Bool) (b : Bits) (as : List Bool) :
    (collect (marked v b) as).1 = (collect (scene true b) as).1 := by
  have read (c : Bits) : (sense (marked v c)).1 = c := by
    obtain ⟨i,j⟩ := c; cases v <;> cases i <;> cases j <;> decide
  have next (c : Bits) (a : Bool) : doAct (marked v c) a = marked v (delta c a) := by
    obtain ⟨i,j⟩ := c; cases v <;> cases i <;> cases j <;> cases a <;> decide
  rw [measured]
  induction as generalizing b with
  | nil => rfl
  | cons a as ih => simp only [collect,restored,read,next,rows,ih]

theorem new_question (v : Bool) :
    let t := run (initial v) commonFinish
    (sense (step t U M)).1 = (true,!v) ∧ (J ∈ step t U M ↔ v = false) := by
  rw [(restoration v).1]
  cases v <;> decide

/-- A prediction function of the present two returns alone is impossible
for this new encounter, even given its name. -/
theorem no_predictor (p : Bits → Bits) :
    ¬ ∀ v, let t := run (initial v) commonFinish
           p (sense t).1 = (sense (step t U M)).1 := by
  intro h
  have f (v : Bool) : p full = (true,!v) := by
    have e := h v
    dsimp only at e
    rw [(new_question v).1,(restoration v).1,(restoration v).2.2.2] at e
    exact e
  exact (by decide : (true,!false) ≠ (true,!true)) ((f false).symm.trans (f true))

end Four.Echo
end Composite.Possibility
