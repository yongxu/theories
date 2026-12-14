import OneEncounter

/-! Remove even the first shared product and every initial operation.
The common script is supplied, and one later choice depends on who remains. -/
namespace Composite.Possibility.Four
open Finset

def T := X*Z
def U := T*X
def V := T*U
def J := T*V
def K := U*T
def later : State G := {T,U,V,J}

def common : Script G := [(X,Z),(X,T),(T,X),(T,U),(T,V),(T,J)]

/-- Neither W nor C is used or toggled in the common part. -/
theorem replace :
    Live (ready.erase W) common ∧ run (ready.erase W) common = insert C later ∧
    Live (ready.erase C) common ∧ run (ready.erase C) common = insert W later ∧
    (∀ p ∈ common, p.1 ≠ W ∧ p.2 ≠ W ∧ p.1*p.2 ≠ W ∧
      p.1 ≠ C ∧ p.2 ≠ C ∧ p.1*p.2 ≠ C) := by
  simp only [common,Live,run]
  decide

/-- The last survivor can leave via the new pair. Which order works
depends on which of the two left first. -/
theorem remaining :
    V*U = C ∧ U*V = W ∧
    enabled (insert C later) V U ∧ step (insert C later) V U = later ∧
    enabled (insert W later) U V ∧ step (insert W later) U V = later := by decide

/-- Convergence is optional. Even while different survivors remain the
same encounter can already produce K. -/
theorem before_convergence :
    enabled (insert C later) U T ∧ K ∉ insert C later ∧
    K ∈ step (insert C later) U T ∧
    enabled (insert W later) U T ∧ K ∉ insert W later ∧
    K ∈ step (insert W later) U T := by decide

theorem cannot_merge_blindly (l : Script G) :
    run (ready.erase W) l ≠ run (ready.erase C) l := by
  intro h
  have g := congrArg (fun s => run s l.reverse) h
  simp only [rewind] at g
  exact (by decide : ready.erase W ≠ ready.erase C) g

def beforeExit := changeOne ++ [(W,C)]
def firstW := beforeExit ++ ([(Z,C)] ++ (common ++ [(V,U)]))
def firstC := beforeExit ++ ([(W,Z)] ++ (common ++ [(U,V)]))

theorem paths :
    Live old firstW ∧ run old firstW = later ∧
    Live old firstC ∧ run old firstC = later := by
  have p : Live old beforeExit ∧ run old beforeExit = ready := by
    rw [beforeExit,live_append,append,fork.2.2.2]
    exact ⟨⟨fork.2.2.1,newly_available.2.2,trivial⟩,rfl⟩
  obtain ⟨a,b,c,d,_⟩ := without_return
  obtain ⟨e,f,g,h,_⟩ := replace
  obtain ⟨_,_,i,j,k,m⟩ := remaining
  simp only [firstW,firstC,live_append,append,p.1,p.2,Live,run,a,b,c,d,e,f,g,h,i,j,k,m,
    and_self]

private theorem missing {s : State G} (l : Script G) (start : K ∉ s)
    (avoid : ∀ p ∈ l, K ≠ p.1*p.2) : K ∉ run s l := by
  induction l generalizing s with
  | nil => exact start
  | cons p l ih =>
    obtain ⟨x,y⟩ := p
    refine ih (s := step s x y) ?_ (fun t v => avoid _ (List.mem_cons_of_mem _ v))
    by_cases e : enabled s x y
    · rw [step,if_pos e,other _ (avoid (x,y) (by simp) : K ≠ x*y)]
      exact start
    rw [step,if_neg e]
    exact start

/-- Novelty relative to both histories, with every prefix checked. -/
theorem unseen (l r : Script G) (h : l ++ r = firstW ∨ l ++ r = firstC) :
    K ∉ run old l := by
  apply missing l (by decide)
  have a : ∀ p ∈ firstW, K ≠ p.1*p.2 := by decide
  have b : ∀ p ∈ firstC, K ≠ p.1*p.2 := by decide
  intro p m
  have q : p ∈ l ++ r := List.mem_append_left r m
  rcases h with e|e <;> rw [e] at q
  · exact a p q
  · exact b p q

theorem further_still :
    X ∉ later ∧ Y ∉ later ∧ W ∉ later ∧ C ∉ later ∧ R ∉ later ∧ Z ∉ later ∧
    enabled later U T ∧ K ∉ later ∧ K ∈ step later U T ∧
    ¬stillAt 2 K ∧ ¬stillAt 3 K := by
  unfold stillAt
  decide

private theorem blocked {a : G}
    (h : ∀ x ∈ later, ∀ y ∈ later, enabled later x y → x*y ≠ a) :
    ¬CanLeave later a := by
  intro d
  obtain ⟨x,y,e,k⟩ := (leave_by_product d.1).mp d
  exact h x e.1 y e.2.1 e k

/-- K changes an operational question about two pre-existing elements.
Neither is an involution. No fixed-mark test enters the conclusion. -/
theorem renewed :
    ¬CanLeave later T ∧ ¬CanLeave later U ∧ T*T ≠ 1 ∧ U*U ≠ 1 ∧
    CanLeave (step later U T) T ∧ CanLeave (step later U T) U ∧
    CanLeave (step later U T) K := by
  refine ⟨blocked (by decide),blocked (by decide),by decide,by decide,?_,?_,?_⟩
  · exact leave_iff.mpr (from_product (x := K) (y := J) (by decide) (by decide) (by decide))
  · exact leave_iff.mpr (from_product (x := V) (y := K) (by decide) (by decide) (by decide))
  · exact leave_iff.mpr (from_product (x := U) (y := T) (by decide) (by decide) rfl)

/-- R was a temporary opportunity even before the choice of Y or W. -/
theorem temporary :
    run old [(X,Y),(X,R)] = ({X,R,C} : State G) ∧
    enabled ({X,R,C} : State G) R C ∧ ¬stillAt 2 (R*C) ∧ ¬stillAt 3 (R*C) := by
  unfold stillAt
  decide

end Composite.Possibility.Four
