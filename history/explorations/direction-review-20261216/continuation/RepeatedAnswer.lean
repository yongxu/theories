import RepeatedPassage

/-! Nothing is initialized between requests. The same receiver, in
uninterrupted local time, sees preparation, decision and reply. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite Finset
open JointDecision.Attempts.Futures
open Handoff.Four
set_option maxRecDepth 4096
variable {s : Net}

theorem rightTime (p : Told s) : answer s (c,f) = true ↔ v ∈ s.scene.stock := by
  have on := possible p.present (show enabled fixed c f by decide)
  rw [answer,accepts,p.here,p.sync,p.message,p.track]
  cases (read s a).out <;> cases (read s c).out <;> simp [on]

theorem receivedOnce (p : Told s) (absent : v ∉ s.scene.stock) : Rest (write s (c,f)) := by
  have on := possible p.present (show enabled fixed c f by decide)
  have fresh : (write s (c,f)).scene.stock = insert v s.scene.stock := by
    change step s.scene.stock c f = _
    rw [step,if_pos on,products.2.1,Composite.flip,if_neg absent]
  have aa := remote (x := c) (y := f) s a (by decide) (by decide) (by decide)
  have eq : (read s a).out = (read s c).out :=
    not_not.mp fun ne => absent (p.track.mpr ne)
  refine ⟨⟨fixedAfter p.present on (by decide),?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [fresh,mem_insert]
    exact not_or.mpr ⟨by decide,p.spare⟩
  · rw [fresh,aa,atLeft on,eq]
    cases (read s c).out <;> simp
  · rw [atRight on,atLeft on,p.sync]
  · rw [atRight on];exact p.here
  · rw [remote s h (by decide) (by decide) (by decide),aa]
    exact p.noH
  · rw [remote s d (by decide) (by decide) (by decide),
      remote s e (by decide) (by decide) (by decide)]
    exact p.noD
  · rw [atRight on,p.sync]
    simp

theorem sameMachine (p : Told s) :
    let t := act s (c,f)
    enabled s.scene.stock c f ∧ both 1 s.scene.stock c f (answer s (c,f)) ∧
    answer (write s (c,f)) (c,f) = false ∧
    t.scene.stock = insert v s.scene.stock ∧ Rest t := by
  have on := possible p.present (show enabled fixed c f by decide)
  refine ⟨on,?_,secondQuiet on,?_⟩
  · rw [criterion on,products.2.1]
    exact rightTime p
  dsimp only [act]
  split
  next yes =>
    have old := (rightTime p).mp yes
    change (double s c).scene.stock = _ ∧ Rest (double s c)
    refine ⟨by rw [oldStock,insert_eq_of_mem old],
      preserved p.toCoherent on (by decide),?_⟩
    rw [twiceRight on,p.sync]
  next no =>
    have absent : v ∉ s.scene.stock := fun h => no ((rightTime p).mpr h)
    refine ⟨?_,receivedOnce p absent⟩
    change step s.scene.stock c f = _
    rw [step,if_pos on,products.2.1,Composite.flip,if_neg absent]

/-- Each input contains the intervening changes and the number of
additional preparatory returns. None of these indices goes to act. -/
abbrev Round := List Change × Nat

def script (r : Round) :=
  r.1.map Change.call ++ copies r.2 ++ [(c,f)]

def works (s : Net) : List Round → Prop
  | [] => True
  | r::more =>
    let t := (r.1.map Change.call).foldl act s
    let u := (copies r.2).foldl act t
    let next := (script r).foldl act s
    Live s.scene.stock (r.1.map Change.call) ∧ quiet s (r.1.map Change.call) = true ∧
    Live t.scene.stock (copies r.2) ∧ quiet t (copies r.2) = true ∧
    keptDuring t.scene.stock t.scene.stock (copies r.2) ∧
    u.scene.stock = t.scene.stock ∧ enabled u.scene.stock c f ∧
    both 1 u.scene.stock c f (answer u (c,f)) ∧
    answer (write u (c,f)) (c,f) = false ∧
    next.scene.stock = insert v t.scene.stock ∧ works next more

theorem continueFrom (p : Rest s) (rounds : List Round) : works s rounds := by
  induction rounds generalizing s with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨used,off,ready⟩ := changes p r.1
    obtain ⟨live,none,hold,back,report⟩ := deliveredAgain ready r.2
    obtain ⟨on,ok,once,finished,again⟩ := sameMachine report
    rw [back] at finished
    rw [works]
    simp only [script,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨used,off,live,none,hold,back,on,ok,once,finished,ih again⟩

/-- From the original two operations, for any finite number of rounds.
The order and the supply of encounters are still assumptions. -/
theorem unbroken (rounds : List Round) :
    works (Handoff.Shared.prior.foldl act origin) rounds := by
  rw [born.1]
  exact continueFrom born.2 rounds

end ContinuationChoice.Encounter.Field.Renew
