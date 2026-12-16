import AddressedByReading

/-! Match every actual program, the physical state produced by
the two trials, and the trajectories of all the participants.
The common layout in the proof is inferred after the fact. -/
set_option autoImplicit false
namespace InTime.Arrivals
open LastCrossing SharedDecision JointDecision.Raw.Four JointDecision.Attempts
open AtTheReceiver Composite JointDecision.Arrival JointDecision.Hidden Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G] {d : Two G} {p q : Past} {n : ℕ}

def afterTrials (d : Two G) (p q h : Past) :=
  let s := scene d powers h
  run s (path s 2 (tryBoth d p q))

theorem realStart (fr : d.Free) (ne : p ≠ q) (e : Bool) :
    afterTrials d p q (which p q e) = leftWith d powers (which p q e) := by
  have ok := (dispatch fr ne (which p q e)).mpr (by cases e; exact .inr rfl;exact .inl rfl)
  exact Eq.trans (show afterTrials _ _ _ _ = departed _ _ _ from ok) (leftBefore fr)

theorem opposite (ne : p ≠ q) (e : Bool) : which p q e ≠ which p q (!e) := by
  cases e
  · exact ne.symm
  exact ne

theorem goal (d : Two G) (p q : Past) (e : Bool) :
    both d powers (which p q e) (which p q (!e)) = both d powers p q := by
  cases e
  · exact eitherOrder d powers _ _
  rfl

/-- A statement about physical states and commands only.
Neither a label nor the proof's auxiliary frame occurs here. -/
def succeeds (orders : Local G) (s t : State G) (a : G) (S : Finset Places) :=
  ∀ k z, Took orders (beginAt orders S s) k z →
    k ≤ 6 * S.card ∧ s ⊆ z.stock ∧ a ∉ z.stock ∧
    (ended orders z → z.stock = t) ∧
    (∃ m w, Took orders z m w ∧ Took orders (beginAt orders S s) (k+m) w ∧
      ended orders w ∧ w.stock = t)

def untouched (orders : Local G) (s : State G) (S : Finset Places) :=
  ∀ k z, Took orders (beginAt orders S s) k z → k = 0 ∧ z.stock = s ∧ ended orders z

theorem counted (S : Finset Places) (w : Places ≃ Past) :
    (S.image w).card * (Fintype.card Past + 3) = 6 * S.card := by
  rw [card_image_of_injective _ w.injective,Fintype.card_congr history.symm,Fintype.card_fin]
  exact Nat.mul_comm _ _

theorem physical (fr : d.Free) (ne : p ≠ q) (e : Bool)
    {cmd : Local G} (w : Places ≃ Past) (ok : ∀ i, cmd i = some
      (w i,(useStock d (which p q e) (which p q (!e))).pair (w i)))
    {S : Finset Places} (has : S.Nonempty) :
    succeeds cmd (afterTrials d p q (which p q e)) (both d powers p q) d.a S := by
  let m := useStock d (which p q e) (which p q (!e))
  have initial : afterTrials d p q (which p q e) = m.base := realStart fr ne e
  rw [initial]
  intro k z trace
  have valid : m.Fits := fits fr (opposite ne e)
  have seq := reindexRun ok trace
  obtain ⟨limit,stock,inert,last⟩ := Layout.everyOrder valid (has.image _) seq
  rw [counted] at limit
  refine ⟨limit,stock,?_,?_,?_⟩
  · exact mt (inert d.a (nowhereA fr (opposite ne e))).mp (absent fr _ _)
  · intro stop
    exact (last (reindexEnd ok stop)).trans (goal d p q e)
  obtain ⟨r,t,more,done⟩ := canFinish cmd z
  have all := followedBy trace more
  have finish := (Layout.everyOrder valid (has.image _) (reindexRun ok all)).2.2.2
  exact ⟨r,t,more,all,done,(finish (reindexEnd ok done)).trans (goal d p q e)⟩

/-- Votes here concern *making the other partner*, not a
previous proposal to reinstate A. S can be any nonempty set of
descendants with an execution opportunity after sampling ends. -/
theorem handoff (fr : d.Free) (ne : p ≠ q)
    (available : Entire → ℕ) (time : 3 ≤ n ∧ inReach (available ∘ place middle) n)
    (way e old : Bool) (w : H → ℤ) {v : Division.Values (Option J)} {u : Shares}
    (x : JointDecision.Field.inherits (changed d p q way e w (if old then 3 else 0)) middle v)
    (y : JointDecision.Field.inherits v none u) (votes : Entire → Bool)
    {S : Finset Places} (has : S.Nonempty) :
    let cmd := orders d p q available way u votes n
    let veto := refused old (votes ∘ place middle)
    (veto → (∀ i, cmd i = none) ∧ untouched cmd (afterTrials d p q (which p q e)) S) ∧
    (¬veto →
      succeeds cmd (afterTrials d p q (which p q e)) (both d powers p q) d.a S) := by
  have localRule := everyone fr ne available time way e old w x y votes
  constructor
  · intro veto
    have none := fun i => (localRule i).1 veto
    exact ⟨none,fun _ _ trace => noAttempt none trace⟩
  exact fun h => physical fr ne e labels (fun i => (localRule i).2 h) has

end
end InTime.Arrivals
