import EachParticipant

/-! Reindex a physical execution only AFTER the local answers
are known to be distinct. The runtime does not use a labelling
oracle, change an address or drop a participant. -/
set_option autoImplicit false
namespace InTime.Arrivals
open SharedDecision Composite JointDecision.Arrival Finset
noncomputable section
variable {G : Type*} [Group G] [DecidableEq G]

def labels : Places ≃ Past where
  toFun := label
  invFun x := if x = history 0 then Division.Demo.a
    else if x = history 1 then Division.Demo.m else Division.Demo.b
  left_inv := by rintro (_|(_|⟨⟨⟩⟩)) <;> decide
  right_inv := by
    intro x
    obtain ⟨k,rfl⟩ := history.surjective x
    fin_cases k <;> decide

def byAddress (w : Places ≃ Past) (z : Current G) : Layout.Field Past G :=
  ⟨z.stage ∘ w.symm,z.stock⟩

variable {cmd : Local G} {s : State G} {S : Finset Places} {z : Current G} {k : ℕ}
    {w : Places ≃ Past} {d : Layout Past G}

omit [Group G] [DecidableEq G] in
theorem reindexStart (same : ∀ i, cmd i = some (w i,d.pair (w i))) (S : Finset Places) :
    byAddress w (beginAt cmd S d.base) = d.start (S.image w) := by
  unfold byAddress beginAt Layout.start
  congr 1
  funext j
  simp [same,show j ∈ S.image w ↔ w.symm j ∈ S by
    rw [mem_image];simp only [Equiv.apply_eq_iff_eq_symm_apply,exists_eq_right]]

theorem reindexStep (w : Places ≃ Past) (d : Layout Past G) (z : Current G)
    (i : Places) (a : Try Past) :
    byAddress w (advance z i (w i,d.pair (w i)) a) =
      d.attempt (byAddress w z) (w i) a := by
  simp only [byAddress,advance,Layout.attempt,Function.comp_apply,Equiv.symm_apply_apply]
  congr 1
  funext j
  obtain ⟨l,rfl⟩ := w.surjective j
  by_cases eq : l = i
  · subst l;rw [Function.comp_apply,Equiv.symm_apply_apply,Function.update_self,Function.update_self];rfl
  simp [eq]

theorem reindexRun (same : ∀ i, cmd i = some (w i,d.pair (w i)))
    (run : Took cmd (beginAt cmd S d.base) k z) :
    d.Run (d.start (S.image w)) k (byAddress w z) := by
  induction run with
  | here => rw [reindexStart same];exact .here
  | @add y n i job a _ got can ih =>
    rw [same,Option.some.injEq] at got
    subst job
    rw [reindexStep]
    exact .add ih (by simpa [byAddress] using can)

omit [Group G] [DecidableEq G] in
theorem reindexEnd (same : ∀ i, cmd i = some (w i,d.pair (w i))) (done : ended cmd z) :
    Layout.stopped (byAddress w z) := by
  intro j a
  exact done _ _ (same (w.symm j)) a

end
end InTime.Arrivals
