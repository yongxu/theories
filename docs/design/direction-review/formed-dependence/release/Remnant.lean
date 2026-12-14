import Emission

namespace Release.Example
open Equiv Matrix Finset
noncomputable section

/-- The emitted operation, not a choice among rows, fixes what the old
intertwining law does to the receiver. The receiver is supplied externally. -/
theorem transfer {g : Perm V} (p : Pure openRow (table openRow *ᵥ drive) g)
    (z : Perm V) :
    z * g = g * op openRow 2 ↔ z = swap 0 3 := by
  rw [determines only_after p 2]
  rfl

theorem triggered :
    meet ready 2 0 = ready ∧ used 2 = (0,3) ∧ ready 2 = (2,3) := by
  refine ⟨?_,rfl,rfl⟩
  funext i
  by_cases h : i = 2
  · subst i; rfl
  · exact away ready h 0

/-- The old one-round experiment can also detect the newly possible
coupling, without treating its real output as another transposition. -/
theorem old_probe :
    ¬Return.Acts (table ready) 0 2 ∧ Return.Acts (table openRow) 0 2 ∧
    (∀ n : Nat, Return.update^[n] (table ready) *ᵥ w = 0) ∧
    (Return.update (table openRow) *ᵥ w) 2 = -(1/2) := by
  have none : Return.response (table ready) 2 0 = 0 := by
    rw [pair_response ready (prepare_run.valid valid)]
    change ((0:ℝ) + 0)/2 = 0
    norm_num
  have on : Return.response (table openRow) 2 0 = 1/2 := by
    rw [pair_response openRow (open_run.valid valid)]
    change ((1:ℝ) + 0)/2 = 1/2
    norm_num
  have ne : (2:I) ≠ 0 := by decide
  rw [Return.acts_iff _ ne,Return.acts_iff _ ne,none,on,receive signal ne,on]
  refine ⟨by simp,by norm_num,quiet _ (dark (prepare_run.valid valid) quiet_at),by norm_num⟩

theorem reset :
    skip = ready ∧ (∀ i : I, i ≠ 2 → closed i = ready i) ∧ closed 2 = (0,3) := by
  have eq : skip = ready := by
    funext i
    by_cases e : i = 0
    · subst i; rfl
    · exact (away openRow e 1).trans (away ready e 1)
  refine ⟨eq,?_,rfl⟩
  intro i ne
  by_cases e : i = 0
  · subst i; rfl
  · exact (away used e 1).trans ((away openRow ne 0).trans (away ready e 1))

theorem closed_dark : BalancedAt closed w := by
  intro i
  by_cases h : i = 2
  · subst i
    rw [reset.2.2]
    norm_num [w,show (3:V) ≠ 0 by decide,show (3:V) ≠ 2 by decide]
  · rw [reset.2.1 _ h]; exact quiet_at i

theorem spent :
    table closed *ᵥ w = 0 ∧ ¬Single (table closed) 0 ∧
    (∀ u : V → ℝ, ¬Pure closed (table closed *ᵥ u) carrier) := by
  have v := closed_run.valid valid
  have path : Bypass closed 0 := by
    have a : Around closed 0 0 := Around.start
    exact Around.right (j := 4) (by decide) a
  exact ⟨dark v closed_dark,fun can =>
    ((single_iff (i := 0) v closed_dark (by change w 0 = 1; norm_num [w])).mp can) path,
    fun u => (no_others _).2.2⟩

/-- Same common second preparation, same amplitude readout. Its value
changes even after restoring the sender and losing the extra output. -/
def observe (s : Net I V) : ℝ := send s (table s *ᵥ Pi.single 0 1) 3 0

theorem residue : observe closed - observe skip = 1 := by
  rw [reset.1]
  let term (s : Net I V) (i : I) : ℝ :=
    if op s i 3 = 0 then (table s *ᵥ Pi.single 0 1) i else 0
  change (∑ i, term closed i) - (∑ i, term ready i) = 1
  rw [← sum_sub_distrib,sum_eq_single_of_mem 2 (mem_univ _)]
  · have a : op closed 2 3 = 0 := rfl
    have b : op ready 2 3 ≠ 0 := by decide
    unfold term
    rw [if_pos a,if_neg b,sub_zero,read closed (closed_run.valid valid)]
    change (Pi.single 0 1 : V → ℝ) 0 + (Pi.single 0 1 : V → ℝ) 3 = 1
    rw [Pi.single_eq_same,Pi.single_eq_of_ne (by decide : (3:V) ≠ 0),add_zero]
  · intro k _ ne
    simp only [term,op,mulVec,dotProduct,table,of_apply,reset.2.1 k ne,sub_self]

end
end Release.Example
