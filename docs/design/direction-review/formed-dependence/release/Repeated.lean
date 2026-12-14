import Reuse
import Earliest

namespace Release
open Matrix Equiv
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V] [Fintype V] [Fintype I]
  {s : Net I V} {i j : I}

/-- One choice of input works for every finite sequence of other
recipients. Neither that input nor the carrier needs to be reselected. -/
theorem from_gain (v : Valid s) (h : More (table s) (table (meet s i j))) :
    let a := meet s i j
    ∃ u, table s *ᵥ u = 0 ∧ ∀ L : List I, i ∉ L →
      ∃! t, Pass u a L t ∧ Pure t (table t *ᵥ u) (op a i) := by
  intro a
  obtain ⟨u,z,p⟩ := reusable v h
  refine ⟨u,z,?_⟩
  intro L away
  obtain ⟨t,r,_,_,_,g⟩ := arbitrary_uses (v.meet_valid i j) p L away
  exact ⟨t,⟨r,g⟩,fun _ q => determined q.1 r⟩

end
namespace Example
noncomputable section

theorem stable : Ready openRow drive 0 := by
  refine ⟨only_after,uniform _ _ ?_⟩
  change drive 0 = drive 2
  norm_num [drive,w]

theorem still_emits : Pure used (table used *ᵥ drive) carrier := by
  have r := retained (open_run.valid valid) stable 2 (by decide : (2:I) ≠ 0)
  rw [show table used *ᵥ drive = Pi.single 0 1 from r.1]
  exact emits used 0

theorem again : carryTo used 2 carrier = openRow := by
  funext k
  by_cases h : k = 2
  · subst k; rfl
  · rw [carryTo,Function.update_of_ne h]
    exact away openRow h 0

theorem repeat_pass (n : Nat) :
    Pass drive openRow (List.replicate n 2) (if n % 2 = 0 then openRow else used) := by
  induction n using Nat.twoStepInduction with
  | zero => exact .stop _
  | one => exact .next emission (.stop _)
  | more n ih _ =>
    rw [List.replicate_succ,List.replicate_succ,
      show (n+2)%2 = n%2 from Nat.add_mod_right n 2]
    apply Pass.next emission
    change Pass drive used _ _
    apply Pass.next still_emits
    rwa [again]

/-- Restore the original sender after any number of uses. The *same*
public linear readout then distinguishes exactly the parity of the count.
It is not a record of the absolute number of steps. -/
theorem memory (n : Nat) {t : Net I V} (r : Pass drive openRow (List.replicate n 2) t) :
    let after := meet t 0 1
    table after *ᵥ drive = 0 ∧ ¬Single (table after) 0 ∧
    observe after - observe ready = (n%2 : Nat) := by
  rw [determined r (repeat_pass n)]
  intro after
  have rem := residue
  rw [reset.1] at rem
  by_cases even : n%2 = 0
  · have e : after = ready := by unfold after; rw [if_pos even]; exact reset.1
    rw [e,drive,mulVec_smul,dark (prepare_run.valid valid) quiet_at,smul_zero,even]
    exact ⟨rfl,(unavailable 0).2.2,by simp⟩
  · have e : after = closed := by unfold after; rw [if_neg even]; rfl
    rw [e,drive,mulVec_smul,spent.1,smul_zero,show n%2 = 1 by omega,Nat.cast_one]
    exact ⟨rfl,spent.2.1,rem⟩

end
end Example
end Release
