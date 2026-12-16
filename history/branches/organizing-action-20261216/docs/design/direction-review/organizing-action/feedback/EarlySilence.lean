import Missed

/-! For the first k pulses to differ, a query must find silence
before both words have emitted k pulses. One may finish early. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem parting (h : H) (p : Plan) (k : Nat)
    (diff : (run h p).take k ≠ (fixedWord p).take k) :
    outside h ∈ asks p ∧ Touch h ((fixedWord p).take k) := by
  induction p generalizing h k with
  | done => exact (diff rfl).elim
  | put b p ih =>
    cases k with
    | zero => exact (diff rfl).elim
    | succ k =>
      rw [run,fixedWord,List.take_succ_cons,List.take_succ_cons] at diff
      obtain ⟨yes,u,v,eq,z⟩ :=
        ih (hit h b) k (fun e => diff (congrArg (b :: ·) e))
      rw [fixedWord,List.take_succ_cons,eq]
      exact ⟨(backwards h b _).mpr yes,b::u,v,rfl,z⟩
  | ask p q _ ih =>
    by_cases silent : port h = none
    · rw [read_outside,sign_none] at silent
      exact ⟨List.mem_cons.mpr (.inl silent),[],_,rfl,silent⟩
    · rw [run,if_neg silent,fixedWord] at diff
      obtain ⟨a,b⟩ := ih h k diff
      exact ⟨List.mem_cons.mpr (.inr a),b⟩

theorem difference (h g : H) (xs : List Bool) :
    outside (walk h xs) - outside (walk g xs) = orient xs.length (outside h - outside g) := by
  induction xs generalizing h g with
  | nil => rfl
  | cons b xs ih =>
    rw [walk_cons,walk_cons,ih,hit_outside,hit_outside,List.length_cons]
    unfold orient
    split <;> split <;> omega

theorem same_return (h g : H) (xs : List Bool) (even : xs.length%2 = 0)
    (ends : outside (walk h xs) = outside h) :
    outside (walk g xs) = outside g := by
  have eq := difference h g xs
  rw [orient,if_pos even,ends] at eq
  omega

/-- The signs a particular starting value could distinguish
without either a queried silence or a turn in the fixed prefix. -/
def Plain (m k : Nat) (p : Plan) :=
  ∃ h, size h ≤ m ∧ (voices h ((run h p).take k)).head? = some true ∧
    listen none (voices h ((run h p).take k)) = none

theorem exclude {m k : Nat} {p : Bool → Plan} (read : Reader) (fixed : Irrevocable read)
    (yes : ∀ h, size h ≤ m → ∀ b, read (voices h ((run h (p b)).take k)) = some b) :
    ∃ b, ¬ Plain m k (p b) := by
  by_cases a : Plain m k (p true)
  · refine ⟨false,?_⟩
    rintro ⟨g,sm,y,no⟩
    obtain ⟨h,small,x,none⟩ := a
    have u := yes h small true
    have v := yes g sm false
    rcases Nat.le_total (voices h ((run h (p true)).take k)).length
        (voices g ((run g (p false)).take k)).length with le|le
    · obtain ⟨w,e⟩ := plain_prefix _ _ le none no (x.trans y.symm)
      rw [e,fixed _ _ _ u] at v; contradiction
    · obtain ⟨w,e⟩ := plain_prefix _ _ le no none (y.trans x.symm)
      rw [e,fixed _ _ _ v] at u; contradiction
  · exact ⟨true,a⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
