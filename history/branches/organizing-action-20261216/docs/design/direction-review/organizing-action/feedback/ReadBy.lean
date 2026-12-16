import TwoKinds

/-! Count only live signs. Commit against the first sign as soon
as a repeat arrives, or for it upon hearing sign number n+1. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def readBy (n : Nat) : Reader := fun xs =>
  let first := xs.head?.getD false
  if listen none (xs.take (n+1)) = none then
    if n < xs.length then some first else none
  else some (!first)

theorem stable (n : Nat) : Irrevocable (readBy n) := by
  intro xs ys b yes
  have nonempty : xs ≠ [] := by intro x; simp [readBy,x,listen] at yes
  have start : (xs++ys).head? = xs.head? := by cases xs <;> first | contradiction | rfl
  unfold readBy at yes ⊢
  dsimp only at yes ⊢
  rw [start,List.length_append]
  by_cases same : listen none (xs.take (n+1)) = none
  · rw [if_pos same] at yes
    by_cases long : n < xs.length
    · rw [if_pos long] at yes
      rwa [List.take_append_of_le_length (show n+1 ≤ xs.length from long),if_pos same,if_pos (by omega)]
    · simp [long] at yes
  · rw [if_neg same] at yes
    obtain ⟨c,on⟩ := Option.ne_none_iff_exists'.mp same
    rw [List.take_append,latch none _ _ c on]
    exact yes

theorem early_answer (xs : List Bool) (n : Nat) (le : xs.length ≤ n+1)
    (again : listen none xs ≠ none) : readBy n xs = some (!xs.head?.getD false) := by
  simp [readBy,List.take_of_length_le le,again]

theorem late_answer (xs : List Bool) (n : Nat) (long : n < xs.length)
    (no : listen none xs = none) : readBy n xs = some (xs.head?.getD false) := by
  have first : listen none (xs.take (n+1)) = none := by
    cases e : listen none (xs.take (n+1)) with
    | none => rfl
    | some b =>
      have bad := latch none _ (xs.drop (n+1)) b e
      rw [List.take_append_drop,no] at bad
      contradiction
  simp [readBy,first,long]

theorem read_code (h : H) (b : Bool) (m : Nat) (small : size h ≤ m) (pos : 0 < m) :
    readBy (2*m) (voices h (lead m b)) = some b := by
  have first : (voices h (lead m b)).head? = some ((port h).getD (!b)) := by
    obtain ⟨xs,e⟩ := start_code m b pos
    rw [lead,e,List.take_succ_cons,first_live]
  by_cases on : port h = some b
  · have live := agrees h b m on
    obtain ⟨v,eq⟩ := extends_path h (lead m b) ((code m b).drop (2*m+1))
    unfold lead at eq
    rw [List.take_append_drop] at eq
    rw [eq] at live
    have yes : none ∉ path h (lead m b) := fun x => live (List.mem_append_left _ x)
    have len := (entire ..).mpr yes
    rw [lead_length m b pos] at len
    rw [late_answer _ _ (by omega) (alternating _ _ yes),first,on]; rfl
  · have again := disagrees h b m on small pos
    have le := short h _ again
    rw [lead_length m b pos] at le
    rw [early_answer _ (2*m) le again,first]
    rcases e : port h with _|(_|_) <;> cases b <;> first | rfl | contradiction

theorem readable_lead (m : Nat) (pos : 0 < m) : Readable m (lead m) :=
  ⟨readBy _,stable _,fun h small b => read_code h b m small pos⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
