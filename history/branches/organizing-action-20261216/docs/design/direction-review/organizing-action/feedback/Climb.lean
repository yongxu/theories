import NoEndCost

/-! Insert doubled signs into the outward half. They leave the
balance unchanged and give every starting point on one side a turn. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def climb (b : Bool) : Nat → List Bool
  | 0 => []
  | 1 => [b,b,b]
  | n+2 => b::b::b::(!b)::climb b n

def code (m : Nat) (b : Bool) := climb b m ++ (alternate b m).reverse

theorem climb_length (b : Bool) : ∀ m, (climb b m).length = 2*m + m%2
  | 0 => rfl
  | 1 => rfl
  | m+2 => by
    simp only [climb,List.length_cons,climb_length b m]; omega

theorem climb_eq (b : Bool) (h : H) : ∀ m,
    outside (walk h (climb b m)) = outside (walk h (alternate b m))
  | 0 => rfl
  | 1 => eq_walk (OneLook.double h b) [b]
  | m+2 => by
    rw [climb,walk_cons,walk_cons,eq_walk (OneLook.double h b),walk_cons,walk_cons,
      climb_eq b _ m,alternate,alternate,Bool.not_not]
    rfl

theorem paid (m : Nat) (b : Bool) (h : H) :
    (code m b).length = 3*m+m%2 ∧ outside (walk h (code m b)) = outside h := by
  rw [code,List.length_append,climb_length,List.length_reverse,length_out,walk_append,
    eq_walk (climb_eq b h m),reverse_walk]
  omega

theorem block (m : Nat) (b : Bool) :
    code (m+2) b = b::b::b::(!b)::(code m b ++ [!b,b]) := by
  simp [code,climb,alternate,List.reverse_cons]

theorem start_code (m : Nat) (b : Bool) (pos : 0 < m) :
    ∃ xs, code m b = b::xs := by
  cases m with
  | zero => contradiction
  | succ m => cases m <;> simp [code,climb]

theorem extend_targets (xs ys : List Bool) (y : Int) (occurs : y ∈ targets xs) :
    y ∈ targets (xs++ys) := by
  induction xs generalizing y with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.cons_append,step_target]
    rcases (step_target ..).mp occurs with ⟨h,e⟩|later
    · left; refine ⟨?_,e⟩; cases xs <;> first | exact h | contradiction
    · exact Or.inr (ih _ later)

theorem early (b : Bool) (xs : List Bool) (k : Nat) (le : k ≤ 1) :
    -moveBy b k ∈ targets (b::b::b::xs) := by
  rw [step_target,step_target]
  rcases show k=0 ∨ k=1 by omega with rfl|rfl
  · right; left; cases b <;> exact ⟨rfl,rfl⟩
  · left; cases b <;> exact ⟨rfl,rfl⟩

def lead (m : Nat) (b : Bool) := (code m b).take (2*m+1)

theorem lead_length (m : Nat) (b : Bool) (pos : 0 < m) : (lead m b).length = 2*m+1 := by
  rw [lead,List.length_take,(paid m b []).1]; omega

theorem lead_block (m : Nat) (b : Bool) (pos : 0 < m) :
    lead (m+2) b = b::b::b::(!b)::lead m b := by
  rw [lead,block,show 2*(m+2)+1 = 2*m+1+4 by omega]
  simp only [List.take_succ_cons]
  rw [List.take_append_of_le_length (by rw [(paid m b []).1]; omega)]
  rfl

theorem covered (b : Bool) : ∀ m k, 0 < m → k ≤ m → -moveBy b k ∈ targets (lead m b)
  | 0, _, p, _ => by contradiction
  | 1, k, _, le => early b [] k le
  | 2, k, _, le => by
    by_cases h : k ≤ 1
    · exact early b [!b,!b] k h
    · rw [show k = 2 by omega]; cases b <;> decide
  | m+3, k, _, le => by
    rw [lead_block _ b (by omega)]
    by_cases h : k ≤ 1
    · exact early b _ k h
    · apply (step_target ..).mpr; right
      apply (step_target ..).mpr; right
      apply (step_target ..).mpr; right
      apply (step_target ..).mpr; right
      rw [show back (!b) (back b (back b (back b (-moveBy b k)))) = -moveBy b (k-2) by
        cases b <;> simp [back,unit,moveBy] <;> omega]
      exact covered b (m+1) _ (by omega) (by omega)

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
