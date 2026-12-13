import FaultTrace

/-!
# Service after the last opportunity to reactivate a carrier

Only the widths at actual landing times count. The two-tick stride
comes from the six carrier stages, not a restriction on the input.
-/
namespace ReturnFuel.Rebuild.Fault

open Relay (Stage)

def AllLong (w : Stream) (n : Nat) := ∀ i : Nat, w (n+2*i) = true

def FirstShort (w : Stream) (n i : Nat) :=
  w (n+2*i) = false ∧ ∀ j, j < i → w (n+2*j) = true

theorem firstOrNone (w : Stream) (n : Nat) :
    AllLong w n ∨ ∃ i, FirstShort w n i := by
  have yes {b : Bool} (h : b ≠ false) : b = true := by cases b <;> first | contradiction | rfl
  by_cases h : ∃ i : Nat, w (n+2*i) = false
  · right
    obtain ⟨i,h⟩ := h
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases prev : ∃ j, j < i ∧ w (n+2*j) = false
      · obtain ⟨j,lt,hj⟩ := prev
        exact ih j lt hj
      · exact ⟨i,h,fun j l => yes fun e => prev ⟨j,l,e⟩⟩
  · exact .inl (fun i => yes fun e => h ⟨i,e⟩)

def Landing (s : Stage) := s = .launch ∨ s = .receive

def Follows (z : Nat → Stage) (p w : Stream) :=
  ∀ i, z (i+1) = (z i).next (p i) true (w i)

def Kept (z : Nat → Stage) := Succeeds fun i => (z i).frame

variable {z : Nat → Stage} {p w : Stream} {n : Nat}

theorem stride (step : Follows z p w) (here : Landing (z n)) (i : Nat)
    (good : ∀ j, j < i → w (n+2*j) = true) :
    Landing (z (n+2*i)) := by
  induction i with
  | zero => exact here
  | succ i ih =>
    have h := ih (fun j l => good _ (by omega))
    rw [show n+2*(i+1) = n+2*i+1+1 by omega,step,step,good i (by omega)]
    rcases h with h|h <;> rw [h] <;> exact .inr rfl

theorem keepGoing (step : Follows z p w) (here : Landing (z n))
    (long : AllLong w n) : Kept z := by
  have arrive (i : Nat) : z (n+2*i+1) = .stay := by
    rw [step,long i]
    rcases stride step here i (fun j _ => long j) with h|h <;> rw [h] <;> rfl
  have back (i : Nat) : z (n+2*i+2) = .receive := by
    rw [step,arrive]
    rfl
  refine ⟨fun i => ?_,⟨n+1,fun k hk => ?_⟩,fun i => ⟨n+2*i+2,by omega,?_⟩⟩
  · dsimp only
    cases z i <;> exact ⟨by decide,by decide⟩
  · dsimp only
    let i := (k-(n+1))/2
    rcases (show k = n+2*i+1 ∨ k = n+2*i+2 by dsimp [i]; omega) with h|h
    · rw [h,arrive]; exact Nat.zero_lt_succ _
    · rw [h,back]; exact Nat.zero_lt_succ _
  · dsimp only
    rw [back]
    rfl

theorem lastChance (step : Follows z p w) (here : Landing (z n))
    (dark : ∀ j, n < j → p j = false) : Kept z ↔ AllLong w n := by
  refine ⟨fun success => ?_,keepGoing step here⟩
  rcases firstOrNone w n with yes|⟨i,fail,good⟩
  · exact yes
  have lost : z (n+2*i+1) = .miss := by
    rw [step,fail]
    rcases stride step here i good with h|h <;> rw [h] <;> rfl
  have off (t : Nat) (l : n+2*i+2 ≤ t) : z t = .rest := by
    induction l with
    | refl => rw [step,lost,dark _ (by omega)]; rfl
    | @step j l ih =>
      rw [step,ih,dark j (Nat.le_trans (by omega : n+1 ≤ n+2*i+2) l)]
      rfl
  obtain ⟨t,h⟩ := success.2.1
  have impossible : 0 < (z (max (n+2*i+2) t)).frame.r := h _ (Nat.le_max_right _ _)
  rw [off _ (Nat.le_max_left _ _)] at impossible
  exact False.elim (Nat.not_lt_zero _ impossible)

#print axioms firstOrNone
#print axioms stride
#print axioms keepGoing
#print axioms lastChance

end ReturnFuel.Rebuild.Fault
