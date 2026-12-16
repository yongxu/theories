import AnySender

/-! Restoring zero after two pulses gives only one live sign.
Either sign can begin the other message at a different start. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem two_at_zero (xs : List Bool) (len : xs.length = 2) (stop : outside (walk [] xs) = 0) :
    ∃ a, voices [] xs = [a] := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, xs = [x,y] := by
    cases xs with
    | nil => simp at len
    | cons x xs =>
      cases xs with
      | nil => simp at len
      | cons y ys =>
        rw [List.length_cons,List.length_cons] at len
        rw [List.eq_nil_of_length_eq_zero (show ys.length = 0 by omega)]
        exact ⟨x,y,rfl⟩
  have zero : port (walk [] [x,y]) = none := by rw [read_outside,stop]; rfl
  refine ⟨!x,?_⟩
  rw [voices,path,zero]; cases x <;> rfl

theorem starts_live (h : H) (a : Bool) (on : port h = some a) (xs : List Bool) :
    ∃ v, voices h xs = a::v := by
  cases xs with
  | nil => refine ⟨[],?_⟩; change [port h].filterMap id = _; rw [on]; rfl
  | cons b xs => rw [voice_cons,on]; exact ⟨_,rfl⟩

theorem no_singleton {m k n : Nat} {send : Sender} (ok : Exchange m k n send)
    (pos : 0 < m) : 4 ≤ n := by
  obtain ⟨even,le⟩ := limits ok
  by_cases big : 4 ≤ n
  · exact big
  have len : n = 2 := by omega
  obtain ⟨_,paid,read,fixed,yes⟩ := ok
  have small : size [] ≤ m := Nat.zero_le _
  have learned (b : Bool) := stays read fixed [] (send b []) b k (yes [] small b)
  obtain ⟨l,r⟩ := paid [] small true
  obtain ⟨a,first⟩ := two_at_zero _ (l.trans len) r
  have positive := learned true
  rw [first] at positive
  let h := [single (!a)]
  have on : port h = some a := by unfold h; cases a <;> rfl
  have tiny : size h = 1 := by unfold h; cases a <;> rfl
  have negative := yes h (by omega) false
  obtain ⟨v,eq⟩ := starts_live h a on ((send false h).take k)
  rw [eq,show a::v = [a]++v from rfl,fixed _ _ _ positive] at negative
  contradiction

def Budget (m k n : Nat) :=
  k ≤ n ∧ m+1 ≤ k ∧ n%2 = 0 ∧ 2 ≤ n ∧ 2*m ≤ n ∧ (0 < m → 4 ≤ n)

theorem any_bound {m k n : Nat} {send : Sender} (ok : Exchange m k n send) :
    Budget m k n := by
  obtain ⟨even,base⟩ := limits ok
  exact ⟨ok.1,wait_for_difference ok,even,by omega,by omega,no_singleton ok⟩

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
