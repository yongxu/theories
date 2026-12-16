import Priority

/-! Start one unit away from silence. An active test and the
ordinary repeated pulse have different opportunities to learn. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.OneLook

def test (k : Nat) (xs : List Bool) := (List.replicate (2*k) true) ++ xs

theorem congruent (g h : H) (c : Bool) (ys : List Bool) (eq : outside g = outside h) :
    outside (sendWord g c ys) = outside (sendWord h c ys) := by
  induction ys generalizing g h with
  | nil => exact eq
  | cons a ys ih => rw [cons,cons]; exact ih _ _ (by rw [hit_outside,hit_outside,eq])

theorem cancel (h : H) (c : Bool) (n : Nat) (xs : List Bool) :
    outside (sendWord h c (test n xs)) = outside (sendWord h c xs) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [test,Nat.mul_succ,List.replicate_succ,List.replicate_succ,
      List.cons_append,List.cons_append,cons,cons]
    have e : outside (hit (hit h (via c true)) (via c true)) = outside h :=
      twice_outside h (some (via c true))
    exact (congruent _ _ c (test n xs) e).trans (ih h)

theorem necessary (h : H) (xs : List Bool) (r : Nat)
    (unitStart : size h = 1) (can : Possible h xs r) :
    0 < xs.length ∧ 2 ≤ r ∧ (xs.length+r)%2 = 1 := by
  obtain ⟨ne,fit⟩ := (exact h xs r (by omega)).mp can
  refine ⟨?_,?_,?_⟩
  · cases xs
    · exact False.elim (ne rfl)
    · simp
  · obtain ⟨c,high⟩ := peak h xs unitStart ne
    have bound := (fit c).1
    split at high <;> omega
  · have a := (fit true).2
    have b := (range h true xs).2
    omega

theorem odd_look (h : H) (n r : Nat) (unitStart : size h = 1)
    (room : 2 ≤ r) (even : r%2 = 0) :
    Possible h (test n [true]) r := by
  rw [exact _ _ _ (by omega)]
  unfold size at unitStart
  simp only [Fits,read_outside,size,cancel,cons,show ∀ g c, sendWord g c [] = g by intros; rfl,
    hit_outside]
  rcases show outside h = 1 ∨ outside h = -1 by omega with a|a <;> rw [a] <;>
    refine ⟨by decide,fun c => ?_⟩ <;> cases c <;>
    simp only [via,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;> omega

theorem even_look (h : H) (n r : Nat) (unitStart : size h = 1)
    (room : 3 ≤ r) (odd : r%2 = 1) :
    Possible h (test n [true,false]) r := by
  rw [exact _ _ _ (by omega)]
  unfold size at unitStart
  simp only [Fits,read_outside,size,cancel,cons,show ∀ g c, sendWord g c [] = g by intros; rfl,
    hit_outside]
  rcases show outside h = 1 ∨ outside h = -1 by omega with a|a <;> rw [a] <;>
    refine ⟨by decide,fun c => ?_⟩ <;> cases c <;>
    simp only [via,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false] <;> omega

/-- The observer may choose any k initial signs, read once, then
choose all r remaining signs based only on that reading. -/
theorem window (h : H) (k r : Nat) (unitStart : size h = 1) :
    (∃ xs : List Bool, xs.length = k ∧ Possible h xs r) ↔
    0 < k ∧ 2 ≤ r ∧ (k+r)%2 = 1 := by
  constructor
  · rintro ⟨xs,rfl,ok⟩
    exact necessary _ _ _ unitStart ok
  rintro ⟨positive,room,odd⟩
  by_cases even : k%2 = 0
  · refine ⟨test (k/2-1) [true,false],?_,even_look h _ _ unitStart (by omega) (by omega)⟩
    simp [test]; omega
  · refine ⟨test (k/2) [true],?_,odd_look h _ _ unitStart room (by omega)⟩
    simp [test]; omega

theorem passive (h : H) (b : Bool) (k r : Nat) (unitStart : size h = 1) :
    Possible h (List.replicate k b) r ↔ k%2 = 1 ∧ 2 ≤ r ∧ r%2 = 0 := by
  have value (c : Bool) :
      outside (sendWord h c (List.replicate k b)) =
      if k%2 = 1 then -(outside h + if via c b then 1 else -1) else outside h := by
    clear unitStart
    induction k generalizing h with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,cons,ih,hit_outside]
      split <;> split <;> omega
  constructor
  · intro ok
    obtain ⟨_,room,odd⟩ := necessary _ _ _ unitStart ok
    rw [List.length_replicate] at odd
    have ne := ((exact _ _ _ (by omega)).mp ok).1
    rw [read_outside,read_outside,value,value] at ne
    by_cases yes : k%2 = 1
    · exact ⟨yes,room,by omega⟩
    · simp [yes] at ne
  · rintro ⟨odd,room,even⟩
    rw [exact _ _ _ (by omega)]
    unfold size at unitStart
    simp only [Fits,read_outside,size,value,odd,if_true]
    rcases show outside h = 1 ∨ outside h = -1 by omega with a|a <;> rw [a] <;>
      cases b <;> refine ⟨by decide,fun c => ?_⟩ <;> cases c <;>
      simp only [via,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false] <;> omega

end Organizing.Ports.Drafts.Feedback.Arrival.OneLook
