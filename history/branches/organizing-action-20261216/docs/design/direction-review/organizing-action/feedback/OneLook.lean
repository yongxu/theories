import Repetition

/-! One private reversal, one reading of the receiver. The sender
may choose ANY signs on either side of the reading. There are no
quiet inputs and the number of remaining pulses is fixed. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.OneLook

def sendWord (h : H) (cross : Bool) (xs : List Bool) :=
  xs.foldl (fun r b => hit r (via cross b)) h

theorem cons (h : H) (c b : Bool) (xs : List Bool) :
    sendWord h c (b::xs) = sendWord (hit h (via c b)) c xs := rfl

theorem unit (h : H) (b : Bool) :
    size (hit h b) = size h + 1 ∨ size h = size (hit h b) + 1 := by
  rw [size,hit_outside,size]
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false] <;> omega

theorem range (h : H) (c : Bool) (xs : List Bool) :
    size h ≤ size (sendWord h c xs) + xs.length ∧
    size (sendWord h c xs)%2 = (size h+xs.length)%2 := by
  induction xs generalizing h with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons b xs ih =>
    have diff := unit h (via c b)
    have a := ih (hit h (via c b))
    rw [cons,List.length_cons]
    omega

theorem reach (h : H) (cross : Bool) (r : Nat) :
    (∃ xs : List Bool, xs.length = r ∧ size (sendWord h cross xs) = 0) ↔
      size h ≤ r ∧ size h%2 = r%2 := by
  constructor
  · rintro ⟨xs,len,endAt⟩
    have exactRange := range h cross xs
    omega
  induction r generalizing h with
  | zero =>
    intro ok
    exact ⟨[],rfl,show size h = 0 by omega⟩
  | succ r ih =>
    intro ok
    let b := decide (outside h < 0)
    let q := hit h b
    have fit : size q ≤ r ∧ size q%2 = r%2 := by
      unfold q b
      unfold size at *
      rw [hit_outside]
      simp only [decide_eq_true_eq]
      split <;> omega
    obtain ⟨xs,len,done⟩ := ih q fit
    refine ⟨via cross b::xs,by rw [List.length_cons,len],?_⟩
    rw [cons,show via cross (via cross b) = b by cases cross <;> cases b <;> rfl]
    exact done

/-- Opposite private lines cancel each other's contribution in
the sum. Thus no common continuation can clear both copies. -/
theorem opposed (h g : H) (xs : List Bool) :
    (outside (sendWord h false xs) + outside (sendWord g true xs)).natAbs =
    (outside h + outside g).natAbs := by
  induction xs generalizing h g with
  | nil => rfl
  | cons b xs ih =>
    rw [cons,cons,ih,hit_outside,hit_outside]
    cases b <;> simp only [via,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_true,if_false] <;> omega

def Possible (h : H) (xs : List Bool) (r : Nat) :=
  ∃ f : Option Bool → List Bool, ∀ c : Bool,
    let g := sendWord h c xs
    (f (port g)).length = r ∧ size (sendWord g c (f (port g))) = 0

def Fits (h : H) (xs : List Bool) (r : Nat) :=
  ∀ c : Bool, size (sendWord h c xs) ≤ r ∧ size (sendWord h c xs)%2 = r%2

/-- For any nonzero initial balance and any fixed prefix, both
separation and enough remaining control are necessary and sufficient. -/
theorem exact (h : H) (xs : List Bool) (r : Nat) (live : size h ≠ 0) :
    Possible h xs r ↔
      port (sendWord h false xs) ≠ port (sendWord h true xs) ∧ Fits h xs r := by
  let u := sendWord h false xs
  let v := sendWord h true xs
  constructor
  · rintro ⟨f,ok⟩
    refine ⟨?_,fun c => (reach _ c r).mp ⟨_,ok c⟩⟩
    intro eq
    have a : size (sendWord u false (f (port u))) = 0 := (ok false).2
    have b : size (sendWord v true (f (port u))) = 0 := by
      rw [show port u = port v from eq]; exact (ok true).2
    have both := opposed u v (f (port u))
    have start : (outside u + outside v).natAbs = (outside h + outside h).natAbs := opposed h h xs
    unfold size at *
    omega
  · rintro ⟨ne,room⟩
    obtain ⟨us,hu⟩ := (reach u false r).mpr (room false)
    obtain ⟨vs,hv⟩ := (reach v true r).mpr (room true)
    refine ⟨fun a => if a = port u then us else vs,?_⟩
    intro c
    cases c
    · simpa only [u,if_pos rfl] using hu
    · simpa only [u,v,if_neg (Ne.symm ne)] using hv

end Organizing.Ports.Drafts.Feedback.Arrival.OneLook
