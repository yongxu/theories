import ReturnPath

/-! Does one trace acquire a relation to a third trace? The update
below is a theorem about traversing the old physical connections. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

/-- Which route is in use after recovery? No program reads a or b. -/
def inheritAt (F : Bank) (n k : Nat) (a b : Bool) :=
  if asymmetric F then via (decide (k%4 ≥ 2)) (if n%2 = 0 then b else a)
  else b

theorem rem (n k : Nat) (x : Bool) :
    decide (burden n k x % 4 = 2) =
      via (decide (k%4 ≥ 2)) (if n%2 = 0 then false else x) := by
  rw [Bool.eq_iff_iff]
  cases x <;> by_cases e : n%2 = 0 <;> simp [burden,swing,via,e] <;>
    repeat' first | omega | split

theorem composition (c d b : Bool) : via c (via d b) = via (via c d) b := by
  cases c <;> cases d <;> cases b <;> rfl

theorem inherits {s : Desk} {u v : H} (ready : Ready s (size u))
    (hu : port u = some true) (hv : port v = some true)
    (short : size v ≤ size u) (F : Bank) (d : Nat) (a : Bool) (m : H) :
    wire (returned F (round d a (wire m) u v s).ear m) =
      inheritAt F (size u) (min d (size u - size v)) a (wire m) := by
  have time := time_needed ready hu hv short d a (wire m)
  rw [wire_return _ _ _ (by rw [time]; exact even_cost ..),time,rem,inheritAt]
  cases asymmetric F
  · rfl
  · simp only [Bool.true_and,if_true,← composition]
    split
    · rfl
    · have e (x y : Bool) : via (via x y) y = x := by cases x <;> cases y <;> rfl
      rw [e]

theorem copy_iff (F : Bank) (n k : Nat) :
    (∀ a b, inheritAt F n k a b = a) ↔
      asymmetric F = true ∧ n%2 = 1 ∧ k%4 < 2 := by
  unfold inheritAt
  cases asymmetric F <;> by_cases e : n%2 = 0 <;> by_cases g : k%4 ≥ 2 <;>
    simp [e,g,via,Bool.forall_bool] <;> omega

/-- For a fixed episode type, can the next unseen pairing settle
without clearing after copying a first contact? -/
theorem can_prepare (F : Bank) (n k : Nat) (odd : n%2 = 1) :
    (∀ a b, burden n 0 (via a (inheritAt F n k a b)) = 0) ↔
      asymmetric F = true ∧ k%4 < 2 := by
  have e (x y : Bool) : burden n 0 (via x y) = 0 ↔ y = x := by
    cases x <;> cases y <;> simp [free,odd,via]
  simp only [e,copy_iff,odd,true_and]

theorem copy (F : Bank) (n : Nat) (turns : asymmetric F = true) (odd : n%2 = 1)
    (a b : Bool) : inheritAt F n 0 a b = a :=
  (copy_iff ..).mpr ⟨turns,odd,by decide⟩ a b

theorem reverse_copy (F : Bank) (n : Nat) (turns : asymmetric F = true) (odd : n%2 = 1)
    (a b : Bool) : inheritAt F n 2 a b = !a := by
  simp [inheritAt,turns,odd,via]

theorem ordinary (n : Nat) (odd : n%2 = 1) (a b : Bool) :
    burden n 0 (via a b) = if a = b then 0 else 2 := by
  cases a <;> cases b <;> simp [burden,swing,via,odd]

theorem maintained (n : Nat) (odd : n%2 = 1) (a b : Bool) :
    burden n 2 (via a b) = if a = b then 2 else 0 := by
  cases a <;> cases b <;> simp [burden,swing,via,odd]

end Organizing.Ports.Drafts.Feedback
