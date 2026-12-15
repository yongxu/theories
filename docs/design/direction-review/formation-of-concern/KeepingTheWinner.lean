import WhatPricesCannotShow

/- The archive always takes the first maximum, or the last in the
   sensitivity check. Keeping the old top and lowering some other
   scores cannot change the selected representative of a tie. -/
set_option autoImplicit false
namespace Concern.Account.Episode
variable {X : Type} {f g : X → Int} {rev : Bool} {a : X} {xs : List X}

theorem finalStep (rev : Bool) (f : X → Int) (a : X) (xs : List X) (b : X) :
    choose rev f a (xs ++ [b]) =
      if f (choose rev f a xs) < f b ∨ (rev ∧ f (choose rev f a xs) = f b)
      then b else choose rev f a xs := by
  simp [choose]

private theorem fromEnd {motive : List X → Prop} (xs : List X)
    (empty : motive []) (snoc : ∀ ys b, motive ys → motive (ys ++ [b])) :
    motive xs := by
  have revAux (ys : List X) : motive ys.reverse := by
    induction ys with
    | nil => exact empty
    | cons z ys ih => rw [List.reverse_cons]; exact snoc _ z ih
  simpa using revAux xs.reverse

theorem preserveChoice (lower : ∀ y ∈ a::xs, g y ≤ f y)
    (kept : g (choose rev f a xs) = f (choose rev f a xs)) :
    choose rev g a xs = choose rev f a xs := by
  induction xs using fromEnd with
  | empty => rfl
  | snoc xs b ih =>
    have small : ∀ y ∈ a::xs, g y ≤ f y := by
      intro y hy
      exact lower _ (by simp at hy ⊢; grind)
    have old := (maximizes rev g a xs).1
    have oldLe := Int.le_trans (small _ old) ((maximizes rev f a xs).2 _ old)
    have lastLe := lower b (by simp)
    rw [finalStep] at kept
    rw [finalStep,finalStep]
    by_cases h : f (choose rev f a xs) < f b ∨ (rev ∧ f (choose rev f a xs) = f b)
    · rw [if_pos h] at kept ⊢
      rw [if_pos]
      cases rev <;> simp at h ⊢ <;> omega
    · rw [if_neg h] at kept ⊢
      rw [ih small kept,if_neg]
      cases rev <;> simp at h ⊢ <;> omega

/-- Different numbers, same set of best elements, same tie order.
    Normalize both maxima to zero, lower both tables to their
    pointwise minimum, and preserve each original choice. -/
theorem sameChoice (rev : Bool)
    (top : ∀ y ∈ a::xs, best f (· ∈ a::xs) y ↔ best g (· ∈ a::xs) y) :
    choose rev f a xs = choose rev g a xs := by
  let first := choose rev f a xs
  let other := choose rev g a xs
  have ⟨fa,fx⟩ := maximizes rev f a xs
  have ⟨gb,gy⟩ := maximizes rev g a xs
  have eqG : g first = g other := Int.le_antisymm (gy _ fa) ((top _ fa).mp fx _ gb)
  have eqF : f other = f first := Int.le_antisymm (fx _ gb) ((top _ gb).mpr gy _ fa)
  let meet := fun y => min (f y - f first) (g y - g other)
  have one : choose rev (fun y => meet y + f first) a xs = first := by
    apply preserveChoice (f := f)
    · intro y _
      change meet y + f first ≤ f y
      have : meet y ≤ f y - f first := Int.min_le_left _ _
      omega
    · change meet first + f first = f first
      simp [meet,eqG]
  have two : choose rev (fun y => meet y + g other) a xs = other := by
    apply preserveChoice (f := g)
    · intro y _
      change meet y + g other ≤ g y
      have : meet y ≤ g y - g other := Int.min_le_right _ _
      omega
    · change meet other + g other = g other
      simp [meet,eqF]
  have shift (k : Int) : choose rev (fun y => meet y + k) a xs = choose rev meet a xs := by
    simp [choose]
  rw [shift] at one two
  exact one.symm.trans two

#print axioms preserveChoice
#print axioms sameChoice
end Concern.Account.Episode
