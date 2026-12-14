import ThreeNames

/-! If neither local record distinguishes the pulse alone, a single
unit step can be placed at any background. An odd hidden change then
forces a closed odd walk of recombinations, and conversely. -/
set_option autoImplicit false
namespace JointDecision.Reports

variable {V M : Type} [AddCommGroup V] [AddCommGroup M]
  {f : Maps V M} {v w : V}

def edge (f : Maps V M) := ∃ v w, cross f v w 1

theorem atEvery (h : linear f) (e : edge f) (v : V) : ∃ w, cross f v w 1 := by
  obtain ⟨i,j,p⟩ := e
  exact ⟨_,by simpa only [sub_add_cancel,zero_add] using
    (cross.refl f (v-i)).add h p⟩

theorem other {a b c : Bool} (ne : a ≠ b) : a = c ↔ b ≠ c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem alternating (h : linear f) (e : edge f) {n : V → Bool} (ok : colors f n)
    (k : Nat) (v w : V) (p : cross f v w (k+1 : ℤ)) :
    (n v = n w ↔ (k+1) % 2 = 0) := by
  induction k generalizing v with
  | zero =>
    have ne := ok v w (by simpa using p)
    simp [ne]
  | succ k ih =>
    obtain ⟨u,one⟩ := atEvery h e v
    have next : cross f u w (k+1 : ℤ) := by
      have q := (one.back h).follow h p
      rwa [show -1 + ((k.succ : ℤ) + 1) = (k : ℤ)+1 by omega] at q
    rw [other (ok v u one),ne_eq,ih u next]
    omega

def noOdd (f : Maps V M) := ∀ x, hidden f x → x % 2 = 0

theorem necessary (h : linear f) (e : edge f)
    (ok : coordinated (read f) yes Bool) : noOdd f := by
  obtain ⟨n,good⟩ := canName.mp ok
  have positive (x : ℤ) (pos : 0 < x) (p : hidden f x) : x % 2 = 0 := by
    obtain ⟨v,loop⟩ := p
    have even := (alternating h e good (x.toNat-1) v v
      (by rwa [show ((↑(x.toNat-1) : ℤ)+1) = x by omega])).mp rfl
    omega
  rintro x ⟨v,loop⟩
  by_cases a : 0 < x
  · exact positive x a ⟨v,loop⟩
  by_cases b : x = 0
  · omega
  have := positive (-x) (by omega) ⟨v,loop.back h⟩
  omega

theorem twoEnough (h : linear f) :
    single (read f) yes Bool ↔ ¬ edge f ∨ noOdd f := by
  constructor
  · intro ok
    by_cases e : edge f
    · exact .inr (necessary h e (singleCan ok))
    · exact .inl e
  · rintro (off|even)
    · exact sendOne (name := fun _ => false) (fun v w p _ => off ⟨v,w,p⟩) (fun _ _ _ _ => rfl)
    · apply sendOne (name := fun v => parity (pos f v))
      · intro v w p eq
        have := even _ (positions h p).2.2
        have := opposite eq
        omega
      · exact fun _ _ _ eq => congrArg parity (noChange h (h.share eq))

theorem exactTwo (h : linear f) :
    coordinated (read f) yes Bool ↔ ¬ edge f ∨ noOdd f := by
  refine ⟨fun ok => ?_,fun can => singleCan ((twoEnough h).mpr can)⟩
  by_cases e : edge f
  · exact .inr (necessary h e ok)
  · exact .inl e

end JointDecision.Reports
