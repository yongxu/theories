import Becoming.Prelude
import Becoming.CoreHelpers

/-!
# Pinwheel `(2, 3)` Modular Phase-Packing Arithmetic (`Becoming.PinwheelTwoThree`)

Relocated from `Becoming.Kernel.FiniteCounting` (`WithinWindow`, `no_two_three_collision`,
`coprime_phase_hits_overlap`, `add_six_mod_*`, `mul_six_add_mod_*`,
`coprime_phase_hits_overlap_from`, `no_disjoint_periodic_two_three`) so `Kernel.FiniteCounting`
houses pure domain-neutral pigeonhole, deadline, and finite-cycle theorems.
-/

namespace Becoming.PinwheelTwoThree

open Becoming

universe u

/-- A single-slot schedule `s : Nat → X` hits `x` within every window of `a` consecutive steps. -/
def WithinWindow {X : Type u} (s : Nat → X) (x : X) (a : Nat) : Prop :=
  ∀ T, ∃ j, j < a ∧ s (T + j) = x

/-- **Pinwheel `(2, 3, M)` Obstruction (`no_two_three_collision`, Atom `B9`):**
No single-slot schedule reads three distinct targets `x, y, z` within every `2`, `3`, and `M`
steps, regardless of how large `M` is. -/
theorem no_two_three_collision {X : Type u} {s : Nat → X} {x y z : X}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (M : Nat) :
    ¬ (WithinWindow s x 2 ∧ WithinWindow s y 3 ∧ WithinWindow s z M) :=
  fun ⟨hTwo, hThree, hMany⟩ =>
    match hMany 1 with
    | ⟨j, _, hThird⟩ =>
      have hMid : s (j + 1) = z := (Nat.add_comm 1 j) ▸ hThird
      have hBefore : s j = x := match hTwo j with
        | ⟨0, _, hRead⟩ => hRead
        | ⟨1, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨_ + 2, hlt, _⟩ =>
          absurd hlt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
      have hAfter : s (j + 2) = x := match hTwo (j + 1) with
        | ⟨0, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨1, _, hRead⟩ => hRead
        | ⟨_ + 2, hlt, _⟩ =>
          absurd hlt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
      match hThree j with
      | ⟨0, _, hRead⟩ => hxy (hBefore.symm.trans hRead)
      | ⟨1, _, hRead⟩ => hzy (hMid.symm.trans hRead)
      | ⟨2, _, hRead⟩ => hxy (hAfter.symm.trans hRead)
      | ⟨_ + 3, hlt, _⟩ =>
        absurd hlt (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)

/-- **Modular Phase-Packing Collision (`coprime_phase_hits_overlap`):**
For any phase offsets `r₂ < 2` and `r₃ < 3`, periods `2` and `3` necessarily collide at some
step `t < 6` (`t % 2 = r₂ ∧ t % 3 = r₃`). -/
theorem coprime_phase_hits_overlap :
    ∀ {r₂ r₃ : Nat}, r₂ < 2 → r₃ < 3 → ∃ t, t < 6 ∧ t % 2 = r₂ ∧ t % 3 = r₃
  | 0, 0, _, _ => ⟨0, Nat.succ_pos 5, rfl, rfl⟩
  | 1, 1, _, _ => ⟨1, Nat.succ_lt_succ (Nat.succ_pos 4), rfl, rfl⟩
  | 0, 2, _, _ => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 3)), rfl, rfl⟩
  | 1, 0, _, _ => ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 2))), rfl, rfl⟩
  | 0, 1, _, _ => ⟨4, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 1)))), rfl, rfl⟩
  | 1, 2, _, _ => ⟨5, Nat.lt_succ_self 5, rfl, rfl⟩
  | _ + 2, _, h₂, _ => absurd h₂ (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)
  | _, _ + 3, _, h₃ => absurd h₃ (Nat.not_lt_zero _ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ ∘ Nat.lt_of_succ_lt_succ)

/-- Adding `6` preserves residues modulo `2`. -/
theorem add_six_mod_two (m : Nat) : (m + 6) % 2 = m % 2 := by
  have h2 : 0 < 2 := Nat.succ_pos 1
  have hStep : m + 6 = ((m + 2) + 2) + 2 := rfl
  rw [hStep, CoreHelpers.mod_add_self 2 h2, CoreHelpers.mod_add_self 2 h2, CoreHelpers.mod_add_self 2 h2]

/-- Adding `6` preserves residues modulo `3`. -/
theorem add_six_mod_three (m : Nat) : (m + 6) % 3 = m % 3 := by
  have h3 : 0 < 3 := Nat.succ_pos 2
  have hStep : m + 6 = (m + 3) + 3 := rfl
  rw [hStep, CoreHelpers.mod_add_self 3 h3, CoreHelpers.mod_add_self 3 h3]

/-- Adding any multiple `q * 6` preserves residues modulo `2`. -/
theorem mul_six_add_mod_two (m : Nat) : ∀ q : Nat, (q * 6 + m) % 2 = m % 2
  | 0 => (congrArg (· % 2) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m)))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 2) hEq).trans ((add_six_mod_two (q * 6 + m)).trans (mul_six_add_mod_two m q))

/-- Adding any multiple `q * 6` preserves residues modulo `3`. -/
theorem mul_six_add_mod_three (m : Nat) : ∀ q : Nat, (q * 6 + m) % 3 = m % 3
  | 0 => (congrArg (· % 3) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m)))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 3) hEq).trans ((add_six_mod_three (q * 6 + m)).trans (mul_six_add_mod_three m q))

/-- **Windowed Modular Phase Collision (`coprime_phase_hits_overlap_from`):**
Starting from any time `T : Nat`, periods `2` and `3` at any phases `(r₂ < 2, r₃ < 3)` collide
within `[T, T + 6)`. -/
theorem coprime_phase_hits_overlap_from (T : Nat) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ j, j < 6 ∧ (T + j) % 2 = r₂ ∧ (T + j) % 3 = r₃ :=
  match coprime_phase_hits_overlap h₂ h₃ with
  | ⟨t, ht6, ht2, ht3⟩ =>
    have hDecomp := CoreHelpers.div_mod_decomp (y := 6) (Nat.succ_pos 5) T
    have hT : T = (T / 6) * 6 + T % 6 := hDecomp.1
    have hr6 : T % 6 < 6 := hDecomp.2
    match Nat.le_total (T % 6) t with
    | .inl hle =>
      have hEq : T + (t - T % 6) = (T / 6) * 6 + t :=
        ((congrArg (· + (t - T % 6)) hT).trans (Nat.add_assoc ((T / 6) * 6) (T % 6) (t - T % 6))).trans
          (congrArg ((T / 6) * 6 + ·) (add_sub_of_le hle))
      ⟨t - T % 6,
       Nat.lt_of_le_of_lt (Nat.sub_le t (T % 6)) ht6,
       (congrArg (· % 2) hEq).trans ((mul_six_add_mod_two t (T / 6)).trans ht2),
       (congrArg (· % 3) hEq).trans ((mul_six_add_mod_three t (T / 6)).trans ht3)⟩
    | .inr hge =>
      have hrLe : T % 6 ≤ t + 6 := Nat.le_trans (Nat.le_of_lt hr6) (Nat.le_add_left 6 t)
      have hEq : T + ((t + 6) - T % 6) = ((T / 6) + 1) * 6 + t :=
        calc T + ((t + 6) - T % 6)
            = ((T / 6) * 6 + T % 6) + ((t + 6) - T % 6) := congrArg (· + ((t + 6) - T % 6)) hT
          _ = (T / 6) * 6 + (T % 6 + ((t + 6) - T % 6)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + (t + 6) := congrArg ((T / 6) * 6 + ·) (add_sub_of_le hrLe)
          _ = ((T / 6) * 6 + 6) + t := (Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm ((T / 6) * 6) t 6)
          _ = ((T / 6) + 1) * 6 + t := congrArg (· + t) (Nat.succ_mul (T / 6) 6).symm
      match Nat.eq_or_lt_of_le hge with
      | .inl hEqRt =>
        have hT0 : T + 0 = (T / 6) * 6 + t :=
          (Nat.add_zero T).trans (hT.trans (congrArg ((T / 6) * 6 + ·) hEqRt.symm))
        ⟨0, Nat.succ_pos 5,
         (congrArg (· % 2) hT0).trans ((mul_six_add_mod_two t (T / 6)).trans ht2),
         (congrArg (· % 3) hT0).trans ((mul_six_add_mod_three t (T / 6)).trans ht3)⟩
      | .inr hlt =>
        have hSubLt : (t + 6) - T % 6 < 6 :=
          CoreHelpers.sub_lt_of_lt_add (H := t + 1) hlt (Nat.le_trans (Nat.le_of_lt hr6) (Nat.le_add_left 6 t))
            (Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_comm t 6))
              (Nat.lt_of_lt_of_le (Nat.lt_succ_self (6 + t))
                (Nat.le_of_eq ((Nat.add_comm (6 + t) 1).trans
                  ((Nat.add_assoc 1 6 t).symm.trans
                    ((congrArg (· + t) (Nat.add_comm 1 6)).trans
                      ((Nat.add_assoc 6 1 t).trans
                        ((congrArg (6 + ·) (Nat.add_comm 1 t)).trans
                          (Nat.add_comm 6 (t + 1))))))))))
        ⟨(t + 6) - T % 6, hSubLt,
         (congrArg (· % 2) hEq).trans ((mul_six_add_mod_two t ((T / 6) + 1)).trans ht2),
         (congrArg (· % 3) hEq).trans ((mul_six_add_mod_three t ((T / 6) + 1)).trans ht3)⟩

/-- No single-slot schedule simultaneously executes periodic `2`-cadence and `3`-cadence tasks for
distinct targets `x ≠ y`. -/
theorem no_disjoint_periodic_two_three {X : Type u} {s : Nat → X} {x y : X}
    (hxy : x ≠ y) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ¬ ((∀ t, t % 2 = r₂ → s t = x) ∧ (∀ t, t % 3 = r₃ → s t = y)) :=
  fun ⟨hP2, hP3⟩ =>
    match coprime_phase_hits_overlap h₂ h₃ with
    | ⟨t, _, ht2, ht3⟩ => hxy ((hP2 t ht2).symm.trans (hP3 t ht3))

end Becoming.PinwheelTwoThree
