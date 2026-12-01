import Becoming.Verification

/-!
# Extending a finite record by a prescribed tail

On the process of all sequences, every finite record can continue with the tail of
any supplied sequence. If eventual agreement preserves a reading, a witness on either
side makes that side dense. With witnesses on both sides, no finite record verifies or
refutes the reading. The extension uses `Sequences.agree_iff`, and the two verdicts
follow from `verifiable_iff_verified` and `not_refutable_of_adheres`.
-/

namespace Becoming.Sequences

universe u

/-- If a reading holds of every sequence that agrees with one supplied sequence from
some step on, every finite record extends to a sequence where the reading holds. -/
theorem dense_of_tail {A : Type u} {P : (Nat → A) → Prop} (m : Nat → A)
    (holds : ∀ {h : Nat} {s : Nat → A}, (∀ t, h ≤ t → m t = s t) → P s) :
    Dense (fun r : Run (process A) => P r.act) :=
  fun r h => ⟨run (fun t => if t < h then r.act t else m t),
    holds (h := h) (fun _ later => (if_neg (Nat.not_lt_of_le later)).symm),
    agree_iff.mpr (fun _ before => (if_pos before).symm)⟩

/-- On all sequences, if eventual agreement preserves a reading and there is
both a sequence inside and one outside, no finite stretch verifies or refutes
the reading. Each prefix can be continued with either example's tail. -/
theorem neither_of_tail {A : Type u} {P : (Nat → A) → Prop} {l m : Nat → A}
    (invariant : ∀ {s t : Nat → A} {h : Nat}, (∀ n, h ≤ n → s n = t n) → P s → P t)
    (inside : P l) (outside : ¬ P m) :
    let K := fun r : Run (process A) => P r.act
    (Dense K ∧ Dense (fun r => ¬ K r)) ∧ (¬ Verifiable K ∧ ¬ Refutable K) := by
  have yes := dense_of_tail (P := P) l (fun same => invariant same inside)
  have no := dense_of_tail (P := fun s => ¬ P s) m (fun {h _} same holds =>
    outside (invariant (h := h) (fun t late => (same t late).symm) holds))
  exact ⟨⟨yes, no⟩, fun ver => (verifiable_iff_verified.mp ver (run l) inside).not_adheres_compl (no _),
    not_refutable_of_adheres (yes (run m)) outside⟩

end Becoming.Sequences
