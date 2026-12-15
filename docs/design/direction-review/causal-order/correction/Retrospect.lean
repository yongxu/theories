import Transmitted

/-!
# Retrospect: Step-by-Step Idempotent Observation Along a Delivery

Connects the anonymous cumulative output transcript (`Delivery.transcript`) to the generic
idempotent-read separation criterion (`Receipt.detect_iff`):
- `Tells` models an observer with arbitrary internal state `L`, no external clock or timestamp, and
  an idempotent update `step` that reads the cumulative output archive `archive B out _` at every
  step from the pre-branch state `y` to the end of each branch (`y → i → w → j → l` vs
  `y → z → u'`).
- `Delivery.retrospect` shows that although the final archives at `l` and `u'` coincide under
  `out (.inr second) = out (.inr first)` and `out (job T) = out (.inr first)`, such a step-by-step
  observer separates the two histories if and only if `out (.inr report)`, `out (.inr first)`, and
  `out (.inr review)` are pairwise distinct.
- `Delivery.may_miss` shows that if each branch's first post-branch observation may independently
  see either the pre-branch snapshot `r y` or the true intermediate snapshot (`r i` / `r z`), while
  all subsequent steps read the true archive, then no single idempotent `step` and initial state `s`
  can separate the two histories across all choices: missing that single distinguishing intermediate
  snapshot collapses both branches to repeated idempotent reads of the same final set `F`.
- Scope limit: this characterizes exact step-by-step full-archive observation without external
  timestamps; it does not extend to arbitrary physical delays or observers with external clocks.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T W : Type u} {B : Background T} {gate : Cut B.grow → Node (Plus T) → Prop}
  {x y h z i w u' j l : Cut B.grow}

/-- Existence of an idempotent-read observer (with no external clock) that reads `archive B out _`
at every step from the pre-branch state `y` to the end of each branch (`y → i → w → j → l` vs
`y → z → u'`) and ends in distinct internal states. -/
def Tells (B : Background T) (out : Node (Plus T) → W) (y i w j l z u' : Cut B.grow) : Prop :=
  let r := archive B out
  ∃ (L : Type u) (step : L → (W → Prop) → L) (s : L),
    (∀ p U, step (step p U) U = step p U) ∧
      step (step (step (step (step s (r y)) (r i)) (r w)) (r j)) (r l) ≠
      step (step (step s (r y)) (r z)) (r u')

/-- Under `out (.inr second) = out (.inr first)` and `out (job T) = out (.inr first)`, the final
anonymous archives at `l` and `u'` are equal, yet a step-by-step idempotent-read observer from `y`
separates the two branches iff `report`, `first`, and `review` emit pairwise distinct values. -/
theorem Delivery.retrospect (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    {out : Node (Plus T) → W}
    (same : out (.inr second) = out (.inr first)) (next : out (job T) = out (.inr first)) :
    archive B out l = archive B out u' ∧
    (Tells B out y i w j l z u' ↔
      out (.inr report) ≠ out (.inr first) ∧ out (.inr report) ≠ out (.inr review) ∧
        out (.inr first) ≠ out (.inr review)) := by
  let Y : W → Prop := fun m => out (.inr report) = m
  let A : W := out (.inr first)
  let S : W := out (.inr review)
  let F : W → Prop := Receipt.add (Receipt.add Y A) S
  have htr : archive B out y = Y ∧ archive B out i = Receipt.add Y A ∧
      archive B out z = Receipt.add Y S ∧ archive B out w = F ∧
      archive B out j = F ∧ archive B out l = F ∧ archive B out u' = F :=
    t.transcript trim same next
  rcases htr with ⟨hy, hi, hz, hw, hj, hl, hu'⟩
  have hdet : Tells B out y i w j l z u' ↔
      Receipt.Detect Y (Receipt.add Y A) (Receipt.add Y S) F := by
    constructor
    · rintro ⟨L, step, s, hidem, hne⟩
      refine ⟨L, step, s, hidem, ?_⟩
      change step (step (step (step (step s (archive B out y)) (archive B out i))
          (archive B out w)) (archive B out j)) (archive B out l) ≠
        step (step (step s (archive B out y)) (archive B out z)) (archive B out u') at hne
      rw [hy, hi, hw, hj, hl, hz, hu'] at hne
      have hf := hidem (step (step s Y) (Receipt.add Y A)) F
      rw [hf, hf] at hne
      exact hne
    · rintro ⟨L, step, s, hidem, hne⟩
      refine ⟨L, step, s, hidem, ?_⟩
      change step (step (step (step (step s (archive B out y)) (archive B out i))
          (archive B out w)) (archive B out j)) (archive B out l) ≠
        step (step (step s (archive B out y)) (archive B out z)) (archive B out u')
      rw [hy, hi, hw, hj, hl, hz, hu']
      have hf := hidem (step (step s Y) (Receipt.add Y A)) F
      rw [hf, hf]
      exact hne
  exact ⟨hl.trans hu'.symm, hdet.trans (Receipt.detect_iff Y A S)⟩

/-- If the first post-branch observation on each branch may independently see either the pre-branch
snapshot `r y` or the true intermediate snapshot (`r i` / `r z`), while all subsequent steps read
the true archive, no single idempotent `step` and initial state `s` can distinguish the two
histories across all choices. This captures the loss of separation when the single intermediate
distinguishing snapshot is missed, without extending to arbitrary physical delays. -/
theorem Delivery.may_miss (t : Delivery B gate x y h z i w u' j l) (trim : Anchored B)
    {out : Node (Plus T) → W}
    (same : out (.inr second) = out (.inr first)) (next : out (job T) = out (.inr first)) :
    let r := archive B out
    ¬ ∃ (L : Type u) (step : L → (W → Prop) → L) (s : L),
        (∀ p U, step (step p U) U = step p U) ∧
        ∀ U V, (U = r y ∨ U = r i) → (V = r y ∨ V = r z) →
          step (step (step (step (step s (r y)) U) (r w)) (r j)) (r l) ≠
          step (step (step s (r y)) V) (r u') := by
  intro r
  rintro ⟨_, step, s, hidem, hsep⟩
  let Y : W → Prop := fun m => out (.inr report) = m
  let A : W := out (.inr first)
  let S : W := out (.inr review)
  let F : W → Prop := Receipt.add (Receipt.add Y A) S
  have htr : archive B out y = Y ∧ archive B out i = Receipt.add Y A ∧
      archive B out z = Receipt.add Y S ∧ archive B out w = F ∧
      archive B out j = F ∧ archive B out l = F ∧ archive B out u' = F :=
    t.transcript trim same next
  rcases htr with ⟨_, _, _, hw, hj, hl, hu'⟩
  apply hsep (r y) (r y) (Or.inl rfl) (Or.inl rfl)
  change step (step (step (step (step s (archive B out y)) (archive B out y))
      (archive B out w)) (archive B out j)) (archive B out l) =
    step (step (step s (archive B out y)) (archive B out y)) (archive B out u')
  rw [hw, hj, hl, hu']
  have hf := hidem (step (step s (archive B out y)) (archive B out y)) F
  rw [hf, hf]

end Intrinsic.Repair.Expansion
