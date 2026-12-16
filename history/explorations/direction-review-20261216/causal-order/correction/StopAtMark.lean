import ProgramService

/-!
# StopAtMark: One-Bit Sufficiency for Marked Common Completion

Constructive sufficiency converse to `finite_memory_fits`: whenever `OneFits c P` holds (a single
marked completion index `k₀` satisfies `P n k₀` for all `n`), a one-bit controller (`Bool` memory,
no global clock) serves `task P` under wire `c`:
- If `k₀ = 0`, the constant `true` controller closes immediately at `k = 0`.
- If `k₀ = j + 1`, `Mark c (j + 1)` supplies a message `m` first delivered at step `j`
  (`NewAt c j m`); starting at `false`, flipping to `true` upon receiving `m` and staying `true`
  thereafter closes at `k = j + 1` for every `n`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System

/-- One-bit latch that flips to `true` upon receiving `m` and leaves its state unchanged otherwise. -/
private def trigger (m a : Msg) (v : Bool) : Bool :=
  if m = a then true else v

private theorem trigger_self (m : Msg) (v : Bool) : trigger m m v = true :=
  if_pos rfl

private theorem trigger_ne {m a : Msg} (h : m ≠ a) (v : Bool) : trigger m a v = v :=
  if_neg h

private theorem trigger_true (m a : Msg) : trigger m a true = true :=
  if h : m = a then if_pos h else if_neg h

/-- A single marked common completion index is sufficient for a one-bit controller to serve
`task P` under wire `c`. -/
theorem one_bit {c : Wire} {P : Nat → Nat → Prop} (h : OneFits c P) :
    ∃ (f : Msg → Bool → Bool) (v : Bool), Works c P f v id := by
  rcases h with ⟨k₀, hmark, hall⟩
  cases k₀ with
  | zero =>
    let p : Program c P (fun _ _ => true) true id :=
      { loading := fun _ v => v = true
        live := fun _ k v => k = 0 ∧ v = true
        rank := fun _ _ => (0, 0)
        startOK := rfl
        growOK := fun _ _ _ => rfl
        again := fun _ _ _ => rfl
        engage := fun _ _ hv => ⟨rfl, hv⟩
        echo := fun _ _ _ _ hlive _ => ⟨⟨hlive.1, rfl⟩, rfl⟩
        stop := fun n _ _ hlive _ => by
          rw [hlive.1]
          exact hall n
        work := fun _ _ _ hlive hsel => by
          cases hlive.2.symm.trans hsel }
    exact ⟨fun _ _ => true, true, p.works⟩
  | succ j =>
    rcases hmark with ⟨m, hnew⟩
    have hne_heard : ∀ {k : Nat} {a : Msg}, k ≤ j → Heard c k a → m ≠ a := by
      intro k a hle hheard hEq
      rw [← hEq] at hheard
      exact hnew.2 (Heard.mono hheard hle)
    have hne_load : m ≠ .load := hne_heard (Nat.zero_le j) (Or.inl rfl)
    let p : Program c P (trigger m) false id :=
      { loading := fun _ v => v = false
        live := fun _ k v => k ≤ j + 1 ∧ (v = true ↔ k = j + 1)
        rank := fun k _ => (0, j + 1 - k)
        startOK := trigger_ne hne_load false
        growOK := fun _ _ hv => by
          rw [hv]
          exact trigger_ne hne_load false
        again := fun _ _ hv => by
          rw [hv]
          exact trigger_ne hne_load false
        engage := fun _ _ hv =>
          ⟨Nat.zero_le (j + 1),
           ⟨fun hvt => (by cases hv.symm.trans hvt),
            fun h0 => by cases h0⟩⟩
        echo := fun _ k v a hlive hheard => by
          refine ⟨?_, rfl⟩
          by_cases hkj : k = j + 1
          · have hv : v = true := hlive.2.mpr hkj
            have hmem : trigger m a v = true := by
              rw [hv]
              exact trigger_true m a
            exact ⟨hlive.1, ⟨fun _ => hkj, fun _ => hmem⟩⟩
          · have hkle : k ≤ j := by omega
            have hne : m ≠ a := hne_heard hkle hheard
            rw [trigger_ne hne v]
            exact hlive
        stop := fun n _ _ hlive hsel => by
          rw [hlive.2.mp hsel]
          exact hall n
        work := fun _ k v hlive hsel => by
          have hkne : k ≠ j + 1 := by
            intro hEq
            cases (hlive.2.mpr hEq).symm.trans hsel
          have hkle : k ≤ j := by omega
          refine ⟨⟨Nat.succ_le_succ hkle, ?_⟩, Prod.Lex.right 0 (by omega)⟩
          by_cases hkj : k = j
          · have hck : c k = some m := by
              rw [hkj]
              exact hnew.1
            have hmem : nextMemory (trigger m) (c k) v = true := by
              rw [hck]
              exact trigger_self m v
            exact ⟨fun _ => congrArg Nat.succ hkj, fun _ => hmem⟩
          · have hklt : k < j := by omega
            have hk1ne : k + 1 ≠ j + 1 := by omega
            have hmem : nextMemory (trigger m) (c k) v = false := by
              cases hck : c k with
              | none => exact hsel
              | some a =>
                have hne : m ≠ a := by
                  intro hEq
                  rw [← hEq] at hck
                  exact hnew.2 (Or.inr ⟨k, hklt, hck⟩)
                exact (trigger_ne hne v).trans hsel
            exact ⟨fun hvt => (by cases hmem.symm.trans hvt),
                   fun hEq => False.elim (hk1ne hEq)⟩ }
    exact ⟨trigger m, false, p.works⟩

end Intrinsic.Repair.Receipt.Settlement
