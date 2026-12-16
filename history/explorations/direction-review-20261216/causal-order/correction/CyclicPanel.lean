import FiveSignals

/-!
# CyclicPanel: A Four-State Online Panel for Once-Delivered Five-Signal Updates

Defines `Panel V` for online state updates driven by `Letter` signals, the idempotence property
`Retries`, and the four-state mod-4 implementation `cyclic : Panel Residue.{u}` showing that four
states suffice when each event's signal is delivered exactly once on occurrence, while `cyclic_cannot_repeat` proves that
`cyclic` is not idempotent under repeated deliveries.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

universe u

variable {V : Type u}

/-- Online state panel with transition `push` (signal then old state) and readout `ask`.
The `pack` map is used only for specification; an implementation updates from a fixed initial
state via `push` and queries via `ask`. -/
structure Panel (V : Type u) where
  pack : Bool → Bool → Bool → Bool → V
  push : Letter.{u} → V → V
  ask : Letter.{u} → V → Bool
  first : ∀ b q s, pack true b q s = push .low (pack false b q s)
  second : ∀ a q s, pack a true q s = push .two (pack a false q s)
  report : ∀ a b s, pack a b true s = push .mixed (pack a b false s)
  review : ∀ a b q, pack a b q true = push .plain (pack a b q false)
  takeA : ∀ q s, ask .low (pack false false q s) = true ↔ ¬(q = true ∧ s ≠ true)
  takeB : ∀ q s, ask .two (pack false false q s) = true ↔ q = true ∧ s ≠ true
  pay : ∀ a b q s, ¬(a = true ∧ b = true) → (b = true → q = true) →
    (ask .root (pack a b q s) = true ↔
      (a = true ∧ q = true ∧ s ≠ true) ∨ (b = true ∧ ¬(q = true ∧ s ≠ true)))

/-- Idempotence of each non-root signal after it has already been recorded. -/
def Retries (P : Panel V) : Prop :=
  (∀ b q s, P.push .low (P.pack true b q s) = P.pack true b q s) ∧
  (∀ a q s, P.push .two (P.pack a true q s) = P.pack a true q s) ∧
  (∀ a b s, P.push .mixed (P.pack a b true s) = P.pack a b true s) ∧
  (∀ a b q, P.push .plain (P.pack a b q true) = P.pack a b q true)

/-- Four-element cyclic state space (integers modulo 4). -/
inductive Residue : Type u where
  | zero | one | two | three

private def add1 : Residue.{u} → Residue.{u}
  | .zero => .one
  | .one => .two
  | .two => .three
  | .three => .zero

private def add2 : Residue.{u} → Residue.{u}
  | .zero => .two
  | .one => .three
  | .two => .zero
  | .three => .one

private def sub1 : Residue.{u} → Residue.{u}
  | .zero => .three
  | .one => .zero
  | .two => .one
  | .three => .two

private def step (flag : Bool) (f : Residue.{u} → Residue.{u}) (r : Residue.{u}) : Residue.{u} :=
  match flag with
  | true => f r
  | false => r

private def cyclicPack (a b q s : Bool) : Residue.{u} :=
  step s sub1 (step q add1 (step b add2 (step a add1 .zero)))

private def cyclicPush : Letter.{u} → Residue.{u} → Residue.{u}
  | .root, r => r
  | .low, r => add1 r
  | .plain, r => sub1 r
  | .two, r => add2 r
  | .mixed, r => add1 r

private def cyclicAsk : Letter.{u} → Residue.{u} → Bool
  | .low, .zero => true
  | .low, .three => true
  | .two, .one => true
  | .root, .two => true
  | _, _ => false

/-- Four-state mod-4 online panel: `pack a b q s` encodes `(a + 2*b + q - s) mod 4`. -/
def cyclic : Panel Residue.{u} where
  pack := cyclicPack
  push := cyclicPush
  ask := cyclicAsk
  first := by
    intro b q s
    cases b <;> cases q <;> cases s <;> rfl
  second := by
    intro a q s
    cases a <;> cases q <;> cases s <;> rfl
  report := by
    intro a b s
    cases a <;> cases b <;> cases s <;> rfl
  review := by
    intro a b q
    cases a <;> cases b <;> cases q <;> rfl
  takeA := by
    intro q s
    cases q <;> cases s <;> decide
  takeB := by
    intro q s
    cases q <;> cases s <;> decide
  pay := by
    intro a b q s
    cases a <;> cases b <;> cases q <;> cases s <;> decide

/-- `cyclic` fails the `Retries` identities: pushing `.low` twice moves `.one` to `.two`. -/
theorem cyclic_cannot_repeat : ¬Retries cyclic.{u} := by
  intro h
  have h1 : (.two : Residue.{u}) = .one := h.1 false false false
  cases h1

end Intrinsic.Repair.Expansion
