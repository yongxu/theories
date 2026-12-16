import JointSimulation

/-!
# SourcePattern: Parameterized Counter-Law for Cross-Signature Necessity Boundaries

This module constructs the parameterized counter-law `PastWitness.law P a d` used to
witness the existence direction of the signature boundary across port signatures. It is a purposefully crafted
counterexample law designed for boundary separation — not a general formation law, and
general structural properties of arbitrary laws cannot be inferred from it.

- `Bit` and `Value` pair two universe-lifted raw bit values (`Sum.inl b`) with bit
  predicates (`Sum.inr T`).
- At `d`, `law P a d` records `Sum.inr (seen g)` directly from whatever raw values
  appear in `g`, without requiring all inputs in `g` to be raw values.
- `raw_relabels` proves that any two raw bit values `Sum.inl b` and `Sum.inl c` are
  individually interchangeable (`Relabels (law P a d) (Sum.inl b) (Sum.inl c)`), via
  reflexivity when `b = c` and via the bit-flipping self-simulation `flipV` when
  `c = flipB b`.
-/

set_option autoImplicit false

namespace Intrinsic.Formation

universe u

namespace PastWitness

/-- Universe-lifted two-element bit type for raw source values. -/
abbrev Bit := ULift.{u} Bool

/-- Value space combining raw bits (`Sum.inl`) and sets of bits (`Sum.inr`). -/
abbrev Value := Sum (Bit.{u}) (Bit.{u} → Prop)

/-- Set of raw bit values appearing directly among the inputs `g`; non-raw inputs
(`Sum.inr`) are ignored as-is. -/
def seen {I : Type u} (g : I → Value.{u}) (b : Bit.{u}) : Prop :=
  ∃ j, g j = Sum.inl b

/-- Parameterized counter-law built specifically for cross-signature boundary separation
(not a model of general laws):
- portless constructors may emit any raw bit `Sum.inl b`;
- constructor `d` collects `Sum.inr (seen g)` directly from `g` without restricting `g`
  to raw values;
- constructor `a` emits `Sum.inr (fun _ => True)` when every bit `b` is covered by some
  input predicate `Sum.inr T` in `g`. -/
def law {S : Type u} (P : S → Type u) (a d : S) : Law P Value.{u} :=
  fun e g v =>
    ((P e → False) ∧ ∃ b, v = Sum.inl b) ∨
    (e = d ∧ v = Sum.inr (seen g)) ∨
    (e = a ∧ (∀ b : Bit.{u}, ∃ i : P e, ∃ T : Bit.{u} → Prop, g i = Sum.inr T ∧ T b)
      ∧ v = Sum.inr (fun _ => True))

/-- Swap the two raw bits. -/
def flipB (b : Bit.{u}) : Bit.{u} :=
  ULift.up (Bool.not b.down)

/-- `flipB` is an involution on `Bit`. -/
theorem flipB_flipB (b : Bit.{u}) : flipB (flipB b) = b := by
  cases b with
  | up x =>
    cases x <;> rfl

/-- Any two bits are either equal or flips of each other. -/
private theorem eq_or_eq_flipB (b c : Bit.{u}) : b = c ∨ c = flipB b := by
  cases b with
  | up x =>
    cases c with
    | up y =>
      cases x with
      | false =>
        cases y with
        | false => exact Or.inl rfl
        | true => exact Or.inr rfl
      | true =>
        cases y with
        | false => exact Or.inr rfl
        | true => exact Or.inl rfl

/-- Action of `flipB` on `Value`, flipping raw bits and pulling back bit predicates. -/
private def flipV : Value.{u} → Value.{u}
  | Sum.inl b => Sum.inl (flipB b)
  | Sum.inr T => Sum.inr (fun b => T (flipB b))

/-- Characterization of when `flipV v` produces a given raw bit `Sum.inl b`. -/
private theorem flipV_eq_inl_iff (v : Value.{u}) (b : Bit.{u}) :
    flipV v = Sum.inl b ↔ v = Sum.inl (flipB b) := by
  cases v with
  | inl x =>
    constructor
    · intro h
      change Sum.inl (flipB x) = Sum.inl b at h
      cases h
      exact congrArg (Sum.inl : Bit.{u} → Value.{u}) (flipB_flipB x).symm
    · intro h
      cases h
      exact congrArg (Sum.inl : Bit.{u} → Value.{u}) (flipB_flipB b)
  | inr T =>
    constructor
    · intro h
      change Sum.inr (fun x => T (flipB x)) = Sum.inl b at h
      cases h
    · intro h
      cases h

/-- The graph of `flipV` is a local self-simulation of `law P a d`. -/
private theorem simulates_flip {S : Type u} (P : S → Type u) (a d : S) :
    Simulates (law P a d) (law P a d) (fun v w => w = flipV v) := by
  intro e f g v hlaw hfg
  refine ⟨flipV v, ?_, rfl⟩
  rcases hlaw with ⟨hempty, b, rfl⟩ | ⟨he, rfl⟩ | ⟨he, hall, rfl⟩
  · exact Or.inl ⟨hempty, flipB b, rfl⟩
  · refine Or.inr (Or.inl ⟨he, ?_⟩)
    show Sum.inr (fun b => seen f (flipB b)) = Sum.inr (seen g)
    refine congrArg (Sum.inr : (Bit.{u} → Prop) → Value.{u}) (funext fun b => propext ?_)
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, (hfg j).trans ((flipV_eq_inl_iff (f j) b).mpr hj)⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (flipV_eq_inl_iff (f j) b).mp ((hfg j).symm.trans hj)⟩
  · refine Or.inr (Or.inr ⟨he, ?_, rfl⟩)
    intro b
    rcases hall (flipB b) with ⟨i, T, hfi, hTb⟩
    exact ⟨i, fun x => T (flipB x), (hfg i).trans (congrArg flipV hfi), hTb⟩

/-- Any two raw bit values are individually relabelable under `law P a d`. -/
theorem raw_relabels {S : Type u} (P : S → Type u) (a d : S) (b c : Bit.{u}) :
    Relabels (law P a d) (Sum.inl b) (Sum.inl c) := by
  cases eq_or_eq_flipB b c with
  | inl h =>
    rw [← h]
    exact relabels_refl (law P a d) (Sum.inl b)
  | inr h =>
    rw [h]
    exact (relabels_iff_simulates (law P a d) (Sum.inl b) (Sum.inl (flipB b))).mpr
      ⟨fun v w => w = flipV v, simulates_flip P a d, rfl⟩

end PastWitness

end Intrinsic.Formation
