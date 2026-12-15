import EffectiveRepair

/-!
# WireCount: Local Direct-Port Multiplicity Sensor for the Grown Expansion

Adds a purely local, name-free physical port-count predicate `Multiple` and readout `wireFlag`
that checks whether an event carries `.low` and receives at least two distinct direct causal
inputs (distinct physical input ports, not message multiplicity):
- `Multiple H e`: `e` has at least two distinct immediate causal predecessors in `H`.
- `wireFlag H v e`: classical specification returning `true` iff `v e = .low ∧ Multiple H e`.
- `Background.multiple_job`: `job T` has at least two distinct direct inputs (`fixup T` and a
  strict predecessor of `B.d`).
- `Background.single_first`: `first` has only one direct input (`B.grow.p`), so `¬ Multiple`.
- `Background.flag`: under any `update5` assignment, `wireFlag` distinguishes `job T` (`true`)
  from `first` (`false`) and `second` (`false`).
- `flagBit` and `flagBit_eq`: operational bit-level readout matching `wireFlag` under the hardware
  assumption that `ports = true ↔ Multiple H e` (real physical port distinction).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint
open Classical

universe u

variable {T : Type u}

/-- Local physical port multiplicity: `e` has at least two distinct direct causal inputs. -/
def Multiple {S E : Type u} {D : System S} (H : Presentation D E) (e : E) : Prop :=
  ∃ i j, (immediate H).input i e ∧ (immediate H).input j e ∧ i ≠ j

/-- Classical specification of the local `.low`-plus-multiple-ports flag. -/
noncomputable def wireFlag {S E : Type u} {D : System S} (H : Presentation D E)
    (v : E → Letter.{u}) (e : E) : Bool :=
  decide (v e = .low ∧ Multiple H e)

/-- `job T` has at least two distinct direct causal inputs: `fixup T` and a strict predecessor of
`B.d`, both immediately covered because `height B.grow.model (job T) = 1`. -/
theorem Background.multiple_job (B : Background T) :
    Multiple B.grow.model (job T) := by
  have hfix : B.grow.model.net.prec (fixup T) (job T) := B.reserve.cost
  rcases B.hasD with ⟨d0, hd0⟩
  have hd : B.grow.model.net.prec (.inl (.inl d0)) (job T) :=
    (B.job_prior (.inl (.inl d0))).mpr (Or.inr ⟨d0, rfl, hd0⟩)
  have himm : ∀ a, B.grow.model.net.prec a (job T) →
      (immediate B.grow.model).input a (job T) := by
    intro a ha
    refine ⟨ha, fun f haf hfj => ?_⟩
    have h0f : 0 < height B.grow.model f :=
      Nat.lt_of_le_of_lt (Nat.zero_le _) (height_lt haf)
    have hf1 : height B.grow.model f < 1 := by
      have hlt := height_lt hfj
      rw [B.job_short] at hlt
      exact hlt
    exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le h0f (Nat.le_of_lt_succ hf1))
  refine ⟨fixup T, .inl (.inl d0), himm _ hfix, himm _ hd, ?_⟩
  intro heq
  injection heq with h
  cases h

/-- `first` has `B.grow.p` as its unique direct causal input in `B.grow.model`. -/
theorem Background.single_first (B : Background T) :
    ¬ Multiple B.grow.model (.inr first) := by
  have honly : ∀ e, (immediate B.grow.model).input e (.inr first) → e = .inl B.grow.p := by
    intro e he
    cases e with
    | inr t => exact False.elim (B.grow.no_output t (.inr first) he)
    | inl i =>
      rcases (B.grow.parent_iff i first).mp he with rfl | ⟨hbad, _⟩ | ⟨hbad, _⟩
      · rfl
      · rcases hbad with h | h <;> cases h
      · rcases hbad with h | h <;> cases h
  rintro ⟨i, j, hi, hj, hne⟩
  exact hne ((honly i hi).trans (honly j hj).symm)

/-- Under any `update5` signal assignment, `wireFlag` returns `true` at `job T` and `false` at
both `first` and `second`. -/
theorem Background.flag (B : Background T) {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    wireFlag B.grow.model v (job T) = true ∧
      wireFlag B.grow.model v (.inr first) = false ∧
      wireFlag B.grow.model v (.inr second) = false := by
  rcases B.codes hv with ⟨_, hjob, _⟩
  rcases B.grow.five hv with ⟨_, hsecond, _, _⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold wireFlag
    exact decide_eq_true ⟨hjob, B.multiple_job⟩
  · unfold wireFlag
    exact decide_eq_false (fun h => B.single_first h.2)
  · unfold wireFlag
    exact decide_eq_false (fun h => by
      have hc := hsecond.symm.trans h.1
      cases hc)

/-- Operational readout combining the local signal letter with a hardware-provided physical
multi-port bit (assumes hardware distinguishes distinct direct input ports). -/
def flagBit (value : Letter.{u}) (ports : Bool) : Bool :=
  match value with
  | .low => ports
  | _ => false

/-- `flagBit` agrees with `wireFlag` whenever the hardware bit `ports` faithfully reports
`Multiple H e`. -/
theorem flagBit_eq {S E : Type u} {D : System S} (H : Presentation D E)
    (v : E → Letter.{u}) (e : E) (ports : Bool)
    (h : ports = true ↔ Multiple H e) :
    flagBit (v e) ports = wireFlag H v e := by
  unfold flagBit wireFlag
  cases v e with
  | low =>
    cases ports with
    | true => exact (decide_eq_true ⟨rfl, h.mp rfl⟩).symm
    | false =>
      exact (decide_eq_false fun hm => by
        have ht : false = true := h.mpr hm.2
        cases ht).symm
  | root =>
    exact (decide_eq_false fun hm => by cases hm.1).symm
  | plain =>
    exact (decide_eq_false fun hm => by cases hm.1).symm
  | two =>
    exact (decide_eq_false fun hm => by cases hm.1).symm
  | mixed =>
    exact (decide_eq_false fun hm => by cases hm.1).symm

end Intrinsic.Repair.Expansion
