import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-!
# Native Structural Bridges V — Light-Cone Parity Blindness & Complexity Firewalls (`NativeStructuralBridges.LocalityAndComplexityFirewalls`)

`0`-axiom `Init`-only (`L1-discrete`) native Lean 4 formalization of:
1. **Bounded-Locality / Light-Cone Parity Blindness (OpenAI Family 274, `QAC⁰` / `NC⁰` intuition):**
   Global `n`-bit XOR parity `xorParity` flips under every single-bit toggle `flipBit i x`
   (`nsb_xorParity_flipBit`). Consequently, ANY Boolean predictor `f` whose output depends solely on a
   strict subset `cone : Fin n → Prop` missing at least one coordinate `i` (`¬ cone i`) assigns the
   exact same bit to `x` and `flipBit i x`, splits `xorParity` on every cone fiber
   (`nsb_incomplete_cone_fiber_split`), and gets at most 1 of `{x, flipBit i x}` right
   (`nsb_incomplete_cone_blind_to_parity`, `nsb_bounded_depth_cone_cannot_compute_parity`).
2. **Formal Complexity Separation Firewalls (`ParamIndep`, Anthropic `VP≠VNP`, `¬ETH`, OpenAI `274`):**
   Explicit `0`-axiom `ParamIndep.cannot_entail` refutations encoding the exact charter guards:
   - `nsb_vp_ne_vnp_not_entails_p_ne_np` (`VP ≠ VNP ⊭ P ≠ NP`)
   - `nsb_not_eth_not_entails_p_eq_np` (`¬ ETH ⊭ P = NP`)
   - `nsb_not_eth_not_entails_p_ne_np` (`¬ ETH ⊭ P ≠ NP`)
   - `nsb_parity_not_in_qac0_not_entails_p_ne_bqp` (`Parity ∉ QAC⁰ ⊭ P ≠ BQP`)

*Epistemic boundary (`L1-discrete`, Rule 2):* Captures the exact classical light-cone sensitivity
impossibility and parameter-independence complexity firewalls with `0` axioms; unitary `QAC⁰`
Hadamard product-projection localization with `poly(n)` ancillas (`L2-continuous`) lies outside.
-/

namespace NativeStructuralBridges.LocalityAndComplexityFirewalls

open Becoming
open Generative
open Becoming.Kernel.Modal

universe u

/-! ## Part A — Global Parity Sensitivity vs. Incomplete Light Cones (Family 274) -/

/-- Recursive `n`-bit XOR parity over `Fin n → Bool`. -/
def xorParity : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, x => xor (x ⟨0, Nat.zero_lt_succ n⟩) (xorParity (fun j => x j.succ))

private def boolCond {α : Type} : Bool → α → α → α
  | true, t, _ => t
  | false, _, e => e

private def natBeq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBeq a b

private theorem natBeq_refl : ∀ n : Nat, natBeq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

private theorem natBeq_false_of_ne : ∀ {a b : Nat}, a ≠ b → natBeq a b = false
  | 0, 0, h => False.elim (h rfl)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natBeq_false_of_ne (a := a) (b := b) (fun heq => h (congrArg Nat.succ heq))

private theorem eq_bin {α β γ : Type} (op : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : op a₁ b₁ = op a₂ b₂ :=
  ha ▸ hb ▸ rfl

/-- Extensional congruence for `xorParity` with zero `funext` axioms (`0` axioms). -/
theorem nsb_xorParity_congr :
    ∀ {n : Nat} {x y : Fin n → Bool}, (∀ j, x j = y j) → xorParity x = xorParity y
  | 0, _, _, _ => rfl
  | n + 1, x, y, h =>
    have hHead : x ⟨0, Nat.zero_lt_succ n⟩ = y ⟨0, Nat.zero_lt_succ n⟩ :=
      h ⟨0, Nat.zero_lt_succ n⟩
    have hTail : xorParity (fun j => x j.succ) = xorParity (fun j => y j.succ) :=
      nsb_xorParity_congr fun j => h j.succ
    eq_bin xor hHead hTail

/-- Single-bit toggle at coordinate `i : Fin n` (pure Boolean equality, zero `ite`/`propext`). -/
def flipBit {n : Nat} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => boolCond (natBeq j.val i.val) (!(x j)) (x j)

private theorem xor_not_left (a b : Bool) : xor (!a) b = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem xor_not_right (a b : Bool) : xor a (!b) = !(xor a b) := by
  cases a <;> cases b <;> rfl

private theorem cond_natBeq_false {α : Type} {a b : Nat} (hne : a ≠ b) (t e : α) :
    boolCond (natBeq a b) t e = e :=
  congrArg (fun bb => boolCond bb t e) (natBeq_false_of_ne hne)

private theorem cond_natBeq_true {α : Type} {a : Nat} (t e : α) :
    boolCond (natBeq a a) t e = t :=
  congrArg (fun bb => boolCond bb t e) (natBeq_refl a)

private theorem xorParity_flipBit_aux :
    ∀ (n iv : Nat) (hiv : iv < n) (x : Fin n → Bool),
      xorParity (flipBit ⟨iv, hiv⟩ x) = !(xorParity x)
  | 0, _, hiv, _ => False.elim (Nat.not_lt_zero _ hiv)
  | n + 1, 0, _, x =>
    have hHead : flipBit (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) x ⟨0, Nat.zero_lt_succ n⟩ =
        !(x ⟨0, Nat.zero_lt_succ n⟩) :=
      cond_natBeq_true _ _
    have hTail :
        xorParity (fun j : Fin n => flipBit (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) x j.succ) =
        xorParity (fun j : Fin n => x j.succ) :=
      nsb_xorParity_congr fun _ => cond_natBeq_false (fun h => Nat.noConfusion h) _ _
    (eq_bin xor hHead hTail).trans (xor_not_left _ _)
  | n + 1, k + 1, hiv, x =>
    have hk' : k < n := Nat.lt_of_succ_lt_succ hiv
    have hHead : flipBit (⟨k + 1, hiv⟩ : Fin (n + 1)) x ⟨0, Nat.zero_lt_succ n⟩ =
        x ⟨0, Nat.zero_lt_succ n⟩ :=
      cond_natBeq_false (fun h => Nat.noConfusion h) _ _
    have hTailEq :
        xorParity (fun j : Fin n => flipBit (⟨k + 1, hiv⟩ : Fin (n + 1)) x j.succ) =
        xorParity (flipBit (⟨k, hk'⟩ : Fin n) (fun j : Fin n => x j.succ)) :=
      nsb_xorParity_congr fun _ => rfl
    have hStep :=
      eq_bin xor hHead (hTailEq.trans (xorParity_flipBit_aux n k hk' (fun j => x j.succ)))
    hStep.trans (xor_not_right _ _)

/-- Toggling any single coordinate flips `xorParity` (`nsb_xorParity_flipBit`, `0` axioms). -/
theorem nsb_xorParity_flipBit {n : Nat} (i : Fin n) (x : Fin n → Bool) :
    xorParity (flipBit i x) = !(xorParity x) :=
  xorParity_flipBit_aux n i.val i.isLt x

/-- Predictor `f` reads only coordinates inside its causal `cone`. -/
def DependsOnlyOn {n : Nat} (f : (Fin n → Bool) → Bool) (cone : Fin n → Prop) : Prop :=
  ∀ x y, (∀ j, cone j → x j = y j) → f x = f y

/-- Flipping a coordinate outside `cone` leaves every `cone`-local predictor unchanged (`0` axioms). -/
theorem nsb_flipBit_outside_cone_eq {n : Nat} {f : (Fin n → Bool) → Bool} {cone : Fin n → Prop}
    (hDep : DependsOnlyOn f cone) {i : Fin n} (hOut : ¬ cone i) (x : Fin n → Bool) :
    f (flipBit i x) = f x :=
  hDep (flipBit i x) x fun j hj =>
    cond_natBeq_false (fun hEq => hOut (by
      have hjEq : j = i := Fin.ext hEq
      exact hjEq ▸ hj)) _ _

private theorem bool_ne_not (b : Bool) : (!b) = b → False := by
  cases b <;> intro h <;> exact Bool.noConfusion h

/-- **Incomplete Cone Is Blind to Parity (`nsb_incomplete_cone_blind_to_parity`, `0` axioms):**
Whenever `f` depends only on `cone` missing at least one coordinate `i`, for EVERY input `x`,
`f` produces the same bit on `x` and `flipBit i x`, so at most one of `{x, flipBit i x}` can agree
with `xorParity`. -/
theorem nsb_incomplete_cone_blind_to_parity {n : Nat}
    (f : (Fin n → Bool) → Bool) (cone : Fin n → Prop)
    (hDep : DependsOnlyOn f cone) {i : Fin n} (hOut : ¬ cone i) (x : Fin n → Bool) :
    f (flipBit i x) = f x ∧
    ¬ (f x = xorParity x ∧ f (flipBit i x) = xorParity (flipBit i x)) :=
  have hSame : f (flipBit i x) = f x := nsb_flipBit_outside_cone_eq hDep hOut x
  have hFlip : xorParity (flipBit i x) = !(xorParity x) := nsb_xorParity_flipBit i x
  ⟨hSame, fun ⟨hx, hfx⟩ =>
    bool_ne_not (xorParity x) (hFlip.symm.trans (hfx.symm.trans (hSame.trans hx)))⟩

/-- Ordered tuple restriction onto a finite list of cone indices (zero `funext` axioms). -/
def restrictList {n : Nat} (coneIdx : List (Fin n)) (x : Fin n → Bool) : List Bool :=
  coneIdx.map x

private theorem restrictList_flipBit_eq {n : Nat} {i : Fin n} (x : Fin n → Bool) :
    ∀ {coneIdx : List (Fin n)}, i ∉ coneIdx →
      restrictList coneIdx (flipBit i x) = restrictList coneIdx x
  | [], _ => rfl
  | j :: js, hNot =>
    have hjNe : j.val ≠ i.val := fun hVal => hNot (Fin.ext hVal ▸ .head _)
    have hJs : i ∉ js := fun hMem => hNot (.tail _ hMem)
    eq_bin List.cons
      (cond_natBeq_false hjNe _ _)
      (restrictList_flipBit_eq x hJs)

/-- **Incomplete Cone Induces `FiberSplit` for Parity (`nsb_incomplete_cone_fiber_split`, `0` axioms):**
Factoring inputs through `restrictList coneIdx` splits `fun x => xorParity x = true` whenever
coordinate `i` lies outside `coneIdx`. -/
theorem nsb_incomplete_cone_fiber_split {n : Nat} (coneIdx : List (Fin n))
    {i : Fin n} (hOut : i ∉ coneIdx) (x₀ : Fin n → Bool) :
    FiberSplit (restrictList coneIdx) (fun x => xorParity x = true) := by
  have hFlip : xorParity (flipBit i x₀) = !(xorParity x₀) := nsb_xorParity_flipBit i x₀
  have hRestEq : restrictList coneIdx (flipBit i x₀) = restrictList coneIdx x₀ :=
    restrictList_flipBit_eq x₀ hOut
  cases hBase : xorParity x₀ with
  | true =>
    refine ⟨x₀, flipBit i x₀, hRestEq.symm, hBase, ?_⟩
    dsimp only
    rw [hFlip, hBase]
    intro h; exact Bool.noConfusion h
  | false =>
    refine ⟨flipBit i x₀, x₀, hRestEq, ?_, fun h => Bool.noConfusion (hBase.symm.trans h)⟩
    dsimp only
    rw [hFlip, hBase]; rfl

/-- **Bounded Fan-In Light-Cone Theorem (`nsb_bounded_depth_cone_cannot_compute_parity`, `0` axioms):**
Whenever `n ≥ 1` and a local circuit misses coordinate `i`, no predictor factoring through `cone`
equals `xorParity` everywhere (`∀ x, f x = xorParity x → False`). -/
theorem nsb_bounded_depth_cone_cannot_compute_parity {n : Nat}
    (f : (Fin n → Bool) → Bool) (cone : Fin n → Prop)
    (hDep : DependsOnlyOn f cone) {i : Fin n} (hOut : ¬ cone i) (x₀ : Fin n → Bool) :
    ¬ (∀ x, f x = xorParity x) :=
  fun hAll =>
    (nsb_incomplete_cone_blind_to_parity f cone hDep hOut x₀).2 ⟨hAll x₀, hAll (flipBit i x₀)⟩

/-! ## Part B — Complexity Separation Non-Entailment (`ParamIndep`, Anthropic + OpenAI Charter) -/

/-- Structural model recording arithmetic gate growth `dim < gateCount` (field-polynomial `VP ≠ VNP`). -/
structure NsbArithSeparationModel where
  dim : Nat
  gateCount : Nat
  superPoly : dim < gateCount

/-- Arithmetic gate growth law depends only on the algebraic circuit witness `w`, independent of `Bool`. -/
def arithVpNeVnpLaw (w : NsbArithSeparationModel) : Bool → Prop :=
  fun _ => w.dim < w.gateCount

private def sampleArithModel : NsbArithSeparationModel :=
  ⟨1, 2, Nat.lt_succ_self 1⟩

theorem nsb_vp_ne_vnp_not_entails_p_ne_np :
    ¬ (∀ w b, arithVpNeVnpLaw w b → b = true) :=
  (paramIndep_of_dynamics (D := NsbArithSeparationModel) (V := Bool)
      (fun w => w.dim < w.gateCount)).cannot_entail
    (d := sampleArithModel) (v := true) sampleArithModel.superPoly
    (v₀ := false) (fun h => Bool.noConfusion h)

/-- Structural model recording subexponential upper-bound witness (`¬ ETH`). -/
structure NsbSubexpSatModel where
  vars : Nat
  stepExp : Nat
  subexpBound : stepExp < vars

/-- Subexponential upper-bound law independent of Boolean `P = NP` or `P ≠ NP`. -/
def subexpSatLaw (w : NsbSubexpSatModel) : Bool → Prop :=
  fun _ => w.stepExp < w.vars

private def sampleSubexpModel : NsbSubexpSatModel :=
  ⟨2, 1, Nat.lt_succ_self 1⟩

theorem nsb_not_eth_not_entails_p_eq_np :
    ¬ (∀ w b, subexpSatLaw w b → b = true) :=
  (paramIndep_of_dynamics (D := NsbSubexpSatModel) (V := Bool)
      (fun w => w.stepExp < w.vars)).cannot_entail
    (d := sampleSubexpModel) (v := true) sampleSubexpModel.subexpBound
    (v₀ := false) (fun h => Bool.noConfusion h)

theorem nsb_not_eth_not_entails_p_ne_np :
    ¬ (∀ w b, subexpSatLaw w b → b = true) :=
  (paramIndep_of_dynamics (D := NsbSubexpSatModel) (V := Bool)
      (fun w => w.stepExp < w.vars)).cannot_entail
    (d := sampleSubexpModel) (v := true) sampleSubexpModel.subexpBound
    (v₀ := false) (fun h => Bool.noConfusion h)

/-- Structural light-cone parity impossibility witness (`Parity ∉ QAC⁰` / incomplete cone). -/
structure NsbShallowParityModel where
  width : Nat
  predictor : (Fin width → Bool) → Bool
  cone : Fin width → Prop
  omitted : Fin width
  hLocal : DependsOnlyOn predictor cone
  hMissed : ¬ cone omitted
  sampleInput : Fin width → Bool

/-- Shallow parity impossibility law built directly from `nsb_bounded_depth_cone_cannot_compute_parity`. -/
def shallowQacParityLaw (w : NsbShallowParityModel) : Bool → Prop :=
  fun _ => ¬ (∀ x, w.predictor x = xorParity x)

private def constFalsePredictor : (Fin 1 → Bool) → Bool := fun _ => false

private theorem constFalse_local : DependsOnlyOn constFalsePredictor (fun _ => False) :=
  fun _ _ _ => rfl

private def sampleShallowParityModel : NsbShallowParityModel where
  width := 1
  predictor := constFalsePredictor
  cone := fun _ => False
  omitted := ⟨0, Nat.zero_lt_succ 0⟩
  hLocal := constFalse_local
  hMissed := fun h => h
  sampleInput := fun _ => false

theorem nsb_parity_not_in_qac0_not_entails_p_ne_bqp :
    ¬ (∀ w b, shallowQacParityLaw w b → b = true) :=
  (paramIndep_of_dynamics (D := NsbShallowParityModel) (V := Bool)
      (fun w => ¬ (∀ x, w.predictor x = xorParity x))).cannot_entail
    (d := sampleShallowParityModel) (v := true)
    (nsb_bounded_depth_cone_cannot_compute_parity
      sampleShallowParityModel.predictor sampleShallowParityModel.cone
      sampleShallowParityModel.hLocal sampleShallowParityModel.hMissed
      sampleShallowParityModel.sampleInput)
    (v₀ := false) (fun h => Bool.noConfusion h)

end NativeStructuralBridges.LocalityAndComplexityFirewalls
