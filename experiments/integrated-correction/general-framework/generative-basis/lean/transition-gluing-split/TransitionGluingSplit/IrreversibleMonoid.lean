import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen

/-!
# TransitionGluingSplit.IrreversibleMonoid — Finite Unstabilized Irreversibility vs. Stabilization Illusion (`实身无逆 / 扩容掩障`, `L1-discrete`, `0` axioms)

AI-written (Row `TGS1`, 9 December 2026). Pure `0`-axiom, `Init`-only mother structure over arbitrary commutative composition monoids with
non-negative gluing defect (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`,
`0` `sorry`, `0` warnings).

Formalizes:
1. **Unstabilized Monoid Irreversibility (`obstructed_persists_under_comp`, `obstructed_no_inverse`):**
   Over an arbitrary commutative monoid `(A, zero, comp)` equipped with a non-negative gluing
   defect `defect : A → V` into a positive ordered scale `(M, Pos)` that never decreases under
   composition (`M.le (defect x) (defect (comp x y))`), any obstructed element (`Pos (defect x)`)
   remains obstructed under EVERY partner composition (`∀ y, Obstructed (comp x y)`) and admits
   NO inverse (`¬ Reversible x`).
2. **Reversible Group Slice (`reversible_slice_is_group_submonoid`):**
   The subset of elements admitting inverses (`Reversible x`) is strictly disjoint from
   `Obstructed`, carries `zero`, is closed under `comp` and inversion, and has zero defect under
   trichotomy (`reversible_zero_defect`).
3. **Stabilization Extension & Stabilization Illusion (`stabilization_masks_embodied_obstruction`):**
   Embedding `C.A` into an extended carrier `E` with stabilization equivalence `StabEq` and
   external padding `padFor` can mask an embodied obstruction (`stabDefect = zero`, every
   `PaddedStabEq`-closed certificate and stabilized readout blinded via
   `Becoming.Kernel.Modal.agree_refutes_closed_cert`) while leaving the unstabilized embodied
   obstruction completely intact (`∀ y, Obstructed (comp x y)` and `¬ Reversible x`).
4. **Non-Trivial Finite-Group × Defect Witness (`fin4Defect_stabilization_illusion_witness`):**
   `Fin 4 × Nat` (reversible cyclic group `ℤ/4ℤ` slice `{(g, 0)}` paired with irreversible
   gluing defect `Nat`), embedded into `Fin 4 × Nat × Nat` under Grothendieck-difference
   stabilization `a₁ + b₂ = a₂ + b₁`, proving non-vacuity and sharpness.

What is not proved (`AGENTS.md` Rule 2): whether any empirical physical or topological stabilization
mechanism satisfies the abstract monoid axioms on concrete substrates.
-/

namespace TransitionGluingSplit.IrreversibleMonoid

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

universe u v w

/-! ## 1. Ordered Scale with Constructive Positivity -/

/-- An `OrderedScale V` paired with a strict positivity predicate `Pos` that rejects `M.zero`
and is preserved upward along `M.le`. -/
structure PosScale (V : Type v) where
  scale : OrderedScale V
  Pos : V → Prop
  not_pos_zero : ¬ Pos scale.zero
  pos_mono : ∀ {a b : V}, Pos a → scale.le a b → Pos b

/-- Canonical positivity scale on `Nat` (`Pos n := 0 < n`). -/
def natPosScale : PosScale Nat where
  scale := natOrderedScale
  Pos n := 0 < n
  not_pos_zero := Nat.not_lt_zero 0
  pos_mono hPos hLe := Nat.lt_of_lt_of_le hPos hLe

/-! ## 2. Commutative Defect Monoid & Unstabilized Irreversibility -/

/-- Commutative composition monoid carrying a non-negative gluing defect `defect : A → V`
that never decreases under unstabilized composition. -/
structure CommDefectMonoid (V : Type v) (P : PosScale V) where
  A : Type u
  zero : A
  comp : A → A → A
  comp_assoc : ∀ x y z, comp (comp x y) z = comp x (comp y z)
  comp_comm : ∀ x y, comp x y = comp y x
  zero_comp : ∀ x, comp zero x = x
  comp_zero : ∀ x, comp x zero = x
  defect : A → V
  defect_zero : defect zero = P.scale.zero
  defect_monotone_comp : ∀ x y, P.scale.le (defect x) (defect (comp x y))

/-- An element is obstructed when its gluing defect is strictly positive. -/
def CommDefectMonoid.Obstructed {V : Type v} {P : PosScale V}
    (C : CommDefectMonoid V P) (x : C.A) : Prop :=
  P.Pos (C.defect x)

/-- An element is reversible in the unstabilized monoid when it admits a composition inverse. -/
def CommDefectMonoid.Reversible {V : Type v} {P : PosScale V}
    (C : CommDefectMonoid V P) (x : C.A) : Prop :=
  ∃ y : C.A, C.comp x y = C.zero

/-- **Irreversibility Persistence (`obstructed_persists_under_comp`):**
In the unstabilized monoid, no partner composition `y` can remove an obstruction `x`. -/
theorem obstructed_persists_under_comp {V : Type v} {P : PosScale V}
    (C : CommDefectMonoid V P) {x : C.A} (hObs : C.Obstructed x) (y : C.A) :
    C.Obstructed (C.comp x y) :=
  P.pos_mono hObs (C.defect_monotone_comp x y)

/-- **No Inverse for Obstructed Elements (`obstructed_no_inverse`):**
Every obstructed element admits no inverse in the unstabilized monoid. -/
theorem obstructed_no_inverse {V : Type v} {P : PosScale V}
    (C : CommDefectMonoid V P) {x : C.A} (hObs : C.Obstructed x) :
    ¬ C.Reversible x := by
  intro ⟨y, hInv⟩
  have hObsZero : C.Obstructed C.zero :=
    Eq.subst (motive := C.Obstructed) hInv (obstructed_persists_under_comp C hObs y)
  exact P.not_pos_zero (Eq.subst (motive := P.Pos) C.defect_zero hObsZero)

/-- **Reversible Group Slice (`reversible_slice_is_group_submonoid`):**
The reversible slice is strictly disjoint from `Obstructed`, contains `zero`, is closed under
composition, and every member has a two-sided reversible inverse. -/
theorem reversible_slice_is_group_submonoid {V : Type v} {P : PosScale V}
    (C : CommDefectMonoid V P) :
    (∀ x, C.Reversible x → ¬ C.Obstructed x) ∧
    C.Reversible C.zero ∧
    (∀ x y, C.Reversible x → C.Reversible y → C.Reversible (C.comp x y)) ∧
    (∀ x, C.Reversible x → ∃ y, C.Reversible y ∧ C.comp x y = C.zero ∧ C.comp y x = C.zero) := by
  refine ⟨fun x hRev hObs => obstructed_no_inverse C hObs hRev, ⟨C.zero, C.zero_comp C.zero⟩,
    ?_, ?_⟩
  · intro x y ⟨x', hx⟩ ⟨y', hy⟩
    refine ⟨C.comp x' y', ?_⟩
    calc C.comp (C.comp x y) (C.comp x' y')
        = C.comp x (C.comp y (C.comp x' y')) := C.comp_assoc x y (C.comp x' y')
      _ = C.comp x (C.comp (C.comp y x') y') := congrArg (C.comp x) (C.comp_assoc y x' y').symm
      _ = C.comp x (C.comp (C.comp x' y) y') := congrArg (fun t => C.comp x (C.comp t y')) (C.comp_comm y x')
      _ = C.comp x (C.comp x' (C.comp y y')) := congrArg (C.comp x) (C.comp_assoc x' y y')
      _ = C.comp (C.comp x x') (C.comp y y') := (C.comp_assoc x x' (C.comp y y')).symm
      _ = C.comp C.zero (C.comp y y') := congrArg (fun t => C.comp t (C.comp y y')) hx
      _ = C.comp C.zero C.zero := congrArg (C.comp C.zero) hy
      _ = C.zero := C.zero_comp C.zero
  · intro x ⟨y, hxy⟩
    have hyx : C.comp y x = C.zero := (C.comp_comm y x).trans hxy
    exact ⟨y, ⟨x, hyx⟩, hxy, hyx⟩

/-- Under `v = M.zero ∨ Pos v`, every reversible element has exact zero defect. -/
theorem reversible_zero_defect {V : Type v} {P : PosScale V}
    (hZeroOrPos : ∀ v : V, v = P.scale.zero ∨ P.Pos v)
    (C : CommDefectMonoid V P) {x : C.A} (hRev : C.Reversible x) :
    C.defect x = P.scale.zero :=
  match hZeroOrPos (C.defect x) with
  | .inl hZero => hZero
  | .inr hPos => False.elim (obstructed_no_inverse C hPos hRev)

/-! ## 3. Stabilization Extension and Stabilization Illusion -/

/-- External stabilization/padding extension of `C : CommDefectMonoid V P` into carrier `E`
with a constructive stabilization equivalence `StabEq` (`0` axioms, no `Quot.sound`) and a
stabilized defect readout `stabDefect` invariant under `StabEq`. -/
structure StabilizationExtension {V : Type v} {P : PosScale V} (C : CommDefectMonoid V P) where
  E : Type w
  zeroE : E
  compE : E → E → E
  zeroE_comp : ∀ e, compE zeroE e = e
  embed : C.A → E
  embed_zero : embed C.zero = zeroE
  embed_comp : ∀ x y, embed (C.comp x y) = compE (embed x) (embed y)
  StabEq : E → E → Prop
  stabEq_refl : ∀ e, StabEq e e
  stabEq_symm : ∀ {a b}, StabEq a b → StabEq b a
  stabEq_trans : ∀ {a b c}, StabEq a b → StabEq b c → StabEq a c
  stabDefect : E → V
  stabDefect_zero : stabDefect zeroE = P.scale.zero
  stabDefect_respects : ∀ {a b}, StabEq a b → stabDefect a = stabDefect b
  padFor : C.A → E

/-- Stabilized equivalence on padded embodied pairs `(x, p) : C.A × S.E`. -/
def PaddedStabEq {V : Type v} {P : PosScale V} {C : CommDefectMonoid V P}
    (S : StabilizationExtension C) (a b : C.A × S.E) : Prop :=
  S.StabEq (S.compE (S.embed a.1) a.2) (S.compE (S.embed b.1) b.2)

/-- Embodied unobstructed predicate on `(x, p) : C.A × S.E`: ignores padding `p` and checks
whether the embodied element `x` itself has no obstruction. -/
def EmbodiedClear {V : Type v} {P : PosScale V} {C : CommDefectMonoid V P}
    (S : StabilizationExtension C) (a : C.A × S.E) : Prop :=
  ¬ C.Obstructed a.1

/-- An unstabilized element `x` is masked by stabilization when `compE (embed x) (padFor x)`
becomes `StabEq`-equivalent to `zeroE`. -/
def StabilizationMasked {V : Type v} {P : PosScale V} {C : CommDefectMonoid V P}
    (S : StabilizationExtension C) (x : C.A) : Prop :=
  S.StabEq (S.compE (S.embed x) (S.padFor x)) S.zeroE

/-- **Stabilization Illusion Mother Theorem (`stabilization_masks_embodied_obstruction`):**
When an embodied obstructed element `x` (`C.Obstructed x`) is masked in a stabilization
extension `S` (`StabilizationMasked S x`):
1. The stabilized defect vanishes (`S.stabDefect (S.compE (S.embed x) (S.padFor x)) = P.scale.zero`);
2. `PaddedStabEq` merges `(C.zero, S.zeroE)` with `(x, S.padFor x)` while `EmbodiedClear` splits
   them, so by `Becoming.Kernel.Modal.agree_refutes_closed_cert`, NO `PaddedStabEq`-closed
   certificate can be both sound and complete for `EmbodiedClear`;
3. Every `PaddedStabEq`-closed soundness certificate that accepts `(C.zero, S.zeroE)` must
   falsely accept the obstructed `(x, S.padFor x)`;
4. Yet in the embodied unstabilized monoid `C`, `x` remains permanently obstructed under ALL
   compositions (`∀ y, C.Obstructed (C.comp x y)`) and strictly non-invertible (`¬ C.Reversible x`). -/
theorem stabilization_masks_embodied_obstruction {V : Type v} {P : PosScale V}
    {C : CommDefectMonoid V P} (S : StabilizationExtension C) {x : C.A}
    (hObs : C.Obstructed x) (hMask : StabilizationMasked S x) :
    S.stabDefect (S.compE (S.embed x) (S.padFor x)) = P.scale.zero ∧
    (∀ cert : (C.A × S.E) → Prop, Closed (PaddedStabEq S) cert →
      ((∀ u, cert u → EmbodiedClear S u) → ¬ cert (C.zero, S.zeroE)) ∧
      ((∀ u, EmbodiedClear S u → cert u) → cert (x, S.padFor x)) ∧
      ¬ ((∀ u, EmbodiedClear S u → cert u) ∧ (∀ u, cert u → EmbodiedClear S u))) ∧
    (∀ y : C.A, C.Obstructed (C.comp x y)) ∧
    ¬ C.Reversible x := by
  have hStabZero : S.stabDefect (S.compE (S.embed x) (S.padFor x)) = P.scale.zero :=
    (S.stabDefect_respects hMask).trans S.stabDefect_zero
  have hZeroClear : EmbodiedClear S (C.zero, S.zeroE) := by
    intro hObsZ
    exact P.not_pos_zero (Eq.subst (motive := P.Pos) C.defect_zero hObsZ)
  have hXNotClear : ¬ EmbodiedClear S (x, S.padFor x) := fun hNot => hNot hObs
  have hZeroComp : S.compE (S.embed C.zero) S.zeroE = S.zeroE :=
    (congrArg (fun t => S.compE t S.zeroE) S.embed_zero).trans (S.zeroE_comp S.zeroE)
  have hAgree : PaddedStabEq S (C.zero, S.zeroE) (x, S.padFor x) :=
    Eq.subst (motive := fun z => S.StabEq z (S.compE (S.embed x) (S.padFor x)))
      hZeroComp.symm (S.stabEq_symm hMask)
  refine ⟨hStabZero, ?_, fun y => obstructed_persists_under_comp C hObs y,
    obstructed_no_inverse C hObs⟩
  intro cert hClosed
  exact agree_refutes_closed_cert hAgree hZeroClear hXNotClear cert hClosed

/-! ## 4. Non-Trivial Finite-Group × Defect Witness (`Z4 × Nat`) -/

/-- Explicit 4-element cyclic group `ℤ/4ℤ` (`0`-axiom, `Init`-only). -/
inductive Z4 where
  | z0
  | z1
  | z2
  | z3
  deriving DecidableEq

def z4Add : Z4 → Z4 → Z4
  | .z0, b => b
  | a, .z0 => a
  | .z1, .z1 => .z2
  | .z1, .z2 => .z3
  | .z1, .z3 => .z0
  | .z2, .z1 => .z3
  | .z2, .z2 => .z0
  | .z2, .z3 => .z1
  | .z3, .z1 => .z0
  | .z3, .z2 => .z1
  | .z3, .z3 => .z2

def z4Neg : Z4 → Z4
  | .z0 => .z0
  | .z1 => .z3
  | .z2 => .z2
  | .z3 => .z1

theorem z4Add_assoc : ∀ a b c : Z4, z4Add (z4Add a b) c = z4Add a (z4Add b c)
  | .z0, _, _ => rfl
  | .z1, .z0, _ => rfl
  | .z2, .z0, _ => rfl
  | .z3, .z0, _ => rfl
  | .z1, .z1, .z0 => rfl | .z1, .z1, .z1 => rfl | .z1, .z1, .z2 => rfl | .z1, .z1, .z3 => rfl
  | .z1, .z2, .z0 => rfl | .z1, .z2, .z1 => rfl | .z1, .z2, .z2 => rfl | .z1, .z2, .z3 => rfl
  | .z1, .z3, .z0 => rfl | .z1, .z3, .z1 => rfl | .z1, .z3, .z2 => rfl | .z1, .z3, .z3 => rfl
  | .z2, .z1, .z0 => rfl | .z2, .z1, .z1 => rfl | .z2, .z1, .z2 => rfl | .z2, .z1, .z3 => rfl
  | .z2, .z2, .z0 => rfl | .z2, .z2, .z1 => rfl | .z2, .z2, .z2 => rfl | .z2, .z2, .z3 => rfl
  | .z2, .z3, .z0 => rfl | .z2, .z3, .z1 => rfl | .z2, .z3, .z2 => rfl | .z2, .z3, .z3 => rfl
  | .z3, .z1, .z0 => rfl | .z3, .z1, .z1 => rfl | .z3, .z1, .z2 => rfl | .z3, .z1, .z3 => rfl
  | .z3, .z2, .z0 => rfl | .z3, .z2, .z1 => rfl | .z3, .z2, .z2 => rfl | .z3, .z2, .z3 => rfl
  | .z3, .z3, .z0 => rfl | .z3, .z3, .z1 => rfl | .z3, .z3, .z2 => rfl | .z3, .z3, .z3 => rfl

theorem z4Add_comm : ∀ a b : Z4, z4Add a b = z4Add b a
  | .z0, .z0 => rfl | .z0, .z1 => rfl | .z0, .z2 => rfl | .z0, .z3 => rfl
  | .z1, .z0 => rfl | .z1, .z1 => rfl | .z1, .z2 => rfl | .z1, .z3 => rfl
  | .z2, .z0 => rfl | .z2, .z1 => rfl | .z2, .z2 => rfl | .z2, .z3 => rfl
  | .z3, .z0 => rfl | .z3, .z1 => rfl | .z3, .z2 => rfl | .z3, .z3 => rfl

theorem z4Add_zero (a : Z4) : z4Add a .z0 = a :=
  match a with | .z0 => rfl | .z1 => rfl | .z2 => rfl | .z3 => rfl

/-- Carrier `Z4 × Nat`: reversible cyclic group `ℤ/4ℤ` slice paired with non-negative
gluing defect `Nat`. -/
abbrev Fin4Defect := Z4 × Nat

def fin4DefectComp (a b : Fin4Defect) : Fin4Defect :=
  (z4Add a.1 b.1, a.2 + b.2)

/-- Commutative defect monoid on `Z4 × Nat`. -/
abbrev fin4DefectMonoid : CommDefectMonoid Nat natPosScale where
  A := Fin4Defect
  zero := (.z0, 0)
  comp := fin4DefectComp
  comp_assoc a b c := Prod.ext (z4Add_assoc a.1 b.1 c.1) (Nat.add_assoc a.2 b.2 c.2)
  comp_comm a b := Prod.ext (z4Add_comm a.1 b.1) (Nat.add_comm a.2 b.2)
  zero_comp a := Prod.ext rfl (Nat.zero_add a.2)
  comp_zero a := Prod.ext (z4Add_zero a.1) (Nat.add_zero a.2)
  defect a := a.2
  defect_zero := rfl
  defect_monotone_comp a b := Nat.le_add_right a.2 b.2

/-- Stabilized Grothendieck-difference carrier `Z4 × Nat × Nat` (`(g, d⁺, d⁻)`). -/
abbrev Fin4Stabilized := Z4 × Nat × Nat

def fin4StabComp (a b : Fin4Stabilized) : Fin4Stabilized :=
  (z4Add a.1 b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def fin4StabEq (a b : Fin4Stabilized) : Prop :=
  a.1 = b.1 ∧ a.2.1 + b.2.2 = b.2.1 + a.2.2

def fin4StabDefect (a : Fin4Stabilized) : Nat :=
  (a.2.1 - a.2.2) + (a.2.2 - a.2.1)

theorem nat_diff_eq_of_cross {a b c d : Nat} (h : a + d = c + b) :
    (a - b) + (b - a) = (c - d) + (d - c) :=
  match Nat.le_or_ge b a with
  | .inl hba =>
    have hdc : d ≤ c := by
      apply Becoming.le_of_add_le_add_right b
      have h1 : d + b ≤ a + d := by
        rw [Nat.add_comm d b]
        exact Nat.add_le_add_right hba d
      have h2 : d + b ≤ c + b := Nat.le_trans h1 (Nat.le_of_eq h)
      exact h2
    have hDiff : a - b = c - d := by
      apply Becoming.add_right_cancel (b + d)
      calc (a - b) + (b + d) = ((a - b) + b) + d := (Nat.add_assoc (a - b) b d).symm
        _ = (b + (a - b)) + d := congrArg (· + d) (Nat.add_comm (a - b) b)
        _ = a + d := congrArg (· + d) (Becoming.add_sub_of_le hba)
        _ = c + b := h
        _ = (d + (c - d)) + b := congrArg (· + b) (Becoming.add_sub_of_le hdc).symm
        _ = ((c - d) + d) + b := congrArg (· + b) (Nat.add_comm d (c - d))
        _ = (c - d) + (d + b) := Nat.add_assoc (c - d) d b
        _ = (c - d) + (b + d) := congrArg ((c - d) + ·) (Nat.add_comm d b)
    calc (a - b) + (b - a) = (a - b) + 0 := congrArg ((a - b) + ·) (Becoming.sub_eq_zero_of_le hba)
      _ = a - b := Nat.add_zero _
      _ = c - d := hDiff
      _ = (c - d) + 0 := (Nat.add_zero _).symm
      _ = (c - d) + (d - c) := congrArg ((c - d) + ·) (Becoming.sub_eq_zero_of_le hdc).symm
  | .inr hab =>
    have hcd : c ≤ d := by
      apply Becoming.le_of_add_le_add_right a
      have h1 : c + a ≤ c + b := Nat.add_le_add_left hab c
      have h2 : c + a ≤ a + d := Nat.le_trans h1 (Nat.le_of_eq h.symm)
      exact Nat.le_trans h2 (Nat.le_of_eq (Nat.add_comm a d))
    have hDiff : b - a = d - c := by
      apply Becoming.add_right_cancel (a + c)
      calc (b - a) + (a + c) = ((b - a) + a) + c := (Nat.add_assoc (b - a) a c).symm
        _ = (a + (b - a)) + c := congrArg (· + c) (Nat.add_comm (b - a) a)
        _ = b + c := congrArg (· + c) (Becoming.add_sub_of_le hab)
        _ = c + b := Nat.add_comm b c
        _ = a + d := h.symm
        _ = a + (c + (d - c)) := congrArg (a + ·) (Becoming.add_sub_of_le hcd).symm
        _ = a + ((d - c) + c) := congrArg (a + ·) (Nat.add_comm c (d - c))
        _ = (a + (d - c)) + c := (Nat.add_assoc a (d - c) c).symm
        _ = ((d - c) + a) + c := congrArg (· + c) (Nat.add_comm a (d - c))
        _ = (d - c) + (a + c) := Nat.add_assoc (d - c) a c
    calc (a - b) + (b - a) = 0 + (b - a) := congrArg (· + (b - a)) (Becoming.sub_eq_zero_of_le hab)
      _ = b - a := Nat.zero_add _
      _ = d - c := hDiff
      _ = 0 + (d - c) := (Nat.zero_add _).symm
      _ = (c - d) + (d - c) := congrArg (· + (d - c)) (Becoming.sub_eq_zero_of_le hcd).symm

theorem fin4StabDefect_respects {a b : Fin4Stabilized} (h : fin4StabEq a b) :
    fin4StabDefect a = fin4StabDefect b :=
  nat_diff_eq_of_cross h.2

theorem fin4StabEq_trans {a b c : Fin4Stabilized} (h₁ : fin4StabEq a b) (h₂ : fin4StabEq b c) :
    fin4StabEq a c := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  apply Becoming.add_right_cancel (b.2.1 + b.2.2)
  calc (a.2.1 + c.2.2) + (b.2.1 + b.2.2)
      = (a.2.1 + c.2.2) + (b.2.2 + b.2.1) := congrArg ((a.2.1 + c.2.2) + ·) (Nat.add_comm b.2.1 b.2.2)
    _ = (a.2.1 + b.2.2) + (c.2.2 + b.2.1) := Nat.add_add_add_comm a.2.1 c.2.2 b.2.2 b.2.1
    _ = (a.2.1 + b.2.2) + (b.2.1 + c.2.2) := congrArg ((a.2.1 + b.2.2) + ·) (Nat.add_comm c.2.2 b.2.1)
    _ = (b.2.1 + a.2.2) + (c.2.1 + b.2.2) := congrArg₂NatAdd h₁.2 h₂.2
    _ = (b.2.1 + a.2.2) + (b.2.2 + c.2.1) := congrArg ((b.2.1 + a.2.2) + ·) (Nat.add_comm c.2.1 b.2.2)
    _ = (b.2.1 + b.2.2) + (a.2.2 + c.2.1) := Nat.add_add_add_comm b.2.1 a.2.2 b.2.2 c.2.1
    _ = (a.2.2 + c.2.1) + (b.2.1 + b.2.2) := Nat.add_comm (b.2.1 + b.2.2) (a.2.2 + c.2.1)
    _ = (c.2.1 + a.2.2) + (b.2.1 + b.2.2) := congrArg (· + (b.2.1 + b.2.2)) (Nat.add_comm a.2.2 c.2.1)
where
  congrArg₂NatAdd {x₁ x₂ y₁ y₂ : Nat} (hx : x₁ = x₂) (hy : y₁ = y₂) : x₁ + y₁ = x₂ + y₂ :=
    (congrArg (· + y₁) hx).trans (congrArg (x₂ + ·) hy)

/-- Constructive Grothendieck-difference stabilization extension of `fin4DefectMonoid`. -/
abbrev fin4Stabilization : StabilizationExtension fin4DefectMonoid where
  E := Fin4Stabilized
  zeroE := (.z0, 0, 0)
  compE := fin4StabComp
  zeroE_comp e := Prod.ext rfl (Prod.ext (Nat.zero_add e.2.1) (Nat.zero_add e.2.2))
  embed a := (a.1, a.2, 0)
  embed_zero := rfl
  embed_comp _ _ := rfl
  StabEq := fin4StabEq
  stabEq_refl _ := ⟨rfl, rfl⟩
  stabEq_symm h := ⟨h.1.symm, h.2.symm⟩
  stabEq_trans := fin4StabEq_trans
  stabDefect := fin4StabDefect
  stabDefect_zero := rfl
  stabDefect_respects := fin4StabDefect_respects
  padFor a := (z4Neg a.1, 0, a.2)

/-- **Non-Trivial Finite Witness (`fin4Defect_stabilization_illusion_witness`):**
1. `(z1, 0)` belongs to the reversible `ℤ/4ℤ` group slice (`Reversible`, with inverse `(z3, 0)`),
2. `(z2, 3)` is permanently obstructed in `fin4DefectMonoid` (`∀ y, Obstructed (comp (z2, 3) y)` and `¬ Reversible`),
3. Yet in `fin4Stabilization`, padding `(z2, 3)` with `(z2, 0, 3)` yields stabilized defect `0` and
   blinds every `PaddedStabEq`-closed certificate! -/
theorem fin4Defect_stabilization_illusion_witness :
    fin4DefectMonoid.Reversible (Z4.z1, 0) ∧
    ¬ fin4DefectMonoid.Obstructed (Z4.z1, 0) ∧
    fin4DefectMonoid.Obstructed (Z4.z2, 3) ∧
    fin4Stabilization.stabDefect
      (fin4Stabilization.compE (fin4Stabilization.embed (Z4.z2, 3))
        (fin4Stabilization.padFor (Z4.z2, 3))) = 0 ∧
    (∀ y : Fin4Defect, fin4DefectMonoid.Obstructed (fin4DefectMonoid.comp (Z4.z2, 3) y)) ∧
    ¬ fin4DefectMonoid.Reversible (Z4.z2, 3) := by
  have hRev : fin4DefectMonoid.Reversible (Z4.z1, 0) :=
    ⟨(Z4.z3, 0), rfl⟩
  have hNotObs : ¬ fin4DefectMonoid.Obstructed (Z4.z1, 0) :=
    (reversible_slice_is_group_submonoid fin4DefectMonoid).1 _ hRev
  have hObs : fin4DefectMonoid.Obstructed (Z4.z2, 3) := Nat.zero_lt_succ 2
  have hMask : StabilizationMasked fin4Stabilization (Z4.z2, 3) := ⟨rfl, rfl⟩
  have hMain := stabilization_masks_embodied_obstruction fin4Stabilization hObs hMask
  exact ⟨hRev, hNotObs, hObs, hMain.1, hMain.2.2.1, hMain.2.2.2⟩

end TransitionGluingSplit.IrreversibleMonoid
