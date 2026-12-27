import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale

set_option autoImplicit false
set_option genInjectivity false

/-!
# Stride ≥ 2 Catalytic Block Viability and Sequential Cascade Reach Bounds

**Main theorem.** `catalyticBlockGfpViability`: over any `Interchange` and `RightCancellative` `OrderedScale`, block-boundary return and an in-block borrow bound `B` certify `Closed`, eternal `Gfp`, and all-traces guard preservation without subtraction.

Also lifts to multi-node networks (`networkCatalyticBlockGfpViability`), separates stride `2` from
1-step neutrality and every storage-only 1-step invariant (`catalyticStrideTwoStrictSeparation`),
and bounds sequential pool reach when later members read only earlier acts (`Cascade.Turns.actsAlikeOfCascade`,
`Cascade.Turns.cascadeThrough`).

**Assumes.**
- For catalytic block viability: a `DiscreteDissipative` open system over an `OrderedScale` with
  `Interchange` and `RightCancellative`, a strictly increasing schedule `σ` (`StrideGeTwo` in the
  strict separation), an epoch-tracking predicate, pooled block-boundary return (`hReturn`), and an
  in-block borrow bound `B` (`hBorrow`).
- For `Cascade`: natural-number-indexed agents acting sequentially (`Turns`), where every member
  from `k` on ignores its own coupling on all inputs (`ReadsOnlyActsFrom k`).

**Does not show.**
- When an empirical system obeys block-boundary return or stops reading its own coupling.
- Probabilistic accuracy, majority convergence, or DeGroot weighted averaging in `Cascade`.
- Any ethical predicate, ranking, or normative premise.

Ported from archived Becoming.CatalyticBlockViability and Becoming.Cascade (tag `archive/v1-final`)
directly onto `Dao.Core.Dissipation.OrderedScale` and
`Dao.Core.Kernel.{Arithmetic,Unfolding,Observation,Fixpoint}` with no Becoming imports.
-/

namespace Dao.Core.Dissipation.CatalyticBlock

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale

universe u v w z q

/-! ## 1. Strict Schedules with Stride ≥ 2 -/

/-- A strictly increasing sampling schedule on `Nat`. -/
def Strict (σ : Nat → Nat) : Prop :=
  ∀ k, σ k < σ (k + 1)

/-- A sampling schedule whose every block has length at least `2`. -/
def StrideGeTwo (σ : Nat → Nat) : Prop :=
  ∀ k, σ k + 2 ≤ σ (k + 1)

theorem StrideGeTwo.strict {σ : Nat → Nat} (h : StrideGeTwo σ) : Strict σ :=
  fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self (σ k))
    (Nat.le_trans (Nat.le_succ (σ k + 1)) (h k))

/-! ## 2. Subtraction-Free Block Return & Excursion -/

/-- Stepwise epoch transport along a `Trace` (`0` axioms). -/
theorem traceEpoch {X : Type v} {U : Type w} {P : Process X U}
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → P.step x u x' → Epoch (t + 1) x') :
    ∀ {t₀ : Nat} {x x' : X} {us : List U},
      Epoch t₀ x → Trace P x us x' → Epoch (t₀ + us.length) x'
  | _, _, _, [], hEp, .nil _ => hEp
  | t₀, _, _, u :: rest, hEp, .cons st tr => by
    have h1 := hEpochStep t₀ _ u _ hEp st
    have h2 := traceEpoch hEpochStep h1 tr
    have hEq : (t₀ + 1) + rest.length = t₀ + (u :: rest).length :=
      Nat.add_right_comm t₀ 1 rest.length
    exact hEq ▸ h2

/-- **Catalytic Block Return (`0` axioms):**
Direct call to `DiscreteDissipative.tracePairedLe` + `RightCancellative M` (no subtraction):
whenever pooled block draws do not exceed pooled block supplies, end-of-block storage does not
exceed start-of-block storage. -/
theorem catalyticBlockReturn {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M)
    (hCancel : RightCancellative M) {P : Process X U} (s d : U → V)
    (hStep : ∀ x u x', P.step x u x' → D.step x u x')
    (hs : ∀ x u x', P.step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', P.step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    {x x' : X} {us : List U} (hTr : Trace P x us x')
    (hReturn : M.le (M.sum us d) (M.sum us s)) :
    M.le (D.storage x') (D.storage x) :=
  hCancel
    (M.leTrans (D.tracePairedLe hI s d hStep hs hd hTr)
      (M.addLeAdd (M.leRefl (D.storage x)) hReturn))

/-- **Catalytic Block Excursion (`0` axioms):**
Direct call to `DiscreteDissipative.tracePairedLe` + `RightCancellative M` (no subtraction):
whenever an in-block prefix has pooled draws bounded by `M.add B (M.sum us s)`, the
intermediate storage stays within `M.add (D.storage x) B`. -/
theorem catalyticBlockExcursion {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M)
    (hCancel : RightCancellative M) {P : Process X U} (s d : U → V)
    (hStep : ∀ x u x', P.step x u x' → D.step x u x')
    (hs : ∀ x u x', P.step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', P.step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    {B : V} {x u : X} {us : List U} (hTr : Trace P x us u)
    (hBorrow : M.le (M.sum us d) (M.add B (M.sum us s))) :
    M.le (D.storage u) (M.add (D.storage x) B) :=
  hCancel
    (M.leTrans (D.tracePairedLe hI s d hStep hs hd hTr)
      (M.leTrans (M.addLeAdd (M.leRefl (D.storage x)) hBorrow)
        (M.leOfEq (M.addAssocOfInterchange hI (D.storage x) B (M.sum us s)).symm)))

/-! ## 3. Catalytic Block `Gfp` Viability & Network Lift -/

/-- States reachable strictly inside a sampling block from a block-start in `Epoch (σ k)` with
storage at most `R`. -/
def catalyticBlockSet {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (Allowed : X → U → Prop)
    (σ : Nat → Nat) (Epoch : Nat → X → Prop) (R : V) (x : X) : Prop :=
  ∃ (k : Nat) (x₀ : X) (w : List U),
    Epoch (σ k) x₀ ∧ D.sublevel R x₀ ∧ w.length < σ (k + 1) - σ k ∧
    Trace (D.toProcess Allowed) x₀ w x

private theorem ltOrEqOfLeNat : ∀ {a b : Nat}, a ≤ b → a < b ∨ a = b
  | _, _, .refl => .inr rfl
  | _, _, .step h => .inl (Nat.lt_succ_of_le h)

/-- `catalyticBlockSet` is `Closed` under allowed steps whenever full blocks return (`hReturn`). -/
theorem catalyticBlockSetClosed {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M)
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    {σ : Nat → Nat} (hStrict : Strict σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    (R : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s)) :
    Closed (D.allowedStepRel Allowed) (catalyticBlockSet D Allowed σ Epoch R) :=
  fun x ⟨k, x₀, w, hEp, hSub, hLt, hTr⟩ t ⟨u, hStep⟩ =>
    have hTr' : Trace (D.toProcess Allowed) x₀ (w ++ [u]) t :=
      traceAppendIff.mpr ⟨x, hTr, .cons hStep (.nil t)⟩
    have hLen : (w ++ [u]).length = w.length + 1 := lengthAppend w [u]
    match ltOrEqOfLeNat (hLt : w.length + 1 ≤ σ (k + 1) - σ k) with
    | .inl hIn =>
      ⟨k, x₀, w ++ [u], hEp, hSub, Nat.lt_of_le_of_lt (Nat.le_of_eq hLen) hIn, hTr'⟩
    | .inr hEnd =>
      have hFull : (w ++ [u]).length = σ (k + 1) - σ k := hLen.trans hEnd
      have hEp' : Epoch (σ (k + 1)) t :=
        Eq.subst (motive := fun n => Epoch n t)
          ((congrArg (σ k + ·) hFull).trans (addSubOfLe (Nat.le_of_lt (hStrict k))))
          (traceEpoch hEpochStep hEp hTr')
      have hRet : M.le (D.storage t) (D.storage x₀) :=
        catalyticBlockReturn D hI hCancel s d (fun _ _ _ h => And.right h) hs hd hTr'
          (hReturn k x₀ (w ++ [u]) t hEp hFull hTr')
      ⟨k + 1, t, [], hEp', M.leTrans hRet hSub,
        leSubOfAddLe (hStrict (k + 1)), .nil t⟩

/-- **Catalytic Block `Gfp` Viability (`0` axioms):**
From block-boundary return (`hReturn`) and in-block borrow bound `B` (`hBorrow`) over any
`StrideGeTwo` schedule, `catalyticBlockSet` is `Closed`, every block-start state lies in eternal
`Gfp` for `guard`, and every reachable state satisfies `guard`. -/
theorem catalyticBlockGfpViability {V : Type u} {M : OrderedScale V}
    {X : Type v} {U : Type w} {Y : Type z}
    (D : DiscreteDissipative V M X U Y) (hI : Interchange M)
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    {σ : Nat → Nat} (hStride : StrideGeTwo σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x → (D.toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (s u) (D.outRate u (D.out x u)))
    (hd : ∀ x u x', (D.toProcess Allowed).step x u x' → M.le (D.inRate u (D.out x u)) (d u))
    (R B : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s))
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace (D.toProcess Allowed) x₀ w u → M.le (M.sum w d) (M.add B (M.sum w s)))
    {guard : X → Prop} (hSound : ∀ x, D.sublevel (M.add R B) x → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hSub₀ : D.sublevel R x₀) :
    Closed (D.allowedStepRel Allowed) (catalyticBlockSet D Allowed σ Epoch R) ∧
    Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x₀ ∧
    (∀ x', (∃ us, Trace (D.toProcess Allowed) x₀ us x') → guard x') :=
  have hStrict : Strict σ := hStride.strict
  have hClosed : Closed (D.allowedStepRel Allowed) (catalyticBlockSet D Allowed σ Epoch R) :=
    catalyticBlockSetClosed D hI hCancel hStrict hEpochStep s d hs hd R hReturn
  have hWithin : ∀ x, catalyticBlockSet D Allowed σ Epoch R x → guard x :=
    fun x ⟨k, x₁, w, hEp₁, hSub₁, hLt₁, hTr₁⟩ =>
      have hExc : M.le (D.storage x) (M.add (D.storage x₁) B) :=
        catalyticBlockExcursion D hI hCancel s d (fun _ _ _ h => And.right h) hs hd hTr₁
          (hBorrow k x₁ w x hEp₁ hLt₁ hTr₁)
      hSound x (M.leTrans hExc (M.addLeAdd hSub₁ (M.leRefl B)))
  have hPost : PostFixed (guardBoxOp (D.allowedStepRel Allowed) guard)
      (catalyticBlockSet D Allowed σ Epoch R) :=
    (postFixedGuardBoxOpIff (D.allowedStepRel Allowed) guard _).mpr ⟨hWithin, hClosed⟩
  have hStart : catalyticBlockSet D Allowed σ Epoch R x₀ :=
    ⟨0, x₀, [], hEp₀, hSub₀, leSubOfAddLe (hStrict 0), .nil x₀⟩
  have hGfp : Gfp (guardBoxOp (D.allowedStepRel Allowed) guard) x₀ :=
    gfpGreatest hPost x₀ hStart
  ⟨hClosed, hGfp, (gfpStepViability (D.toProcess Allowed) guard x₀).mp hGfp⟩

/-- **Network Catalytic Block `Gfp` Viability (`0` axioms):**
Applies `catalyticBlockGfpViability` to the pooled dissipative component `N.pooled hI` of any
multi-node `Network`. -/
theorem networkCatalyticBlockGfpViability {V : Type u} {M : OrderedScale V}
    {ι : Type q} {X : Type v} {U : Type w}
    (N : Network V M ι X U) (hI : Interchange M)
    (hCancel : RightCancellative M) {Allowed : X → U → Prop}
    {σ : Nat → Nat} (hStride : StrideGeTwo σ)
    {Epoch : Nat → X → Prop}
    (hEpochStep : ∀ t x u x', Epoch t x →
      ((N.pooled hI).toProcess Allowed).step x u x' → Epoch (t + 1) x')
    (s d : U → V)
    (hs : ∀ x u x', ((N.pooled hI).toProcess Allowed).step x u x' →
      M.le (s u) ((N.pooled hI).outRate u ((N.pooled hI).out x u)))
    (hd : ∀ x u x', ((N.pooled hI).toProcess Allowed).step x u x' →
      M.le ((N.pooled hI).inRate u ((N.pooled hI).out x u)) (d u))
    (R B : V)
    (hReturn : ∀ k x₀ w x', Epoch (σ k) x₀ → w.length = σ (k + 1) - σ k →
      Trace ((N.pooled hI).toProcess Allowed) x₀ w x' → M.le (M.sum w d) (M.sum w s))
    (hBorrow : ∀ k x₀ w u, Epoch (σ k) x₀ → w.length < σ (k + 1) - σ k →
      Trace ((N.pooled hI).toProcess Allowed) x₀ w u → M.le (M.sum w d) (M.add B (M.sum w s)))
    {guard : X → Prop} (hSound : ∀ x, (N.pooled hI).sublevel (M.add R B) x → guard x)
    {x₀ : X} (hEp₀ : Epoch (σ 0) x₀) (hSub₀ : (N.pooled hI).sublevel R x₀) :
    Closed ((N.pooled hI).allowedStepRel Allowed)
      (catalyticBlockSet (N.pooled hI) Allowed σ Epoch R) ∧
    Gfp (guardBoxOp ((N.pooled hI).allowedStepRel Allowed) guard) x₀ ∧
    (∀ x', (∃ us, Trace ((N.pooled hI).toProcess Allowed) x₀ us x') → guard x') :=
  catalyticBlockGfpViability (N.pooled hI) hI hCancel hStride hEpochStep s d hs hd R B
    hReturn hBorrow hSound hEp₀ hSub₀

/-! ## 4. Witness: Stride-2 Catalytic Borrow-and-Return Buffer -/

/-- Phased buffer component with borrow/return step size `B`: `u = false` borrows `B`,
`u = true` returns `B`. -/
def catBuf (B : Nat) :
    DiscreteDissipative Nat natOrderedScale (Nat × Bool) Bool Nat where
  step x u x' := match u with
    | false => x'.1 = x.1 + B ∧ x'.2 = true
    | true => x'.1 + B = x.1 ∧ x'.2 = false
  out x _ := x.1
  storage x := x.1
  inRate u _ := match u with | false => B | true => 0
  outRate u _ := match u with | false => 0 | true => B
  dissipative x u _ hStep := match u, hStep with
    | false, ⟨hLvl, _⟩ => Nat.le_of_eq (hLvl ▸ Nat.add_zero (x.1 + B))
    | true, ⟨hLvl, _⟩ => Nat.le_of_eq (hLvl.trans (Nat.add_zero x.1).symm)

/-- Phase-coupled admissibility for `catBuf B`: borrow (`false`) at phase `false`, return (`true`)
at phase `true`. -/
def catAllowed (x : Nat × Bool) (u : Bool) : Prop :=
  x.2 = u

/-- Stride-2 sampling schedule `σ₂ k = 2 * k`. -/
def strideTwo (k : Nat) : Nat := 2 * k

theorem strideTwoGeTwo : StrideGeTwo strideTwo :=
  fun k => by
    unfold strideTwo
    rw [Nat.mul_succ]
    exact Nat.le_refl _

theorem strideTwoGap (k : Nat) : strideTwo (k + 1) - strideTwo k = 2 := by
  unfold strideTwo
  rw [Nat.mul_succ, addSubCancelLeft]

private theorem mod2Add2 (n : Nat) : (n + 2) % 2 = n % 2 :=
  modAddSelf 2 (Nat.succ_pos 1) n

private theorem twoMulMod2 : ∀ k : Nat, (2 * k) % 2 = 0
  | 0 => rfl
  | k + 1 => by rw [Nat.mul_succ 2 k, mod2Add2, twoMulMod2 k]

private theorem mul2Add1Mod2 : ∀ m : Nat, (m * 2 + 1) % 2 = 1
  | 0 => rfl
  | m + 1 => by
    have hStep : (m + 1) * 2 + 1 = (m * 2 + 1) + 2 :=
      (congrArg (· + 1) (Nat.succ_mul m 2)).trans (Nat.add_right_comm (m * 2) 2 1)
    rw [hStep, mod2Add2, mul2Add1Mod2 m]

private theorem mul2Mod2 : ∀ m : Nat, (m * 2) % 2 = 0
  | 0 => rfl
  | m + 1 => by rw [Nat.succ_mul m 2, mod2Add2, mul2Mod2 m]

private theorem succMod2EqOne {t : Nat} (h0 : t % 2 = 0) : (t + 1) % 2 = 1 := by
  have hDecomp := (divModDecomp (Nat.succ_pos 1) t).1
  have hNext : t + 1 = (t / 2) * 2 + 1 := congrArg (· + 1) ((h0 ▸ hDecomp).trans (Nat.add_zero _))
  exact hNext ▸ mul2Add1Mod2 (t / 2)

private theorem succMod2EqZero {t : Nat} (h1 : t % 2 = 1) : (t + 1) % 2 = 0 := by
  have hDecomp := (divModDecomp (Nat.succ_pos 1) t).1
  have hq : t = (t / 2) * 2 + 1 := h1 ▸ hDecomp
  have hNext : t + 1 = (t / 2 + 1) * 2 :=
    calc t + 1
        = ((t / 2) * 2 + 1) + 1 := congrArg (· + 1) hq
      _ = (t / 2) * 2 + 2 := Nat.add_assoc _ 1 1
      _ = (t / 2 + 1) * 2 := (Nat.succ_mul (t / 2) 2).symm
  exact hNext ▸ mul2Mod2 (t / 2 + 1)

private theorem mod2Cases (t : Nat) : t % 2 = 0 ∨ t % 2 = 1 := by
  have hLt := (divModDecomp (Nat.succ_pos 1) t).2
  match hRem : t % 2, hLt with
  | 0, _ => exact .inl rfl
  | 1, _ => exact .inr rfl
  | n + 2, h => exact absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private theorem mod2BeqPair (t : Nat) :
    (t % 2 = 0 ∧ Nat.beq (t % 2) 0 = true ∧ Nat.beq ((t + 1) % 2) 0 = false) ∨
      (t % 2 = 1 ∧ Nat.beq (t % 2) 0 = false ∧ Nat.beq ((t + 1) % 2) 0 = true) :=
  match mod2Cases t with
  | .inl hRem =>
    have h1 : (t + 1) % 2 = 1 := succMod2EqOne hRem
    have hBeq0 : Nat.beq (t % 2) 0 = true := natBeqTrueIff.mpr hRem
    have hBeq1 : Nat.beq ((t + 1) % 2) 0 = false := by
      cases h : Nat.beq ((t + 1) % 2) 0 with
      | false => rfl
      | true => exact absurd (h1.symm.trans (natBeqTrueIff.mp h)) (succNeZero 0)
    .inl ⟨hRem, hBeq0, hBeq1⟩
  | .inr hRem =>
    have h0 : (t + 1) % 2 = 0 := succMod2EqZero hRem
    have hBeq1 : Nat.beq (t % 2) 0 = false := by
      cases h : Nat.beq (t % 2) 0 with
      | false => rfl
      | true => exact absurd (hRem.symm.trans (natBeqTrueIff.mp h)) (succNeZero 0)
    have hBeq0 : Nat.beq ((t + 1) % 2) 0 = true := natBeqTrueIff.mpr h0
    .inr ⟨hRem, hBeq1, hBeq0⟩

private theorem traceEqTwo {S : Type u} {A : Type v} {P : Process S A} {x₀ x' : S} {w : List A}
    (hLen : w.length = 2) (hTr : Trace P x₀ w x') :
    ∃ a₀ s₁ a₁, w = [a₀, a₁] ∧ P.step x₀ a₀ s₁ ∧ P.step s₁ a₁ x' := by
  cases hTr with
  | nil => exact absurd hLen (succNeZero 1).symm
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact absurd (Nat.succ.inj hLen) (succNeZero 0).symm
    | cons h₁ rest₂ =>
      cases rest₂ with
      | nil => exact ⟨_, _, _, rfl, h₀, h₁⟩
      | cons _ _ => exact absurd (Nat.succ.inj (Nat.succ.inj hLen)) (succNeZero _)

private theorem traceLtTwo {S : Type u} {A : Type v} {P : Process S A} {x₀ x' : S} {w : List A}
    (hLt : w.length < 2) (hTr : Trace P x₀ w x') :
    (w = [] ∧ x' = x₀) ∨ (∃ a₀, w = [a₀] ∧ P.step x₀ a₀ x') := by
  cases hTr with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h₀ rest₁ =>
    cases rest₁ with
    | nil => exact .inr ⟨_, rfl, h₀⟩
    | cons _ _ =>
      exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLt)) (Nat.not_succ_le_zero _)

/-- Stride-2 phase epoch for `catBuf`: even steps at phase `false`, odd steps at phase `true`. -/
def catEpoch (t : Nat) (x : Nat × Bool) : Prop :=
  (t % 2 = 0 ∧ x.2 = false) ∨ (t % 2 = 1 ∧ x.2 = true)

theorem catEpochStep (B : Nat) :
    ∀ t x u x', catEpoch t x → ((catBuf B).toProcess catAllowed).step x u x' → catEpoch (t + 1) x' :=
  fun _ _ u _ hEp ⟨hAll, hStep⟩ =>
    match hEp with
    | .inl ⟨h0, hF⟩ =>
      have hu : u = false := hAll.symm.trans hF
      match u, hu, hStep with
      | false, _, ⟨_, hT⟩ => .inr ⟨succMod2EqOne h0, hT⟩
    | .inr ⟨h1, hT⟩ =>
      have hu : u = true := hAll.symm.trans hT
      match u, hu, hStep with
      | true, _, ⟨_, hF⟩ => .inl ⟨succMod2EqZero h1, hF⟩

theorem catBufBlockReturn (B : Nat) :
    ∀ k x₀ w x', catEpoch (strideTwo k) x₀ → w.length = strideTwo (k + 1) - strideTwo k →
      Trace ((catBuf B).toProcess catAllowed) x₀ w x' →
      natOrderedScale.sum w (fun u => (catBuf B).inRate u 0) ≤
        natOrderedScale.sum w (fun u => (catBuf B).outRate u 0) :=
  fun k x₀ w x' hEp hLen hTr => by
    have hMod0 : strideTwo k % 2 = 0 := twoMulMod2 k
    have hPh0 : x₀.2 = false := match hEp with
      | .inl ⟨_, hF⟩ => hF
      | .inr ⟨h1, _⟩ => absurd (hMod0.symm.trans h1) (succNeZero 0).symm
    obtain ⟨_, _, _, rfl, h₀, h₁⟩ := traceEqTwo (hLen.trans (strideTwoGap k)) hTr
    have hu₀ : _ = false := h₀.1.symm.trans hPh0
    have hu₁ : _ = true := h₁.1.symm.trans (by
      have hs0 := h₀.2
      rw [hu₀] at hs0
      exact hs0.2)
    rw [hu₀, hu₁]
    exact Nat.le_of_eq ((Nat.add_zero B).trans (Nat.zero_add (B + 0)).symm)

theorem catBufBlockBorrow (B : Nat) :
    ∀ k x₀ w u, catEpoch (strideTwo k) x₀ → w.length < strideTwo (k + 1) - strideTwo k →
      Trace ((catBuf B).toProcess catAllowed) x₀ w u →
      natOrderedScale.sum w (fun a => (catBuf B).inRate a 0) ≤
        B + natOrderedScale.sum w (fun a => (catBuf B).outRate a 0) :=
  fun k x₀ w u hEp hLt hTr => by
    have hMod0 : strideTwo k % 2 = 0 := twoMulMod2 k
    have hPh0 : x₀.2 = false := match hEp with
      | .inl ⟨_, hF⟩ => hF
      | .inr ⟨h1, _⟩ => absurd (hMod0.symm.trans h1) (succNeZero 0).symm
    rcases traceLtTwo (strideTwoGap k ▸ hLt) hTr with ⟨rfl, rfl⟩ | ⟨_, rfl, h₀⟩
    · exact Nat.zero_le (B + 0)
    · have hu₀ : _ = false := h₀.1.symm.trans hPh0
      rw [hu₀]
      exact Nat.le_of_eq (Nat.add_zero B).symm

/-- Live infinite oscillating run `R ↔ R + B` of `(catBuf B).toProcess catAllowed`. -/
def oscRun (R B : Nat) : Run ((catBuf B).toProcess catAllowed) where
  state t := cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)
  act t := !(Nat.beq (t % 2) 0)
  step t :=
    match mod2BeqPair t with
    | .inl ⟨_, hBeq0, hBeq1⟩ => by
      show catAllowed (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0)) ∧
        (catBuf B).step (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0))
          (cond (Nat.beq ((t + 1) % 2) 0) (R, false) (R + B, true))
      rw [hBeq0, hBeq1]
      exact ⟨rfl, rfl, rfl⟩
    | .inr ⟨_, hBeq1, hBeq0⟩ => by
      show catAllowed (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0)) ∧
        (catBuf B).step (cond (Nat.beq (t % 2) 0) (R, false) (R + B, true)) (!(Nat.beq (t % 2) 0))
          (cond (Nat.beq ((t + 1) % 2) 0) (R, false) (R + B, true))
      rw [hBeq1, hBeq0]
      exact ⟨rfl, rfl, rfl⟩

/-- **Stride-2 Catalytic Borrow-and-Return Strict Separation (`0` axioms):**
For all `R, B : Nat` with `0 < B`, taking `guard x := (catBuf B).storage x ≤ R + B`:
1. 1-step neutrality fails at `(R, false)` with allowed action `false`.
2. NO storage sublevel `(catBuf B).sublevel R'` is `Closed`.
3. NO storage-only 1-step invariant `fun x => I ((catBuf B).storage x)` certifies `guard` from `(R, false)`.
4. `catalyticBlockGfpViability` certifies eternal `Gfp` and all-traces `ViabilityKernel`.
5. `oscRun R B` witnesses a live infinite run oscillating `R ↔ R + B`. -/
theorem catalyticStrideTwoStrictSeparation (R B : Nat) (hB : 0 < B) :
    let D := catBuf B
    let guard : (Nat × Bool) → Prop := fun x => D.storage x ≤ R + B
    (∃ x u, catAllowed x u ∧ D.outRate u (D.out x u) < D.inRate u (D.out x u)) ∧
    (∀ R', ¬ Closed (D.allowedStepRel catAllowed) (D.sublevel R')) ∧
    (∀ I : Nat → Prop, I (D.storage (R, false)) →
      Closed (D.allowedStepRel catAllowed) (fun x => I (D.storage x)) →
      ¬ ∀ x, I (D.storage x) → guard x) ∧
    (Gfp (guardBoxOp (D.allowedStepRel catAllowed) guard) (R, false) ∧
      ViabilityKernel (D.toProcess catAllowed) guard (R, false) ∧
      (∀ k, (oscRun R B).state (2 * k) = (R, false) ∧
            (oscRun R B).state (2 * k + 1) = (R + B, true))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨(R, false), false, rfl, hB⟩
  · intro R' hClosed
    have hStep : ((catBuf B).toProcess catAllowed).step (R', false) false (R' + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hSub : (catBuf B).sublevel R' (R' + B, true) :=
      hClosed (R', false) (Nat.le_refl R') (R' + B, true) ⟨false, hStep⟩
    exact Nat.not_lt_of_le hSub ((Nat.add_zero R') ▸ Nat.add_lt_add_left hB R')
  · intro I hIR hClosed hWithin
    have hStep1 : ((catBuf B).toProcess catAllowed).step (R, false) false (R + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hIRB : I (R + B) := hClosed (R, false) hIR (R + B, true) ⟨false, hStep1⟩
    have hStep2 : ((catBuf B).toProcess catAllowed).step (R + B, false) false (R + B + B, true) :=
      ⟨rfl, rfl, rfl⟩
    have hIR2B : I (R + B + B) := hClosed (R + B, false) hIRB (R + B + B, true) ⟨false, hStep2⟩
    have hLe : R + B + B ≤ R + B := hWithin (R + B + B, true) hIR2B
    exact Nat.not_lt_of_le hLe ((Nat.add_zero (R + B)) ▸ Nat.add_lt_add_left hB (R + B))
  · have hEp₀ : catEpoch (strideTwo 0) (R, false) := .inl ⟨rfl, rfl⟩
    have hViab := catalyticBlockGfpViability (catBuf B)
      natOrderedScaleInterchange natOrderedScaleRightCancellative
      strideTwoGeTwo (catEpochStep B)
      (fun u => (catBuf B).outRate u 0) (fun u => (catBuf B).inRate u 0)
      (fun _ _ _ _ => Nat.le_refl _) (fun _ _ _ _ => Nat.le_refl _)
      R B (catBufBlockReturn B) (catBufBlockBorrow B)
      (guard := fun x => (catBuf B).storage x ≤ R + B)
      (fun _ hx => hx) hEp₀ (Nat.le_refl R)
    refine ⟨hViab.2.1, kernelIffGfp.mpr hViab.2.1, fun k => ⟨?_, ?_⟩⟩
    · show cond (Nat.beq ((2 * k) % 2) 0) (R, false) (R + B, true) = (R, false)
      rw [natBeqTrueIff.mpr (twoMulMod2 k)]
      rfl
    · show cond (Nat.beq ((2 * k + 1) % 2) 0) (R, false) (R + B, true) = (R + B, true)
      have h1 : (2 * k + 1) % 2 = 1 := succMod2EqOne (twoMulMod2 k)
      have hBeq : Nat.beq ((2 * k + 1) % 2) 0 = false := by
        cases h : Nat.beq ((2 * k + 1) % 2) 0 with
        | false => rfl
        | true => exact absurd (h1.symm.trans (natBeqTrueIff.mp h)) (succNeZero 0)
      rw [hBeq]
      rfl

/-! ## 5. Sequential Pool Cascade Reach Upper Bound -/

namespace Cascade

/-- A predicate on `W` factors through an equivalence relation `R` (matches archived
`Learning.Training.Through`). -/
def Through {W : Type u} (R : W → W → Prop) (P : W → Prop) : Prop :=
  ∀ x y, R x y → (P x ↔ P y)

/-- Members acting in turn: member `n`'s coupling of the world (`coupling n`) and its law of
acting on its own coupling and on the list of acts before it (`law n`). -/
structure Turns (W : Type u) (O : Type v) (A : Type w) where
  coupling : Nat → W → O
  law : Nat → O → List A → A

namespace Turns

variable {W : Type u} {O : Type v} {A : Type w} (T : Turns W O A)

/-- The acts of the first `n` members in a world, in turn. -/
def acts (w : W) : Nat → List A
  | 0 => []
  | n + 1 => acts w n ++ [T.law n (T.coupling n w) (acts w n)]

/-- Member `n`'s act in a world. -/
def act (w : W) (n : Nat) : A := T.law n (T.coupling n w) (T.acts w n)

/-- From member `k` on, every member acts alike whatever its own coupling: it reads only the acts
before it (on all inputs of `law`, including unreached histories). -/
def ReadsOnlyActsFrom (k : Nat) : Prop :=
  ∀ n, k ≤ n → ∀ o o' (before : List A), T.law n o before = T.law n o' before

/-- Two worlds alike through the couplings of the members before `k`. -/
def AlikeBefore (k : Nat) (w w' : W) : Prop :=
  ∀ j, j < k → T.coupling j w = T.coupling j w'

/-- From member `k` on, each member's law gives the same act on `w`'s coupling as on `w'`'s at
the history `w` reaches. -/
def LawAlikeStep (k : Nat) (w w' : W) : Prop :=
  ∀ n, k ≤ n → T.law n (T.coupling n w) (T.acts w n) = T.law n (T.coupling n w') (T.acts w n)

theorem lawAlikeStepOfFrom {k : Nat} (cascade : T.ReadsOnlyActsFrom k) (w w' : W) :
    T.LawAlikeStep k w w' :=
  fun n late => cascade n late (T.coupling n w) (T.coupling n w') (T.acts w n)

theorem lawAlikeStep {k : Nat} {w w' : W} (along : T.LawAlikeStep k w w')
    (alike : T.AlikeBefore k w w') {n : Nat} (before : T.acts w n = T.acts w' n) :
    T.law n (T.coupling n w) (T.acts w n) = T.law n (T.coupling n w') (T.acts w' n) :=
  match Nat.decLt n k with
  | isTrue early => congr (congrArg (T.law n) (alike n early)) before
  | isFalse late =>
    (along n (Nat.le_of_not_lt late)).trans (congrArg (T.law n (T.coupling n w')) before)

theorem actsAlikeStep {k : Nat} {w w' : W} (along : T.LawAlikeStep k w w')
    (alike : T.AlikeBefore k w w') : ∀ n, T.acts w n = T.acts w' n
  | 0 => rfl
  | n + 1 =>
    have before := actsAlikeStep along alike n
    show T.acts w n ++ [T.law n (T.coupling n w) (T.acts w n)] =
        T.acts w' n ++ [T.law n (T.coupling n w') (T.acts w' n)] from
      congr (congrArg HAppend.hAppend before)
        (congrArg (fun a => [a]) (lawAlikeStep T along alike before))

theorem lawAlikeOfCascade {k : Nat} (cascade : T.ReadsOnlyActsFrom k) {w w' : W}
    (alike : T.AlikeBefore k w w') {n : Nat} (before : T.acts w n = T.acts w' n) :
    T.law n (T.coupling n w) (T.acts w n) = T.law n (T.coupling n w') (T.acts w' n) :=
  lawAlikeStep T (lawAlikeStepOfFrom T cascade w w') alike before

/-- **Reach stops where acts read only acts (`0` axioms):**
Where every member from `k` on reads only the acts before it, two worlds alike through the first
`k` couplings give the same acts to every number of members. -/
theorem actsAlikeOfCascade {k : Nat} (cascade : T.ReadsOnlyActsFrom k) {w w' : W}
    (alike : T.AlikeBefore k w w') : ∀ n, T.acts w n = T.acts w' n :=
  actsAlikeStep T (lawAlikeStepOfFrom T cascade w w') alike

/-- Every member's act, in a cascade from `k`, is alike across worlds alike before `k`. -/
theorem actAlikeOfCascade {k : Nat} (cascade : T.ReadsOnlyActsFrom k) {w w' : W}
    (alike : T.AlikeBefore k w w') (n : Nat) : T.act w n = T.act w' n :=
  lawAlikeOfCascade T cascade alike (actsAlikeOfCascade T cascade alike n)

/-- **A selection through the acts is a selection through the first `k` couplings.** -/
theorem cascadeThrough {k : Nat} (cascade : T.ReadsOnlyActsFrom k) (N : Nat)
    (select : List A → Prop) :
    Through (T.AlikeBefore k) (fun w => select (T.acts w N)) :=
  fun _ _ alike =>
    show select (T.acts _ N) ↔ select (T.acts _ N) from
      (actsAlikeOfCascade T cascade alike N) ▸ Iff.rfl

/-- **A distinction in the law gives distinct acts at a shared history.** -/
theorem separatesAt {w w' : W} {n : Nat} (before : T.acts w n = T.acts w' n) :
    T.act w n ≠ T.act w' n ↔
      T.law n (T.coupling n w) (T.acts w n) ≠ T.law n (T.coupling n w') (T.acts w n) :=
  ⟨fun apart same => apart (same.trans (congrArg (T.law n (T.coupling n w')) before)),
   fun apart same => apart (same.trans (congrArg (T.law n (T.coupling n w')) before.symm))⟩

namespace Copying

variable {W : Type u} {O : Type v}

/-- The first member acts on its own coupling; every later member copies the first act before
it, or gives `fallback` where it hears none. -/
def turns (coupling : Nat → W → O) (fallback : O) : Turns W O O where
  coupling := coupling
  law := fun n o before => match n, before with
    | 0, _ => o
    | _ + 1, first :: _ => first
    | _ + 1, [] => fallback

/-- Copying is a cascade from the second member. -/
theorem readsOnlyActs (coupling : Nat → W → O) (fallback : O) :
    (turns coupling fallback).ReadsOnlyActsFrom 1 :=
  fun n late _ _ before => match n, late, before with
    | 0, late, _ => (Nat.not_succ_le_zero 0 late).elim
    | _ + 1, _, _ :: _ => rfl
    | _ + 1, _, [] => rfl

/-- **Copying reaches only the first member.** -/
theorem reachesFirstOnly (coupling : Nat → W → O) (fallback : O) {w w' : W}
    (first : coupling 0 w = coupling 0 w') (n : Nat) :
    (turns coupling fallback).act w n = (turns coupling fallback).act w' n :=
  actAlikeOfCascade (turns coupling fallback) (readsOnlyActs coupling fallback)
    (fun j before => match j, before with
      | 0, _ => first
      | _ + 1, before => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ before)).elim) n

end Copying

end Turns

end Cascade

end Dao.Core.Dissipation.CatalyticBlock
