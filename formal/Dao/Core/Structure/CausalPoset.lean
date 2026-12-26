import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Structure.ZiOperator
import Dao.Core.Structure.CoveringAndGluing

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Async Causal Event Nets (`先`/`隔`) & Simultaneous Feedback (`互饲`)

**Main theorem.** `spacelikeMutationPreservesReadout`: changing only an event spacelike to `e`
leaves every readout depending solely on the past causal cone of `e` unchanged.
**Main theorem.** `discreteSmallGainUniformBound`: under the coupled gain bounds of
`IntGainFeedback`, `(d * d - n₁ * n₂) * u₁ ≤ d * (d * c₁ + n₁ * c₂)`.

Constructive `Init`-only core formalization for Wave 1 operators:
1. **Partial-Order Causal Event Net (`先` `prec` / `隔` `Spacelike`):**
   - `CausalEventNet`, strict partial order asymmetry `precAsymm`, inductive `CausalChain`
     with length and concatenation (`causalChainLenAppend`, `causalChainImpliesPrec`),
     and `spacelikeNoCausalChain`.
   - Past-cone locality (`PastCone`, `ConeLocalReadout`, `spacelikeMutationPreservesReadout`),
     two joined chains stay within any bound on all chains (`properTimeReverseTriangle`, a discrete
     form of the reverse triangle inequality), the example `0 ≺ 1 ≺ 2` in which `0` and `2` are not
     spacelike (`hiddenCausalPathRefutesSpacelike`),
     and disjoint-footprint commutativity (`spacelikeDisjointFootprintsCommute`).
2. **Simultaneous Feedback (`互饲`): a Small-Gain Bound & One Doubling Sequence:**
   - `discreteSmallGainUniformBound`: if `n₁ * n₂ < d * d` and the two coupled bounds of
     `IntGainFeedback` hold, then `(d * d - n₁ * n₂) * u₁ ≤ d * (d * c₁ + n₁ * c₂)`.
   - `doublingFeedbackEscapes`: the sequence `1, 2, 4, …` passes every bound `R`. This is
     one example. No theorem here treats a general loop gain above `1`.
3. **Write Frames:**
   - `ziWriteIsolatedOfFramedActions`: framed actions whose write sets lie in the causal scope are
     `ZiOperator.ZiWriteIsolated`.
   - `frameLawEquivModularAndZi`: for a modular system whose passive step leaves every channel
     unchanged, surgical steps leave channels outside the mask unchanged iff the system is both
     `ZiWriteIsolated` and `SurgicalIntervention.ModularWriteIsolated`.

All definitions and theorems are `Init`-only, written without `deriving Repr` or wildcard match
arms.
-/

namespace Dao.Core.Structure.CausalPoset

open Dao.Core.Kernel.Arithmetic

universe u v w

/-! ## 1. Partial-Order Causal Event Net (`先` / `隔`) -/

/-- Strict partial order on causal events representing directed causal precedence (`先`). -/
structure CausalEventNet (Evt : Type u) where
  prec : Evt → Evt → Prop
  precIrrefl : ∀ e : Evt, ¬ prec e e
  precTrans : ∀ {a b c : Evt}, prec a b → prec b c → prec a c

/-- Strict causal precedence is asymmetric (`0` axioms). -/
theorem precAsymm {Evt : Type u} (net : CausalEventNet Evt) {a b : Evt}
    (hab : net.prec a b) : ¬ net.prec b a :=
  fun hba => net.precIrrefl a (net.precTrans hab hba)

/-- Spacelike concurrency (`隔`): two distinct events with no causal precedence either way. -/
def Spacelike {Evt : Type u} (net : CausalEventNet Evt) (e₁ e₂ : Evt) : Prop :=
  e₁ ≠ e₂ ∧ ¬ net.prec e₁ e₂ ∧ ¬ net.prec e₂ e₁

/-- Symmetry of spacelike separation (`0` axioms). -/
theorem spacelikeSymm {Evt : Type u} (net : CausalEventNet Evt) {e₁ e₂ : Evt}
    (h : Spacelike net e₁ e₂) : Spacelike net e₂ e₁ :=
  ⟨fun hEq => h.1 hEq.symm, h.2.2, h.2.1⟩

/-- Directed finite causal chain `x ≺ ... ≺ y` inside a `CausalEventNet`. -/
inductive CausalChain {Evt : Type u} (net : CausalEventNet Evt) : Evt → Evt → Type u where
  | step : {x y : Evt} → net.prec x y → CausalChain net x y
  | cons : {x w y : Evt} → net.prec x w → CausalChain net w y → CausalChain net x y

/-- Step count (discrete causal path length) of a `CausalChain`. -/
def CausalChain.len {Evt : Type u} {net : CausalEventNet Evt} :
    {x y : Evt} → CausalChain net x y → Nat
  | _, _, .step _ => 1
  | _, _, .cons _ rest => 1 + rest.len

/-- Concatenation of two adjacent causal chains `x ≺* y` and `y ≺* z`. -/
def CausalChain.append {Evt : Type u} {net : CausalEventNet Evt} :
    {x y z : Evt} → CausalChain net x y → CausalChain net y z → CausalChain net x z
  | _, _, _, .step hxy, c₂ => .cons hxy c₂
  | _, _, _, .cons hxw rest, c₂ => .cons hxw (rest.append c₂)

/-- Chain concatenation adds path lengths (`0` axioms). -/
theorem causalChainLenAppend {Evt : Type u} {net : CausalEventNet Evt} :
    ∀ {x y z : Evt} (c₁ : CausalChain net x y) (c₂ : CausalChain net y z),
      (c₁.append c₂).len = c₁.len + c₂.len
  | _, _, _, .step _, _ => rfl
  | _, _, _, .cons _ rest, c₂ =>
    (congrArg (1 + ·) (causalChainLenAppend rest c₂)).trans (Nat.add_assoc 1 rest.len c₂.len).symm

/-- Every `CausalChain` witnesses direct causal precedence `net.prec x y` (`0` axioms). -/
theorem causalChainImpliesPrec {Evt : Type u} {net : CausalEventNet Evt} :
    ∀ {x y : Evt}, CausalChain net x y → net.prec x y
  | _, _, .step hxy => hxy
  | _, _, .cons hxw rest => net.precTrans hxw (causalChainImpliesPrec rest)

/-- **`P1` Obstruction (`spacelikeNoCausalChain`):**
no causal chain can connect two spacelike-separated events (`0` axioms). -/
@[pillar P1 obstruction]
theorem spacelikeNoCausalChain {Evt : Type u} (net : CausalEventNet Evt) {x y : Evt}
    (hSp : Spacelike net x y) (ch : CausalChain net x y) : False :=
  hSp.2.1 (causalChainImpliesPrec ch)

/-- Causal past light cone of event `e`: events causally preceding `e`, or `e` itself. -/
def PastCone {Evt : Type u} (net : CausalEventNet Evt) (e u : Evt) : Prop :=
  net.prec u e ∨ u = e

/-- A readout functional on event-indexed states is cone-local at `e` if it depends only
on states inside `PastCone net e`. -/
def ConeLocalReadout {Evt : Type u} {Val : Type v} {Obs : Type w}
    (net : CausalEventNet Evt) (e : Evt) (readout : (Evt → Val) → Obs) : Prop :=
  ∀ σ₁ σ₂ : Evt → Val, (∀ u : Evt, PastCone net e u → σ₁ u = σ₂ u) → readout σ₁ = readout σ₂

/-- Modifying only an event spacelike to `e` leaves any cone-local readout at `e` invariant (`0` axioms). -/
theorem spacelikeMutationPreservesReadout {Evt : Type u} {Val : Type v} {Obs : Type w}
    (net : CausalEventNet Evt) {src e : Evt} (hSp : Spacelike net src e)
    (readout : (Evt → Val) → Obs) (hLocal : ConeLocalReadout net e readout)
    (σ₁ σ₂ : Evt → Val) (hSameOther : ∀ u : Evt, u ≠ src → σ₁ u = σ₂ u) :
    readout σ₁ = readout σ₂ := by
  apply hLocal σ₁ σ₂
  intro u huCone
  cases huCone with
  | inl huPrec =>
    apply hSameOther u
    intro huEq
    exact hSp.2.1 (huEq ▸ huPrec)
  | inr huEq =>
    apply hSameOther u
    intro hUSrc
    exact hSp.1 (hUSrc.symm.trans huEq)

/-- Maximal discrete chain length bound (discrete proper-time upper bound) between `x` and `y`. -/
def MaxChainBound {Evt : Type u} (net : CausalEventNet Evt) (x y : Evt) (bound : Nat) : Prop :=
  ∀ c : CausalChain net x y, c.len ≤ bound

/-- **`P2` Construction (`properTimeReverseTriangle`):**
if every chain from `x` to `y` has length at most `bound`, then a chain from `x` to `w` followed by
a chain from `w` to `y` has total length at most `bound`. This is a discrete form of the reverse
triangle inequality; a longest chain is not assumed or shown to exist. -/
@[pillar P2 construction]
theorem properTimeReverseTriangle {Evt : Type u} (net : CausalEventNet Evt)
    {x w y : Evt} {bound : Nat}
    (c₁ : CausalChain net x w) (c₂ : CausalChain net w y)
    (hBound : MaxChainBound net x y bound) :
    c₁.len + c₂.len ≤ bound := by
  have hLe : (c₁.append c₂).len ≤ bound := hBound (c₁.append c₂)
  exact (causalChainLenAppend c₁ c₂).symm ▸ hLe

/-- Concrete `Nat` precedence event net `(i < j)` witnessing hidden multi-hop refutation of `Spacelike`. -/
def natOrderEventNet : CausalEventNet Nat where
  prec a b := a + 1 ≤ b
  precIrrefl e h := Nat.not_succ_le_self e h
  precTrans hab hbc := Nat.le_trans (Nat.le_succ_of_le hab) hbc

/-- Concrete 3-event witness `(0 ≺ 1 ≺ 2)`: a hidden 2-hop causal path refutes claimed spacelike separation (`0` axioms). -/
theorem hiddenCausalPathRefutesSpacelike :
    ¬ Spacelike natOrderEventNet 0 2 := by
  have h01 : natOrderEventNet.prec 0 1 := Nat.le_refl 1
  have h12 : natOrderEventNet.prec 1 2 := Nat.le_refl 2
  have ch02 : CausalChain natOrderEventNet 0 2 := CausalChain.cons h01 (CausalChain.step h12)
  exact fun hSp => spacelikeNoCausalChain natOrderEventNet hSp ch02

/-- Concrete proper-time witness on `0 ≺ 1 ≺ 2` with `MaxChainBound = 2`. -/
theorem natOrderWitnessChainBound : MaxChainBound natOrderEventNet 0 2 2 := by
  intro c
  cases c with
  | step _ => exact Nat.le_succ 1
  | @cons _ w _ h0w rest =>
    cases rest with
    | step _ => exact Nat.le_refl 2
    | @cons _ w₂ _ hww₂ rest₂ =>
      have hw1 : 1 ≤ w := h0w
      have hw₂ : 2 ≤ w₂ := Nat.le_trans (Nat.succ_le_succ hw1) hww₂
      have hTwoSucc : 3 ≤ 2 := Nat.le_trans (Nat.succ_le_succ hw₂) (causalChainImpliesPrec rest₂)
      exact absurd hTwoSucc (Nat.not_succ_le_self 2)

/-- Framed channel action explicitly declaring its read and write channel footprints. -/
structure FramedAction (Chan : Type v) (Val : Type w) where
  readMem : Chan → Bool
  writeMem : Chan → Bool
  exec : (Chan → Val) → Chan → Val
  writesOnly : ∀ (σ : Chan → Val) (c : Chan), writeMem c = false → exec σ c = σ c
  readsOnly : ∀ (σ₁ σ₂ : Chan → Val),
    (∀ r : Chan, readMem r = true → σ₁ r = σ₂ r) →
    ∀ c : Chan, writeMem c = true → exec σ₁ c = exec σ₂ c

/-- Two framed actions are spacelike-isolated (`隔`) when their write footprints are disjoint
and neither writes into any channel read by the other. -/
def SpacelikeActions {Chan : Type v} {Val : Type w}
    (a₁ a₂ : FramedAction Chan Val) : Prop :=
  (∀ c : Chan, a₁.writeMem c = true → a₂.writeMem c = true → False) ∧
  (∀ c : Chan, a₁.writeMem c = true → a₂.readMem c = true → False) ∧
  (∀ c : Chan, a₂.writeMem c = true → a₁.readMem c = true → False)

/-- **`P3` Construction (`spacelikeDisjointFootprintsCommute`):**
any two spacelike-isolated framed actions strictly commute pointwise across all channels (`0` axioms). -/
@[pillar P3 construction]
theorem spacelikeDisjointFootprintsCommute {Chan : Type v} {Val : Type w}
    (a₁ a₂ : FramedAction Chan Val) (hSp : SpacelikeActions a₁ a₂)
    (σ : Chan → Val) (c : Chan) :
    a₂.exec (a₁.exec σ) c = a₁.exec (a₂.exec σ) c := by
  cases hw1 : a₁.writeMem c with
  | true =>
    have hw2 : a₂.writeMem c = false := by
      cases h2 : a₂.writeMem c with
      | false => rfl
      | true => exact False.elim (hSp.1 c hw1 h2)
    have hLhs : a₂.exec (a₁.exec σ) c = a₁.exec σ c :=
      a₂.writesOnly (a₁.exec σ) c hw2
    have hRhs : a₁.exec (a₂.exec σ) c = a₁.exec σ c := by
      apply a₁.readsOnly (a₂.exec σ) σ
      intro r hrRead
      have h2r : a₂.writeMem r = false := by
        cases hwr : a₂.writeMem r with
        | false => rfl
        | true => exact False.elim (hSp.2.2 r hwr hrRead)
      exact a₂.writesOnly σ r h2r
      exact hw1
    exact hLhs.trans hRhs.symm
  | false =>
    cases hw2 : a₂.writeMem c with
    | true =>
      have hLhs : a₂.exec (a₁.exec σ) c = a₂.exec σ c := by
        apply a₂.readsOnly (a₁.exec σ) σ
        intro r hrRead
        have h1r : a₁.writeMem r = false := by
          cases hwr : a₁.writeMem r with
          | false => rfl
          | true => exact False.elim (hSp.2.1 r hwr hrRead)
        exact a₁.writesOnly σ r h1r
        exact hw2
      have hRhs : a₁.exec (a₂.exec σ) c = a₂.exec σ c :=
        a₁.writesOnly (a₂.exec σ) c hw1
      exact hLhs.trans hRhs.symm
    | false =>
      have h1 : a₂.exec (a₁.exec σ) c = a₁.exec σ c := a₂.writesOnly (a₁.exec σ) c hw2
      have h2 : a₁.exec σ c = σ c := a₁.writesOnly σ c hw1
      have h3 : a₁.exec (a₂.exec σ) c = a₂.exec σ c := a₁.writesOnly (a₂.exec σ) c hw1
      have h4 : a₂.exec σ c = σ c := a₂.writesOnly σ c hw2
      exact (h1.trans h2).trans (h3.trans h4).symm

/-! ## 2. Simultaneous Algebraic Feedback (`互饲`): Small-Gain Bound & a Doubling Sequence -/

/-- Two-channel simultaneous algebraic feedback (`互饲`) with rational-scaled integer bounds:
`d * u₁ ≤ n₁ * u₂ + d * c₁` and `d * u₂ ≤ n₂ * u₁ + d * c₂` under small-gain `n₁ * n₂ < d * d`. -/
structure IntGainFeedback where
  d : Nat
  n₁ : Nat
  n₂ : Nat
  c₁ : Nat
  c₂ : Nat
  u₁ : Nat
  u₂ : Nat
  smallGain : n₁ * n₂ < d * d
  bound1 : d * u₁ ≤ n₁ * u₂ + d * c₁
  bound2 : d * u₂ ≤ n₂ * u₁ + d * c₂

private theorem addMulNat (a b c : Nat) : (a + b) * c = a * c + b * c :=
  ((Nat.mul_comm (a + b) c).trans (Nat.mul_add c a b)).trans
    ((congrArg (· + c * b) (Nat.mul_comm c a)).trans (congrArg (a * c + ·) (Nat.mul_comm c b)))

private theorem mulAssocNat (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a * b) (mulAssocNat a b c)).trans (Nat.mul_add a (b * c) b).symm

/-- **`P2` Construction (`discreteSmallGainUniformBound`):**
under `n₁ * n₂ < d * d`, simultaneous algebraic feedback admits an explicit uniform
a-priori upper bound on `u₁` (`0` axioms). -/
@[pillar P2 construction]
theorem discreteSmallGainUniformBound (fb : IntGainFeedback) :
    (fb.d * fb.d - fb.n₁ * fb.n₂) * fb.u₁ ≤ fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂) := by
  have hStep1 : fb.d * (fb.d * fb.u₁) ≤ fb.d * (fb.n₁ * fb.u₂ + fb.d * fb.c₁) :=
    Nat.mul_le_mul_left fb.d fb.bound1
  have hStep1Expand : fb.d * (fb.n₁ * fb.u₂ + fb.d * fb.c₁) =
      fb.n₁ * (fb.d * fb.u₂) + fb.d * (fb.d * fb.c₁) := by
    have hDist := Nat.mul_add fb.d (fb.n₁ * fb.u₂) (fb.d * fb.c₁)
    have hAssoc1 := (mulAssocNat fb.d fb.n₁ fb.u₂).symm
    have hComm := congrArg (· * fb.u₂) (Nat.mul_comm fb.d fb.n₁)
    have hAssoc2 := mulAssocNat fb.n₁ fb.d fb.u₂
    exact hDist.trans (congrArg (· + fb.d * (fb.d * fb.c₁)) ((hAssoc1.trans hComm).trans hAssoc2))
  have hStep2Mul : fb.n₁ * (fb.d * fb.u₂) ≤ fb.n₁ * (fb.n₂ * fb.u₁ + fb.d * fb.c₂) :=
    Nat.mul_le_mul_left fb.n₁ fb.bound2
  have hStep2Expand : fb.n₁ * (fb.n₂ * fb.u₁ + fb.d * fb.c₂) =
      (fb.n₁ * fb.n₂) * fb.u₁ + fb.n₁ * (fb.d * fb.c₂) :=
    (Nat.mul_add fb.n₁ (fb.n₂ * fb.u₁) (fb.d * fb.c₂)).trans
      (congrArg (· + fb.n₁ * (fb.d * fb.c₂)) (mulAssocNat fb.n₁ fb.n₂ fb.u₁).symm)
  have hBoundMul : (fb.d * fb.d) * fb.u₁ ≤
      (fb.n₁ * fb.n₂) * fb.u₁ + fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂) := by
    have hLhsEq : (fb.d * fb.d) * fb.u₁ = fb.d * (fb.d * fb.u₁) :=
      mulAssocNat fb.d fb.d fb.u₁
    have hCombined1 : fb.d * (fb.d * fb.u₁) ≤
        fb.n₁ * (fb.d * fb.u₂) + fb.d * (fb.d * fb.c₁) :=
      hStep1Expand ▸ hStep1
    have hCombined2 : fb.n₁ * (fb.d * fb.u₂) + fb.d * (fb.d * fb.c₁) ≤
        ((fb.n₁ * fb.n₂) * fb.u₁ + fb.n₁ * (fb.d * fb.c₂)) + fb.d * (fb.d * fb.c₁) :=
      Nat.add_le_add_right (hStep2Expand ▸ hStep2Mul) (fb.d * (fb.d * fb.c₁))
    have hRhsSwap : ((fb.n₁ * fb.n₂) * fb.u₁ + fb.n₁ * (fb.d * fb.c₂)) + fb.d * (fb.d * fb.c₁) =
        (fb.n₁ * fb.n₂) * fb.u₁ + fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂) := by
      have hAssoc := Nat.add_assoc ((fb.n₁ * fb.n₂) * fb.u₁) (fb.n₁ * (fb.d * fb.c₂)) (fb.d * (fb.d * fb.c₁))
      have hComm := Nat.add_comm (fb.n₁ * (fb.d * fb.c₂)) (fb.d * (fb.d * fb.c₁))
      have hDN1 := (mulAssocNat fb.n₁ fb.d fb.c₂).symm.trans
        ((congrArg (· * fb.c₂) (Nat.mul_comm fb.n₁ fb.d)).trans (mulAssocNat fb.d fb.n₁ fb.c₂))
      have hFactor := (Nat.mul_add fb.d (fb.d * fb.c₁) (fb.n₁ * fb.c₂)).symm
      exact hAssoc.trans (congrArg ((fb.n₁ * fb.n₂) * fb.u₁ + ·)
        ((hComm.trans (congrArg (fb.d * (fb.d * fb.c₁) + ·) hDN1)).trans hFactor))
    exact hLhsEq ▸ (hRhsSwap ▸ Nat.le_trans hCombined1 hCombined2)
  have hDiffSum : (fb.d * fb.d - fb.n₁ * fb.n₂) + fb.n₁ * fb.n₂ = fb.d * fb.d :=
    subAddCancel (Nat.le_of_lt fb.smallGain)
  have hSplitLhs : (fb.d * fb.d - fb.n₁ * fb.n₂) * fb.u₁ + (fb.n₁ * fb.n₂) * fb.u₁ =
      (fb.d * fb.d) * fb.u₁ :=
    (addMulNat (fb.d * fb.d - fb.n₁ * fb.n₂) (fb.n₁ * fb.n₂) fb.u₁).symm.trans
      (congrArg (· * fb.u₁) hDiffSum)
  have hAdded : (fb.d * fb.d - fb.n₁ * fb.n₂) * fb.u₁ + (fb.n₁ * fb.n₂) * fb.u₁ ≤
      fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂) + (fb.n₁ * fb.n₂) * fb.u₁ :=
    Nat.le_trans (hSplitLhs ▸ hBoundMul)
      (Nat.le_of_eq (Nat.add_comm ((fb.n₁ * fb.n₂) * fb.u₁) (fb.d * (fb.d * fb.c₁ + fb.n₁ * fb.c₂))))
  exact leOfAddLeAddRight ((fb.n₁ * fb.n₂) * fb.u₁) hAdded

/-- Feedback doubling trajectory `x_{t+1} = 2 * x_t` (`x_0 = 1`) modeling gain `> 1`. -/
def expFeedbackState : Nat → Nat
  | 0 => 1
  | t + 1 => 2 * expFeedbackState t

theorem expFeedbackPos : ∀ t : Nat, 1 ≤ expFeedbackState t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.le_trans (expFeedbackPos t) (Nat.le_mul_of_pos_left (expFeedbackState t) (Nat.succ_pos 1))

theorem expFeedbackStrictMonoIdx : ∀ t : Nat, t < expFeedbackState t
  | 0 => Nat.le_refl 1
  | t + 1 => by
    have ih := expFeedbackStrictMonoIdx t
    have hPos := expFeedbackPos t
    have h1 : t + 1 ≤ expFeedbackState t := ih
    have h2 : expFeedbackState t + 1 ≤ expFeedbackState t + expFeedbackState t :=
      Nat.add_le_add_left hPos (expFeedbackState t)
    have hDouble : expFeedbackState t + expFeedbackState t = 2 * expFeedbackState t := by
      have hOne := (Nat.one_mul (expFeedbackState t)).symm
      have hLeft := congrArg (· + 1 * expFeedbackState t) hOne
      have hRight := congrArg (expFeedbackState t + ·) hOne
      have hDist := (addMulNat 1 1 (expFeedbackState t)).symm
      exact hRight.trans (hLeft.trans hDist)
    exact Nat.le_trans (Nat.le_trans (Nat.succ_le_succ h1) h2) (Nat.le_of_eq hDouble)

/-- **`P2` Obstruction (`doublingFeedbackEscapes`):**
the doubling sequence `expFeedbackState` (`1, 2, 4, …`) passes every bound `R`. It is one example
of a loop with gain above `1`; other gains and the system `IntGainFeedback` are not treated. -/
@[pillar P2 obstruction]
theorem doublingFeedbackEscapes :
    ∀ R : Nat, ∃ t : Nat, R < expFeedbackState t :=
  fun R => ⟨R, expFeedbackStrictMonoIdx R⟩

/-! ## 3. Write Frames (`FramedAction`, `ZiWriteIsolated`, `ModularWriteIsolated`) -/

/-- View a channel-indexed family of `FramedAction`s as a `ZiOperator.ZiModularChannels` interface
acting on channel assignments `Chan → Val`. -/
def ziChannelsOfFramedActions {Chan : Type v} {Val : Type w} {Act : Type u}
    (act : Chan → Act → FramedAction Chan Val)
    (CausalScope : Chan → Chan → Prop) (hRefl : ∀ c, CausalScope c c) :
    Dao.Core.Structure.ZiOperator.ZiModularChannels (Chan → Val) Chan Val Act where
  readChan c σ := σ c
  intervene c a σ := (act c a).exec σ
  causalScope := CausalScope
  scopeRefl := hRefl

/-- A channel-indexed `FramedAction` family is `ZiOperator.ZiWriteIsolated` iff every action
preserves channels outside `CausalScope` (`0` axioms). -/
theorem framedActionsZiWriteIsolatedIff {Chan : Type v} {Val : Type w} {Act : Type u}
    (act : Chan → Act → FramedAction Chan Val)
    (CausalScope : Chan → Chan → Prop) (hRefl : ∀ c, CausalScope c c) :
    Dao.Core.Structure.ZiOperator.ZiWriteIsolated (ziChannelsOfFramedActions act CausalScope hRefl) ↔
      ∀ (c₁ c₂ : Chan) (a : Act) (σ : Chan → Val),
        ¬ CausalScope c₁ c₂ → (act c₁ a).exec σ c₂ = σ c₂ :=
  Iff.rfl

/-- Whenever every `(act c₁ a).writeMem` footprint lies inside `CausalScope c₁`,
`FramedAction.writesOnly` directly induces `ZiOperator.ZiWriteIsolated` (`0` axioms). -/
theorem ziWriteIsolatedOfFramedActions {Chan : Type v} {Val : Type w} {Act : Type u}
    (act : Chan → Act → FramedAction Chan Val)
    (CausalScope : Chan → Chan → Prop) (hRefl : ∀ c, CausalScope c c)
    (hScope : ∀ c₁ c₂ a, (act c₁ a).writeMem c₂ = true → CausalScope c₁ c₂) :
    Dao.Core.Structure.ZiOperator.ZiWriteIsolated (ziChannelsOfFramedActions act CausalScope hRefl) := by
  intro c₁ c₂ a σ hNot
  have hw : (act c₁ a).writeMem c₂ = false := by
    cases h : (act c₁ a).writeMem c₂ with
    | false => rfl
    | true => exact False.elim (hNot (hScope c₁ c₂ a h))
  exact (act c₁ a).writesOnly σ c₂ hw

/-- Write frames of a modular system. Premise `hPassiveId`: the passive step leaves every channel
unchanged. Then "a surgical step with an admitted mechanism (`I₀`) leaves every channel outside
`writeMask` unchanged" holds iff the system is both `ZiOperator.ZiWriteIsolated` and
`SurgicalIntervention.ModularWriteIsolated`. -/
theorem frameLawEquivModularAndZi
    {Chan : Type v} {Val : Type w} {Mech : Type u}
    (M : Dao.Core.Structure.SurgicalIntervention.ModularSystem (Chan → Val) Chan (fun _ => Val) Mech)
    (sys : Chan → Mech) (I₀ : Mech → Prop)
    (writeMask : Chan → Chan → Bool) (hRefl : ∀ c, writeMask c c = true)
    (hPassiveId : ∀ j σ,
      M.channel j (Dao.Core.Structure.SurgicalIntervention.passiveStep M sys σ) = M.channel j σ) :
    (∀ (i j : Chan) (m' : Mech) (σ : Chan → Val),
      I₀ m' → writeMask i j = false →
      M.channel j (Dao.Core.Structure.SurgicalIntervention.doStep M sys i m' σ) = M.channel j σ) ↔
    Dao.Core.Structure.ZiOperator.ZiWriteIsolated
      (Dao.Core.Structure.CoveringAndGluing.ziChannelsOfModular
        M sys (fun c₁ c₂ => writeMask c₁ c₂ = true) hRefl I₀) ∧
    Dao.Core.Structure.SurgicalIntervention.ModularWriteIsolated
      M sys (fun c₁ c₂ => writeMask c₁ c₂ = true) (fun _ m' => I₀ m') := by
  have hModIff := Dao.Core.Structure.CoveringAndGluing.ziWriteIsolatedIffModularWriteIsolated
    M sys (fun c₁ c₂ => writeMask c₁ c₂ = true) hRefl I₀ hPassiveId
  constructor
  · intro hFrame
    have hZi : Dao.Core.Structure.ZiOperator.ZiWriteIsolated
        (Dao.Core.Structure.CoveringAndGluing.ziChannelsOfModular
          M sys (fun c₁ c₂ => writeMask c₁ c₂ = true) hRefl I₀) := by
      intro c₁ c₂ m' σ hNot
      have hFalse : writeMask c₁ c₂ = false := by
        cases h : writeMask c₁ c₂ with
        | false => rfl
        | true => exact False.elim (hNot h)
      exact hFrame c₁ c₂ m'.1 σ m'.2 hFalse
    exact ⟨hZi, hModIff.mp hZi⟩
  · intro ⟨hZi, _⟩ i j m' σ hm' hFalse
    have hNot : ¬ writeMask i j = true := fun hTrue =>
      Bool.noConfusion (hFalse.symm.trans hTrue)
    exact hZi i j ⟨m', hm'⟩ σ hNot

end Dao.Core.Structure.CausalPoset
