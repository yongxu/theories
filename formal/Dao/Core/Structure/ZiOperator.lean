import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.Openness

set_option genInjectivity false

/-!
# Cross-Scale Operator Unit (`Zi`), Write-Isolation Lift & Preimage Duality

**Main theorem.** `coupledZiWriteIsolatedLift`: when each site satisfies `ZiWriteIsolated` and
`(getSite, setSite)` obey orthogonal lens laws, `liftSiteChannels` preserves `ZiWriteIsolated` at
the macro scale.
**Main theorem.** `ziCoherenceIffYunNoSplit`: given a horizon section, `ZiMacroCoherent` holds if
and only if the preimage decomposition is `YunTearFree`.

**Proved inside this model:** `ZiModularChannels`, `Zi`, dyadic rational Zeno `2^{-(t+1)}` countermodel, `YunPreimage`, `StaticXiang`, `DynamicXiang`, `ziCoherenceIffYunNoSplit`, and vertical nested preimage factorization.

**External assumptions & scope:** Finite traces never certify eternal external reality (`验 ⊭`); persistence never entails normative values (`独 ⊭`).
-/

namespace Dao.Core.Structure.ZiOperator

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Kernel.Openness

universe u v w x y z q

/-! ## 1. `Zi` (`子`) — Cross-Scale Operator Unit, Write-Isolation Lift & Zeno Boundary -/

/-- Modular channel readout (`回读`) and surgical intervention (`施`) interface on carrier `State` (`域`).
`causalScope c₁ c₂` records whether channel `c₂` lies causally downstream of `施` on `c₁`. -/
structure ZiModularChannels (State : Type u) (Chan : Type v) (ChanVal : Type x) (Act : Type w) where
  readChan : Chan → State → ChanVal
  intervene : Chan → Act → State → State
  causalScope : Chan → Chan → Prop
  scopeRefl : ∀ c : Chan, causalScope c c

/-- Surgical write-isolation (`施` frame law): intervening on channel `c₁` leaves every
non-downstream channel readout `c₂` (`¬ causalScope c₁ c₂`) invariant. -/
def ZiWriteIsolated {State : Type u} {Chan : Type v} {ChanVal : Type x} {Act : Type w}
    (mc : ZiModularChannels State Chan ChanVal Act) : Prop :=
  ∀ (c₁ c₂ : Chan) (a : Act) (s : State),
    ¬ mc.causalScope c₁ c₂ → mc.readChan c₂ (mc.intervene c₁ a s) = mc.readChan c₂ s

/-- Lifts site-local `ZiModularChannels` across orthogonal site lenses `(getSite, setSite)` to a
macro channel interface indexed by `(Idx × Chan)`. -/
def liftSiteChannels {Idx : Type u} {MicroS : Type z} {JointS : Type v}
    {Chan : Type x} {ChanVal : Type y} {Act : Type w}
    (siteChans : Idx → ZiModularChannels MicroS Chan ChanVal Act)
    (getSite : Idx → JointS → MicroS)
    (setSite : Idx → MicroS → JointS → JointS) :
    ZiModularChannels JointS (Idx × Chan) ChanVal Act where
  readChan ic s := (siteChans ic.1).readChan ic.2 (getSite ic.1 s)
  intervene ic a s := setSite ic.1 ((siteChans ic.1).intervene ic.2 a (getSite ic.1 s)) s
  causalScope ic₁ ic₂ := ic₁.1 = ic₂.1 ∧ (siteChans ic₁.1).causalScope ic₁.2 ic₂.2
  scopeRefl ic := ⟨rfl, (siteChans ic.1).scopeRefl ic.2⟩

/-- **Cross-Scale Surgical Write-Isolation Lift (`coupledZiWriteIsolatedLift`, `0` axioms):**
When each site channel interface satisfies `ZiWriteIsolated` and `(getSite, setSite)` obey
orthogonal lens laws, `liftSiteChannels` preserves `ZiWriteIsolated` at the macro scale. -/
theorem coupledZiWriteIsolatedLift {Idx : Type u} {MicroS : Type z} {JointS : Type v}
    {Chan : Type x} {ChanVal : Type y} {Act : Type w}
    (decIdx : ∀ i₁ i₂ : Idx, Decidable (i₁ = i₂))
    (siteChans : Idx → ZiModularChannels MicroS Chan ChanVal Act)
    (getSite : Idx → JointS → MicroS)
    (setSite : Idx → MicroS → JointS → JointS)
    (hSame : ∀ (i : Idx) (m : MicroS) (s : JointS), getSite i (setSite i m s) = m)
    (hOther : ∀ (i j : Idx) (m : MicroS) (s : JointS),
      i ≠ j → getSite j (setSite i m s) = getSite j s)
    (hSiteIso : ∀ i : Idx, ZiWriteIsolated (siteChans i)) :
    ZiWriteIsolated (liftSiteChannels siteChans getSite setSite) := by
  intro ic₁ ic₂ a s hNotScope
  cases decIdx ic₁.1 ic₂.1 with
  | isTrue hEqIdx =>
    cases ic₁ with
    | mk i₁ c₁ =>
      cases ic₂ with
      | mk i₂ c₂ =>
        dsimp only at hEqIdx
        subst hEqIdx
        have hNotLocal : ¬ (siteChans i₁).causalScope c₁ c₂ :=
          fun hLoc => hNotScope ⟨rfl, hLoc⟩
        show (siteChans i₁).readChan c₂
          (getSite i₁ (setSite i₁ ((siteChans i₁).intervene c₁ a (getSite i₁ s)) s)) =
          (siteChans i₁).readChan c₂ (getSite i₁ s)
        rw [hSame i₁ ((siteChans i₁).intervene c₁ a (getSite i₁ s)) s]
        exact hSiteIso i₁ c₁ c₂ a (getSite i₁ s) hNotLocal
  | isFalse hNeIdx =>
    show (siteChans ic₂.1).readChan ic₂.2
      (getSite ic₂.1 (setSite ic₁.1 ((siteChans ic₁.1).intervene ic₁.2 a (getSite ic₁.1 s)) s)) =
      (siteChans ic₂.1).readChan ic₂.2 (getSite ic₂.1 s)
    rw [hOther ic₁.1 ic₂.1 ((siteChans ic₁.1).intervene ic₁.2 a (getSite ic₁.1 s)) s hNeIdx]

/-- **`Zi` (`子`): a process with channels, a projection to an outer view, and a ledger.**
The fields do not say that it persists: its `ViableBasin` may be empty.
Defined strictly within the Four Intrinsic Laws (`境 · 衡 · 迭 · 格`):
- `State` (`里域`) and `stratum` (`格`: `理` reflection stratum);
- `step` (`迭 · 动`) and `channels` (`迭 · 施`);
- `horizon : State → Outer` (`境`: coarse-graining projection `里域 → 表域`);
- `scale : OrderedScale V` (`迭 · 量`: `零 · 益 · 不逾`), `storage` (`储`), `supply` (`补`),
  `draw` (`耗`), and `floor` (`底`), obeying upper dissipation `后储 + 耗 不逾 前储 + 补`;
- `guard` (`衡`) bounded below by `floor`, inducing the `Gfp` persistence basin (`守`). -/
structure Zi (State : Type u) (Outer : Type y) (Act : Type w)
    (Chan : Type v) (ChanVal : Type x) (V : Type q) where
  stratum : Nat
  step : State → Act → State → Prop
  channels : ZiModularChannels State Chan ChanVal Act
  horizon : State → Outer
  scale : OrderedScale V
  storage : State → V
  supply : State → Act → V
  draw : State → Act → V
  floor : V
  guard : State → Prop
  guardFloor : ∀ s : State, guard s → scale.le floor (storage s)
  dissipativeUpper : ∀ (s : State) (a : Act) (s' : State),
    step s a s' →
      scale.le (scale.add (storage s') (draw s a)) (scale.add (storage s) (supply s a))

/-- Underlying `Unfolding.Process` of a `Zi` unit. -/
def Zi.toProcess {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) : Process State Act :=
  ⟨Z.step⟩

/-- Unlabeled one-step causal relation of `Z` (`Unfolding.stepRel Z.toProcess`). -/
def Zi.stepRel {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) : State → State → Prop :=
  Dao.Core.Kernel.Unfolding.stepRel Z.toProcess

/-- Coinductive persistence basin (`守`) of `Z`, defined via `Fixpoint.Gfp` and `guardBoxOp`. -/
def Zi.ViableBasin {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) (s : State) : Prop :=
  Gfp (guardBoxOp Z.stepRel Z.guard) s

/-- Subtraction-free reserve headroom (`余`) witness: `底 + 余 不逾 储`. -/
def Zi.HasHeadroom {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) (s : State) (r : V) : Prop :=
  Z.scale.le (Z.scale.add Z.floor r) (Z.storage s)

/-- Lower reserve-retention law (`前储 + 补 不逾 后储 + 耗`): paired with `耗 不逾 补` and
`RightCancellative`, ensures metabolic replenishment sustains `floor ≤ storage`. -/
def ZiRetentive {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) : Prop :=
  ∀ (s : State) (a : Act) (s' : State),
    Z.step s a s' →
      Z.scale.le (Z.scale.add (Z.storage s) (Z.supply s a)) (Z.scale.add (Z.storage s') (Z.draw s a))

/-- Every state reachable from `Z.ViableBasin` maintains `floor ≤ storage t`. -/
theorem ziViableBasinKeepsFloor {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) {s t : State}
    (hViable : Z.ViableBasin s) (hReach : Reach Z.toProcess s t) :
    Z.scale.le Z.floor (Z.storage t) :=
  Z.guardFloor t ((gfpStepViability Z.toProcess Z.guard s).mp hViable t hReach)

/-- Under `ZiRetentive` and `RightCancellative`, net non-deficit replenishment (`耗 不逾 补`)
preserves `floor ≤ storage` across every step. -/
theorem ziRetentiveReplenishPreservesFloor {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (hCancel : RightCancellative Z.scale)
    (hRet : ZiRetentive Z)
    {s s' : State} {a : Act}
    (hFloor : Z.scale.le Z.floor (Z.storage s))
    (hRepl : Z.scale.le (Z.draw s a) (Z.supply s a))
    (hStep : Z.step s a s') :
    Z.scale.le Z.floor (Z.storage s') := by
  have h1 : Z.scale.le (Z.scale.add Z.floor (Z.draw s a))
      (Z.scale.add (Z.storage s) (Z.supply s a)) :=
    Z.scale.addLeAdd hFloor hRepl
  have h2 : Z.scale.le (Z.scale.add Z.floor (Z.draw s a))
      (Z.scale.add (Z.storage s') (Z.draw s a)) :=
    Z.scale.leTrans h1 (hRet s a s' hStep)
  exact hCancel h2

/-! ### 1.1 Non-Zeno Exhaustion vs. Dyadic Rational Zeno `2^{-(t+1)}` Countermodel -/

private theorem natUnfedStepDrops {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x}
    (Z : Zi State Outer Act Chan ChanVal Nat)
    (hScale : Z.scale = natOrderedScale)
    (hZeroSup : ∀ s a, Z.supply s a = 0)
    (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a)
    {s s' : State} {a : Act} (hStep : Z.step s a s') :
    Z.storage s' + 1 ≤ Z.storage s := by
  have hDiss := Z.dissipativeUpper s a s' hStep
  rw [hScale] at hDiss
  change Z.storage s' + Z.draw s a ≤ Z.storage s + Z.supply s a at hDiss
  rw [hZeroSup s a, Nat.add_zero] at hDiss
  exact Nat.le_trans (Nat.add_le_add_left (hUnitDraw s a) (Z.storage s')) hDiss

private theorem natUnfedTraceBound {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x}
    (Z : Zi State Outer Act Chan ChanVal Nat)
    (hScale : Z.scale = natOrderedScale)
    (hZeroSup : ∀ s a, Z.supply s a = 0)
    (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a)
    (x : Nat → State) (a : Nat → Act)
    (hRun : ∀ t, Z.step (x t) (a t) (x (t + 1))) :
    ∀ n : Nat, Z.storage (x n) + n ≤ Z.storage (x 0)
  | 0 => Nat.le_refl (Z.storage (x 0))
  | n + 1 => by
    have ih := natUnfedTraceBound Z hScale hZeroSup hUnitDraw x a hRun n
    have hStep := natUnfedStepDrops Z hScale hZeroSup hUnitDraw (hRun n)
    have hSum : (Z.storage (x (n + 1)) + 1) + n ≤ Z.storage (x n) + n :=
      Nat.add_le_add_right hStep n
    have hAssoc : Z.storage (x (n + 1)) + (n + 1) = (Z.storage (x (n + 1)) + 1) + n := by
      rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
    rw [hAssoc]
    exact Nat.le_trans hSum ih

/-- **Non-Zeno Discrete `Nat` Exhaustion (`ziDiscreteUnfedExhausts`, P2 obstruction, `0` axioms):**
Every `Nat`-scaled `Zi` with zero supply (`supply = 0`) and discrete positive draw (`1 ≤ draw`)
halts in at most `storage (x 0) + 1` steps — no infinite unfed trajectory exists. -/
@[pillar P2 obstruction]
theorem ziDiscreteUnfedExhausts {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x}
    (Z : Zi State Outer Act Chan ChanVal Nat)
    (hScale : Z.scale = natOrderedScale)
    (hZeroSup : ∀ s a, Z.supply s a = 0)
    (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a)
    (x : Nat → State) (a : Nat → Act) :
    ¬ (∀ t : Nat, Z.step (x t) (a t) (x (t + 1))) := by
  intro hRun
  let limit := Z.storage (x 0) + 1
  have hBound := natUnfedTraceBound Z hScale hZeroSup hUnitDraw x a hRun limit
  have hLe : limit ≤ Z.storage (x limit) + limit := Nat.le_add_left limit (Z.storage (x limit))
  exact Nat.not_succ_le_self (Z.storage (x 0)) (Nat.le_trans hLe hBound)

private theorem archimedeanTraceAccumulates {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (hInter : Interchange Z.scale)
    (δ : V)
    (hZeroSup : ∀ s a, Z.supply s a = Z.scale.zero)
    (hMinDraw : ∀ s a, Z.scale.le δ (Z.draw s a))
    (x : Nat → State) (a : Nat → Act)
    (hRun : ∀ t, Z.step (x t) (a t) (x (t + 1))) :
    ∀ n : Nat, Z.scale.le (Z.scale.add (Z.storage (x n)) (Z.scale.times n δ)) (Z.storage (x 0))
  | 0 => by
    rw [OrderedScale.times, Z.scale.addZero]
    exact Z.scale.leRefl (Z.storage (x 0))
  | n + 1 => by
    have ih := archimedeanTraceAccumulates Z hInter δ hZeroSup hMinDraw x a hRun n
    have hDiss := Z.dissipativeUpper (x n) (a n) (x (n + 1)) (hRun n)
    rw [hZeroSup (x n) (a n), Z.scale.addZero] at hDiss
    have hStep : Z.scale.le (Z.scale.add (Z.storage (x (n + 1))) δ) (Z.storage (x n)) :=
      Z.scale.leTrans
        (Z.scale.addLeAdd (Z.scale.leRefl (Z.storage (x (n + 1)))) (hMinDraw (x n) (a n)))
        hDiss
    have hAdd : Z.scale.le
        (Z.scale.add (Z.scale.add (Z.storage (x (n + 1))) δ) (Z.scale.times n δ))
        (Z.scale.add (Z.storage (x n)) (Z.scale.times n δ)) :=
      Z.scale.addLeAdd hStep (Z.scale.leRefl (Z.scale.times n δ))
    have hRearr :
        Z.scale.add (Z.storage (x (n + 1))) (Z.scale.times (n + 1) δ) =
        Z.scale.add (Z.scale.add (Z.storage (x (n + 1))) δ) (Z.scale.times n δ) := by
      change Z.scale.add (Z.storage (x (n + 1))) (Z.scale.add (Z.scale.times n δ) δ) = _
      rw [Z.scale.addCommOfInterchange hInter (Z.scale.times n δ) δ]
      exact (Z.scale.addAssocOfInterchange hInter
        (Z.storage (x (n + 1))) δ (Z.scale.times n δ)).symm
    rw [hRearr]
    exact Z.scale.leTrans hAdd ih

/-- **Uniform-Step Archimedean Exhaustion on General `OrderedScale` (`0` axioms):**
On any `OrderedScale` with `Interchange` and `zero ≤ v`, if `supply = zero` and per-step draw is
uniformly bounded below by `δ` (`δ 不逾 耗`) such that `N` copies of `δ` exceed `storage x₀`,
no infinite trajectory starting at `x₀` can exist. -/
theorem ziArchimedeanUniformStepExhausts {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (hInter : Interchange Z.scale)
    (hZeroLe : ∀ v : V, Z.scale.le Z.scale.zero v)
    (δ : V) (N : Nat) (x₀ : State)
    (hZeroSup : ∀ s a, Z.supply s a = Z.scale.zero)
    (hMinDraw : ∀ s a, Z.scale.le δ (Z.draw s a))
    (hArch : ¬ Z.scale.le (Z.scale.times N δ) (Z.storage x₀))
    (x : Nat → State) (hx0 : x 0 = x₀) (a : Nat → Act) :
    ¬ (∀ t : Nat, Z.step (x t) (a t) (x (t + 1))) := by
  intro hRun
  have hAcc := archimedeanTraceAccumulates Z hInter δ hZeroSup hMinDraw x a hRun N
  have hTimesLe : Z.scale.le (Z.scale.times N δ)
      (Z.scale.add (Z.storage (x N)) (Z.scale.times N δ)) := by
    have h0 : Z.scale.le (Z.scale.add Z.scale.zero (Z.scale.times N δ))
        (Z.scale.add (Z.storage (x N)) (Z.scale.times N δ)) :=
      Z.scale.addLeAdd (hZeroLe (Z.storage (x N))) (Z.scale.leRefl (Z.scale.times N δ))
    rw [Z.scale.zeroAdd] at h0
    exact h0
  rw [hx0] at hAcc
  exact hArch (Z.scale.leTrans hTimesLe hAcc)

/-- Exact power of two `2^n` defined by structural recursion (`0` axioms, zero `HPow`). -/
def powTwo : Nat → Nat
  | 0 => 1
  | n + 1 => powTwo n + powTwo n

private theorem powTwoAdd (a : Nat) : ∀ b : Nat, powTwo a * powTwo b = powTwo (a + b)
  | 0 => by
    change 0 + powTwo a = powTwo a
    exact Nat.zero_add (powTwo a)
  | b + 1 => by
    change powTwo a * (powTwo b + powTwo b) = powTwo (a + b) + powTwo (a + b)
    rw [mulAddNat (powTwo a) (powTwo b) (powTwo b), powTwoAdd a b]

/-- Exact non-negative dyadic rational `num / 2^exp` (`ℚ_{≥ 0}` slice) witnessing the Zeno
`2^{-(t+1)}` draw boundary without floats or axioms. -/
structure DyadicNonneg where
  num : Nat
  exp : Nat

/-- Cross-multiplied dyadic order (`不逾`): `a.num * 2^b.exp ≤ b.num * 2^a.exp`. -/
def dyadicLe (a b : DyadicNonneg) : Prop :=
  a.num * powTwo b.exp ≤ b.num * powTwo a.exp

/-- Strictly positive dyadic value (`1 ≤ a.num`). -/
def dyadicPos (a : DyadicNonneg) : Prop :=
  1 ≤ a.num

/-- Exact dyadic addition (`益`): `(a.num * 2^b.exp + b.num * 2^a.exp) / 2^(a.exp + b.exp)`. -/
def dyadicAdd (a b : DyadicNonneg) : DyadicNonneg where
  num := a.num * powTwo b.exp + b.num * powTwo a.exp
  exp := a.exp + b.exp

/-- Cross-multiplied dyadic value equality (`a ≡ b` in `ℚ_{≥ 0}`). -/
def dyadicEqVal (a b : DyadicNonneg) : Prop :=
  a.num * powTwo b.exp = b.num * powTwo a.exp

private theorem zenoExpIdentity : ∀ t : Nat, (t + 2) + t = (t + 1) + (t + 1)
  | 0 => rfl
  | t + 1 => by
    show ((t + 1) + 2) + (t + 1) = ((t + 1) + 1) + ((t + 1) + 1)
    have ih := zenoExpIdentity t
    have hL : ((t + 1) + 2) + (t + 1) = ((t + 2) + t) + 2 := by
      change (t + 3) + (t + 1) = (t + 2 + t) + 2
      rw [Nat.add_succ (t + 3) t, Nat.succ_add (t + 2) t]
    have hR : ((t + 1) + 1) + ((t + 1) + 1) = ((t + 1) + (t + 1)) + 2 := by
      change (t + 2) + (t + 2) = ((t + 1) + (t + 1)) + 2
      rw [Nat.add_succ (t + 2) (t + 1), Nat.succ_add (t + 1) (t + 1)]
    rw [hL, hR, ih]

/-- **Dyadic Rational Zeno `2^{-(t+1)}` Infinite-Run Countermodel (`0` axioms):**
Without discrete unit `一` or uniform lower bound `δ 不逾 耗`, a rational vessel starting at
`R_0 = 1` with zero supply and strictly positive Zeno draw `draw_t = 1 / 2^(t+1) > 0` satisfies
exact conservation `R_{t+1} + draw_t ≡ R_t` and remains strictly positive (`R_t = 2^{-t} > 0`)
for every `t : Nat` forever. -/
theorem zenoDyadicDrawInfiniteRunWitness :
    let R : Nat → DyadicNonneg := fun t => ⟨1, t⟩
    let draw : Nat → DyadicNonneg := fun t => ⟨1, t + 1⟩
    dyadicEqVal (R 0) ⟨1, 0⟩ ∧
    (∀ t : Nat, dyadicPos (draw t)) ∧
    (∀ t : Nat, dyadicPos (R t)) ∧
    (∀ t : Nat, dyadicEqVal (dyadicAdd (R (t + 1)) (draw t)) (R t)) := by
  refine ⟨rfl, fun _ => Nat.le_refl 1, fun _ => Nat.le_refl 1, fun t => ?_⟩
  show (1 * powTwo (t + 1) + 1 * powTwo (t + 1)) * powTwo t = 1 * powTwo ((t + 1) + (t + 1))
  rw [Nat.one_mul (powTwo (t + 1)), Nat.one_mul (powTwo ((t + 1) + (t + 1)))]
  change powTwo (t + 2) * powTwo t = powTwo ((t + 1) + (t + 1))
  rw [powTwoAdd (t + 2) t, zenoExpIdentity t]

/-! ## 2. `子 ↔ 蕴` Exact Duality & Vertical `上下` Nested Preimage Factorization -/

/-- The preimage fiber (`蕴`, `p⁻¹(b)`) of outer reading `b : Outer` cut by `proj : State → Outer`. -/
def YunPreimage {State : Type u} {Outer : Type v}
    (proj : State → Outer) (b : Outer) (s : State) : Prop :=
  proj s = b

/-- Localized preimage split (`裂蕴` at `b`): `YunPreimage proj b` contains both a `P`-state and a
`¬ P`-state. -/
def YunSplitAt {State : Type u} {Outer : Type v}
    (proj : State → Outer) (P : State → Prop) (b : Outer) : Prop :=
  (∃ s₁ : State, YunPreimage proj b s₁ ∧ P s₁) ∧
  (∃ s₂ : State, YunPreimage proj b s₂ ∧ ¬ P s₂)

/-- Existence of a localized `裂蕴` (`YunSplitAt`) coincides with `Observation.FiberSplit`. -/
theorem existsYunSplitAtIffFiberSplit {State : Type u} {Outer : Type v}
    (proj : State → Outer) (P : State → Prop) :
    (∃ b : Outer, YunSplitAt proj P b) ↔ FiberSplit proj P :=
  ⟨fun ⟨_, ⟨s₁, h1, hp1⟩, ⟨s₂, h2, hnp2⟩⟩ => ⟨s₁, s₂, h1.trans h2.symm, hp1, hnp2⟩,
   fun ⟨s₁, s₂, hEq, hp1, hnp2⟩ => ⟨proj s₁, ⟨s₁, rfl, hp1⟩, ⟨s₂, hEq.symm, hnp2⟩⟩⟩

/-- **Static `象` (`闭蕴`):** target predicate `P` is constant on every `蕴` fiber (`Observation.Closed`). -/
abbrev StaticXiang {State : Type u} {Outer : Type v}
    (proj : State → Outer) (P : State → Prop) : Prop :=
  Closed (fun x y => proj x = proj y) P

/-- **Dynamic `象` (`闭蕴成象`):** macroscopic quotient operator `reduced` commuting with
microscopic transition `microNext` along `proj`. -/
structure DynamicXiang (S : Type u) (Q : Type v) (Act : Type w) where
  proj : S → Q
  microNext : S → Act → S
  reduced : Q → Act → Q
  equivariant : ∀ s a, proj (microNext s a) = reduced (proj s) a

/-- Every `DynamicXiang` preserves same-`蕴` equivalence (`同蕴`) across action steps. -/
theorem dynamicXiangPreservesYun {S : Type u} {Q : Type v} {Act : Type w}
    (dx : DynamicXiang S Q Act) {s t : S} (hSame : dx.proj s = dx.proj t) (a : Act) :
    dx.proj (dx.microNext s a) = dx.proj (dx.microNext t a) :=
  (dx.equivariant s a).trans ((congrArg (fun k => dx.reduced k a) hSame).trans (dx.equivariant t a).symm)

/-- Section-backed `DynamicXiang` existence characterization via `Observation.realizedQuotientExistsIff`. -/
theorem dynamicXiangExistsIffYunClosed {S : Type u} {Q : Type v} {Act : Type w}
    (proj : S → Q) (next : S → Act → S) (sectionMap : Q → S)
    (hSection : ∀ k, proj (sectionMap k) = k) :
    (∃ dx : DynamicXiang S Q Act, dx.proj = proj ∧ dx.microNext = next) ↔
      ∀ s t, proj s = proj t → ∀ a, proj (next s a) = proj (next t a) := by
  have hReal := realizedQuotientExistsIff next proj sectionMap hSection
  constructor
  · rintro ⟨dx, hp, hn⟩ _ _ hEq a
    subst hp; subst hn
    exact dynamicXiangPreservesYun dx hEq a
  · intro hClosed
    obtain ⟨red, hComm⟩ := hReal.mpr hClosed
    exact ⟨⟨proj, next, red, hComm⟩, rfl, rfl⟩

/-- **Static `象`–`蕴` Non-Splitting Equivalence (`staticXiangIffNoYunSplit`, `0` axioms):**
For decidable `P`, `StaticXiang proj P` (and exact outer decoding `∃ d, ∀ s, P s ↔ d (proj s)`)
holds iff zero `YunSplitAt` (`裂蕴`) occurs at any reading `b`. -/
theorem staticXiangIffNoYunSplit {State : Type u} {Outer : Type v}
    (proj : State → Outer) (P : State → Prop) [∀ s, Decidable (P s)] :
    (StaticXiang proj P ↔ ∀ b : Outer, ¬ YunSplitAt proj P b) ∧
    ((∃ d : Outer → Prop, ∀ s : State, P s ↔ d (proj s)) ↔ ∀ b : Outer, ¬ YunSplitAt proj P b) := by
  have hStat : StaticXiang proj P ↔ ∀ b : Outer, ¬ YunSplitAt proj P b := by
    constructor
    · intro hClosed _ ⟨⟨s₁, h1, hp1⟩, ⟨s₂, h2, hnp2⟩⟩
      exact hnp2 (hClosed s₁ hp1 s₂ (h1.trans h2.symm))
    · intro hNoSplit
      refine (closedIffNotFiberSplit proj P).mpr (fun hFs => ?_)
      obtain ⟨b, hb⟩ := (existsYunSplitAtIffFiberSplit proj P).mpr hFs
      exact hNoSplit b hb
  have hRead : (∃ d : Outer → Prop, ∀ s : State, P s ↔ d (proj s)) ↔ StaticXiang proj P := by
    refine (readsOffIffFibers proj P).trans ?_
    exact ⟨fun h x hx y hEq => (h x y hEq).mp hx,
           fun h x y hEq => ⟨fun hx => h x hx y hEq, fun hy => h y hy x hEq.symm⟩⟩
  exact ⟨hStat, hRead.trans hStat⟩

/-- **Upward Macro-`子` Coherence (`闭蕴成子`):**
`Fate` forms a `StaticXiang` over `Z.horizon` and `microNext` induces a closed `DynamicXiang`. -/
def ZiMacroCoherent {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (microNext : State → Act → State) (Fate : State → Prop) : Prop :=
  StaticXiang Z.horizon Fate ∧
  ∃ dx : DynamicXiang State Outer Act, dx.proj = Z.horizon ∧ dx.microNext = microNext

/-- **Downward `蕴` Non-Splitting (`同蕴无裂`):**
Every downward preimage `YunPreimage Z.horizon b` neither splits `Fate` nor tears under `microNext`. -/
def YunTearFree {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (microNext : State → Act → State) (Fate : State → Prop) : Prop :=
  (∀ b : Outer, ¬ YunSplitAt Z.horizon Fate b) ∧
  (∀ (b : Outer) (s₁ s₂ : State),
    YunPreimage Z.horizon b s₁ → YunPreimage Z.horizon b s₂ →
    ∀ a : Act, YunPreimage Z.horizon (Z.horizon (microNext s₁ a)) (microNext s₂ a))

/-- **`子 ↔ 蕴` Exact Duality (`ziCoherenceIffYunNoSplit`, P1 construction, `0` axioms):**
Given decidable `Fate` and a representative section `sectionMap : Outer → State`, upward
macro-`子` coherence holds if and only if downward `蕴` preimages are tear-free. -/
@[pillar P1 construction, analogous_to Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem ziCoherenceIffYunNoSplit {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (microNext : State → Act → State) (Fate : State → Prop)
    [∀ s, Decidable (Fate s)]
    (sectionMap : Outer → State) (hSection : ∀ b, Z.horizon (sectionMap b) = b) :
    ZiMacroCoherent Z microNext Fate ↔ YunTearFree Z microNext Fate := by
  have hStat := (staticXiangIffNoYunSplit Z.horizon Fate).1
  have hDyn := dynamicXiangExistsIffYunClosed Z.horizon microNext sectionMap hSection
  constructor
  · rintro ⟨hS, hD⟩
    refine ⟨hStat.mp hS, fun _ s₁ s₂ hs₁ hs₂ a => ?_⟩
    exact (hDyn.mp hD s₁ s₂ (hs₁.trans hs₂.symm) a).symm
  · rintro ⟨hNoSplit, hNoTear⟩
    refine ⟨hStat.mpr hNoSplit, hDyn.mpr (fun s₁ s₂ hEq a => ?_)⟩
    exact (hNoTear (Z.horizon s₁) s₁ s₂ rfl hEq.symm a).symm

/-- **Hidden Drain Splitting `蕴` Breaks Macro-`子` (`yunSplitBreaksMacroZi`, P1 obstruction, `0` axioms):**
Whenever `sSafe, sDrained` share `YunPreimage Z.horizon b` while `sSafe ∈ Z.ViableBasin` and
hidden reserve drain excludes `sDrained` from `Z.ViableBasin`:
1. `YunSplitAt Z.horizon Z.ViableBasin b` (`裂蕴`) and `FiberSplit Z.horizon Z.ViableBasin` hold;
2. `ZiMacroCoherent` fails;
3. Every sound macro viability certificate `cert : Outer → Prop` must reject `b` (`¬ cert b`). -/
@[pillar P1 obstruction]
theorem yunSplitBreaksMacroZi {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V)
    (microNext : State → Act → State)
    {b : Outer} {sSafe sDrained : State}
    (hSafeYun : YunPreimage Z.horizon b sSafe)
    (hDrainYun : YunPreimage Z.horizon b sDrained)
    (hSafeViable : Z.ViableBasin sSafe)
    (hDrainDead : ¬ Z.ViableBasin sDrained) :
    YunSplitAt Z.horizon Z.ViableBasin b ∧
    FiberSplit Z.horizon Z.ViableBasin ∧
    ¬ ZiMacroCoherent Z microNext Z.ViableBasin ∧
    (∀ cert : Outer → Prop,
      (∀ s : State, cert (Z.horizon s) → Z.ViableBasin s) → ¬ cert b) := by
  have hSplitAt : YunSplitAt Z.horizon Z.ViableBasin b :=
    ⟨⟨sSafe, hSafeYun, hSafeViable⟩, ⟨sDrained, hDrainYun, hDrainDead⟩⟩
  have hAg : Z.horizon sSafe = Z.horizon sDrained := hSafeYun.trans hDrainYun.symm
  have hFs : FiberSplit Z.horizon Z.ViableBasin := ⟨sSafe, sDrained, hAg, hSafeViable, hDrainDead⟩
  refine ⟨hSplitAt, hFs, fun ⟨hClosed, _⟩ => closedNotFiberSplit hClosed hFs, fun cert hSound => ?_⟩
  have hClosedCert : Closed (fun x y : State => Z.horizon x = Z.horizon y)
      (fun s => cert (Z.horizon s)) :=
    fun _ hx _ hEq => Eq.subst (motive := cert) hEq hx
  have hNotAtSafe : ¬ cert (Z.horizon sSafe) :=
    (agreeRefutesClosedCert (Agree := fun x y : State => Z.horizon x = Z.horizon y)
      hAg hSafeViable hDrainDead (fun s => cert (Z.horizon s)) hClosedCert).1 hSound
  exact Eq.subst (motive := fun k => ¬ cert k) hSafeYun hNotAtSafe

/-- Concrete finite `Zi` witness where hidden reserve drain (`(true, 2)` vs `(true, 0)` under
coarse `Prod.fst`) splits `蕴` and breaks macro-`子` viability (`0` axioms). -/
def hiddenDrainDemoZi : Zi (Bool × Nat) Bool Unit Unit Bool Nat where
  stratum := 0
  step := fun s _ s' => 1 ≤ s.2 ∧ s' = (s.1, s.2)
  channels :=
    { readChan := fun _ s => s.1
      intervene := fun _ _ s => s
      causalScope := fun _ _ => True
      scopeRefl := fun _ => trivial }
  horizon := Prod.fst
  scale := natOrderedScale
  storage := Prod.snd
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 1
  guard := fun s => 1 ≤ s.2
  guardFloor := fun _ h => h
  dissipativeUpper := fun s _ s' hStep => by
    rw [hStep.2]
    exact Nat.le_refl (s.2 + 1)

theorem hiddenDrainSplitsYunWitness :
    YunSplitAt hiddenDrainDemoZi.horizon hiddenDrainDemoZi.ViableBasin true ∧
    FiberSplit hiddenDrainDemoZi.horizon hiddenDrainDemoZi.ViableBasin ∧
    ¬ ZiMacroCoherent hiddenDrainDemoZi (fun s _ => s) hiddenDrainDemoZi.ViableBasin ∧
    (∀ cert : Bool → Prop,
      (∀ s, cert (hiddenDrainDemoZi.horizon s) → hiddenDrainDemoZi.ViableBasin s) →
        ¬ cert true) := by
  have hSafe : hiddenDrainDemoZi.ViableBasin (true, 2) :=
    (gfpStepViabilityIffCert hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.guard (true, 2)).mpr
      ⟨fun s => s = (true, 2), rfl,
       fun x hx => by rw [hx]; exact Nat.le_succ 1,
       fun x _ _ hStep hx => by rw [hx] at hStep; exact hStep.2⟩
  have hDead : ¬ hiddenDrainDemoZi.ViableBasin (true, 0) := by
    intro hV
    have hFl : 1 ≤ 0 :=
      ziViableBasinKeepsFloor hiddenDrainDemoZi hV (Reach.refl hiddenDrainDemoZi.toProcess (true, 0))
    exact Nat.not_succ_le_zero 0 hFl
  exact yunSplitBreaksMacroZi hiddenDrainDemoZi (fun s _ => s)
    (sSafe := (true, 2)) (sDrained := (true, 0)) rfl rfl hSafe hDead

/-! ### 2.1 Vertical `上下` Composite Horizon & Nested `蕴` Factorization `(p₂ ∘ p₁)⁻¹(c)` -/

/-- Vertical composition of `p₁ : S₀ → S₁` (`微域 → 中域`) and `p₂ : S₁ → S₂` (`中域 → 宏域`). -/
def compHorizon {S₀ : Type u} {S₁ : Type v} {S₂ : Type y}
    (p₂ : S₁ → S₂) (p₁ : S₀ → S₁) : S₀ → S₂ :=
  fun s₀ => p₂ (p₁ s₀)

/-- **Nested `蕴` Disjoint-Union Factorization (`nestedPreimageFactorization`, `蕴中复蕴`, `0` axioms):**
`(p₂ ∘ p₁)⁻¹(c)` decomposes as the disjoint union `⊔_{b ∈ p₂⁻¹(c)} p₁⁻¹(b)`. -/
theorem nestedPreimageFactorization {S₀ : Type u} {S₁ : Type v} {S₂ : Type y}
    (p₂ : S₁ → S₂) (p₁ : S₀ → S₁) (c : S₂) :
    (∀ s₀ : S₀,
      YunPreimage (compHorizon p₂ p₁) c s₀ ↔
      ∃ b : S₁, YunPreimage p₂ c b ∧ YunPreimage p₁ b s₀) ∧
    (∀ (b₁ b₂ : S₁) (s₀ : S₀),
      YunPreimage p₁ b₁ s₀ → YunPreimage p₁ b₂ s₀ → b₁ = b₂) :=
  ⟨fun s₀ => ⟨fun hComp => ⟨p₁ s₀, hComp, rfl⟩,
              fun ⟨_, hb, hs⟩ => (congrArg p₂ hs).trans hb⟩,
   fun _ _ _ h1 h2 => h1.symm.trans h2⟩

/-- **Unshieldable Intra-Micro Split (`lowerFateSplitUnshieldable`, `0` axioms):**
If macro fate `A : S₀ → Prop` already splits inside `p₁⁻¹(b)` (`YunSplitAt p₁ A b`), no upper
coarsening `p₂` can heal it: `YunSplitAt (compHorizon p₂ p₁) A (p₂ b)` propagates upward. -/
theorem lowerFateSplitUnshieldable {S₀ : Type u} {S₁ : Type v} {S₂ : Type y}
    (p₂ : S₁ → S₂) (p₁ : S₀ → S₁) {A : S₀ → Prop} {b : S₁}
    (hLowSplit : YunSplitAt p₁ A b) :
    YunSplitAt (compHorizon p₂ p₁) A (p₂ b) ∧ ¬ StaticXiang (compHorizon p₂ p₁) A := by
  obtain ⟨⟨s₁, hs₁, ha₁⟩, ⟨s₂, hs₂, hna₂⟩⟩ := hLowSplit
  have hUp : YunSplitAt (compHorizon p₂ p₁) A (p₂ b) :=
    ⟨⟨s₁, congrArg p₂ hs₁, ha₁⟩, ⟨s₂, congrArg p₂ hs₂, hna₂⟩⟩
  exact ⟨hUp, fun hClosed => hna₂ (hClosed s₁ ha₁ s₂ (congrArg p₂ (hs₁.trans hs₂.symm)))⟩

/-- **Inter-Meso Aggregation Split (`mesoSplitInducesMacroSplit`, `0` axioms):**
Even when `A : S₀ → Prop` is 100% closed across `p₁` (`StaticXiang p₁ A`), merging two opposite-fate
meso-readings `b₁, b₂ ∈ p₂⁻¹(c)` creates a macro `YunSplitAt` on `compHorizon p₂ p₁`. -/
theorem mesoSplitInducesMacroSplit {S₀ : Type u} {S₁ : Type v} {S₂ : Type y}
    (p₂ : S₁ → S₂) (p₁ : S₀ → S₁)
    {A : S₀ → Prop} {A₁ : S₁ → Prop} {b₁ b₂ : S₁} {c : S₂} {s₁ s₂ : S₀}
    (hFactor : ∀ s₀, A s₀ ↔ A₁ (p₁ s₀))
    (hs₁ : p₁ s₁ = b₁) (hs₂ : p₁ s₂ = b₂)
    (hb₁ : p₂ b₁ = c) (hb₂ : p₂ b₂ = c)
    (hPos : A₁ b₁) (hNeg : ¬ A₁ b₂) :
    StaticXiang p₁ A ∧
    YunSplitAt p₂ A₁ c ∧
    YunSplitAt (compHorizon p₂ p₁) A c ∧
    ¬ StaticXiang (compHorizon p₂ p₁) A := by
  have hStatLow : StaticXiang p₁ A := fun x hx y hEq =>
    (hFactor y).mpr (hEq ▸ (hFactor x).mp hx)
  have hMesoSplit : YunSplitAt p₂ A₁ c := ⟨⟨b₁, hb₁, hPos⟩, ⟨b₂, hb₂, hNeg⟩⟩
  have hPos0 : A s₁ := (hFactor s₁).mpr (hs₁ ▸ hPos)
  have hNeg0 : ¬ A s₂ := fun hA => hNeg (hs₂ ▸ (hFactor s₂).mp hA)
  have hComp1 : compHorizon p₂ p₁ s₁ = c := (congrArg p₂ hs₁).trans hb₁
  have hComp2 : compHorizon p₂ p₁ s₂ = c := (congrArg p₂ hs₂).trans hb₂
  have hMacSplit : YunSplitAt (compHorizon p₂ p₁) A c :=
    ⟨⟨s₁, hComp1, hPos0⟩, ⟨s₂, hComp2, hNeg0⟩⟩
  exact ⟨hStatLow, hMesoSplit, hMacSplit,
    fun hClosed => hNeg0 (hClosed s₁ hPos0 s₂ (hComp1.trans hComp2.symm))⟩

/-- Meso pushforward of `A : S₀ → Prop` along `p₁ : S₀ → S₁` (`∃ s₀ ∈ p₁⁻¹(b), A s₀`). -/
def pushforwardPred {S₀ : Type u} {S₁ : Type v}
    (p₁ : S₀ → S₁) (A : S₀ → Prop) (b : S₁) : Prop :=
  ∃ s₀ : S₀, p₁ s₀ = b ∧ A s₀

/-- **Static Two-Level `闭蕴` Iff (`staticShieldingIffTwoLevelClosed`, `0` axioms):**
When `p₁` is surjective onto `S₁`, `StaticXiang (compHorizon p₂ p₁) A` holds **iff** both
`StaticXiang p₁ A` (zero intra-micro leakage) and `StaticXiang p₂ (pushforwardPred p₁ A)`
(zero inter-meso aggregation leakage) hold. -/
theorem staticShieldingIffTwoLevelClosed {S₀ : Type u} {S₁ : Type v} {S₂ : Type y}
    (p₂ : S₁ → S₂) (p₁ : S₀ → S₁) (A : S₀ → Prop)
    (hSurj : ∀ b : S₁, ∃ s₀ : S₀, p₁ s₀ = b) :
    StaticXiang (compHorizon p₂ p₁) A ↔
      (StaticXiang p₁ A ∧ StaticXiang p₂ (pushforwardPred p₁ A)) := by
  constructor
  · intro hComp
    refine ⟨fun x hx y hEq1 => hComp x hx y (congrArg p₂ hEq1), ?_⟩
    intro b₁ ⟨x, hxProj, hxA⟩ b₂ hEq2
    obtain ⟨y, hyProj⟩ := hSurj b₂
    have hCompEq : compHorizon p₂ p₁ x = compHorizon p₂ p₁ y := by
      show p₂ (p₁ x) = p₂ (p₁ y)
      rw [hxProj, hyProj]
      exact hEq2
    exact ⟨y, hyProj, hComp x hxA y hCompEq⟩
  · rintro ⟨hLow, hHigh⟩ x hx y hCompEq
    obtain ⟨z, hzProj, hzA⟩ := hHigh (p₁ x) ⟨x, rfl, hx⟩ (p₁ y) hCompEq
    exact hLow z hzA y hzProj

/-- **Vertical Sufficiency of `DynamicXiang` Composition (`dynamicXiangVerticalComp`, `0` axioms):**
Two-level `DynamicXiang` closure composes vertically along `compHorizon`. -/
def dynamicXiangVerticalComp {S₀ : Type u} {S₁ : Type v} {S₂ : Type y} {Act : Type w}
    (dx₂ : DynamicXiang S₁ S₂ Act) (dx₁ : DynamicXiang S₀ S₁ Act)
    (hMatch : dx₂.microNext = dx₁.reduced) :
    DynamicXiang S₀ S₂ Act where
  proj := compHorizon dx₂.proj dx₁.proj
  microNext := dx₁.microNext
  reduced := dx₂.reduced
  equivariant s₀ a := by
    show dx₂.proj (dx₁.proj (dx₁.microNext s₀ a)) = dx₂.reduced (dx₂.proj (dx₁.proj s₀)) a
    rw [dx₁.equivariant s₀ a, ← hMatch, dx₂.equivariant (dx₁.proj s₀) a]

/-- **Dynamic Shielding Asymmetry Witness (`verticalShieldedVsLeakedSplitWitness`, `0` axioms):**
On 3-scale `Bool × Bool × Bool`:
1. `shieldedNext` dynamically splits `p₁` (`¬ ∃ dx₁` at meso scale), yet upper `compHorizon p₂ p₁`
   completely absorbs/shields the internal meso oscillation into a valid macro `DynamicXiang`!
2. `leakedNext` cascades the micro split across `p₂⁻¹(c)` to tear macro `DynamicXiang` as well. -/
theorem verticalShieldedVsLeakedSplitWitness :
    let p₁ : (Bool × Bool × Bool) → (Bool × Bool) := fun s => (s.1, s.2.1)
    let p₂ : (Bool × Bool) → Bool := Prod.fst
    let shieldedNext : (Bool × Bool × Bool) → Unit → (Bool × Bool × Bool) :=
      fun s _ => (!s.1, s.2.2, s.2.1)
    let leakedNext : (Bool × Bool × Bool) → Unit → (Bool × Bool × Bool) :=
      fun s _ => (s.2.2, s.2.1, s.1)
    (¬ ∃ dx₁ : DynamicXiang (Bool × Bool × Bool) (Bool × Bool) Unit,
        dx₁.proj = p₁ ∧ dx₁.microNext = shieldedNext) ∧
    (∃ dx₂ : DynamicXiang (Bool × Bool × Bool) Bool Unit,
        dx₂.proj = compHorizon p₂ p₁ ∧ dx₂.microNext = shieldedNext) ∧
    (¬ ∃ dxLeak : DynamicXiang (Bool × Bool × Bool) Bool Unit,
        dxLeak.proj = compHorizon p₂ p₁ ∧ dxLeak.microNext = leakedNext) := by
  intro p₁ p₂ shieldedNext leakedNext
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨dx₁, hp₁, hn₁⟩
    have hPres := dynamicXiangPreservesYun dx₁
      (s := (true, true, true)) (t := (true, true, false))
      ((congrFun hp₁ (true, true, true)).trans (congrFun hp₁ (true, true, false)).symm) ()
    rw [hp₁, hn₁] at hPres
    exact Bool.noConfusion (congrArg Prod.snd hPres)
  · refine ⟨{ proj := compHorizon p₂ p₁
              microNext := shieldedNext
              reduced := fun q _ => !q
              equivariant := fun _ _ => rfl }, rfl, rfl⟩
  · rintro ⟨dxLeak, hpL, hnL⟩
    have hPres := dynamicXiangPreservesYun dxLeak
      (s := (true, true, true)) (t := (true, true, false))
      ((congrFun hpL (true, true, true)).trans (congrFun hpL (true, true, false)).symm) ()
    rw [hpL, hnL] at hPres
    exact Bool.noConfusion hPres

end Dao.Core.Structure.ZiOperator
