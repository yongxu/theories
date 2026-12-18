import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Openness
import Dao.Core.SituationOperator
import Dao.Core.Unit

set_option genInjectivity false

/-!
# Cross-Scale Operator Unit `子` (`Zi`), `子 ↔ 蕴` Duality, Self-Similar Emergence & Internal `临 · 名` (`Dao.Core.ScaleUnit`)

Establishes the non-dual cross-scale ontology strictly within the Four Intrinsic Laws
(`境 · 衡 · 迭 · 格`, over carriers `域` acted on by symmetries `群` and four epistemic modes
`理 · 验 · 愿 · 闻`) with zero external fifth axis, zero syntax/parser scaffolding, and strictly
`#[]` axioms (`Init` + `Dao.Core.*` only):

1. **`Zi` (`子` — Cross-Scale Persistent Operator Unit), Channel Write-Isolation Lift & Zeno Boundary:**
   - Reuses `Dao.Core.Unfolding.Process`, `Dao.Core.Persistence.{OrderedScale, Gfp, guardBoxOp}`,
     and `Dao.Core.Arithmetic` directly with zero duplication.
   - Separates no-free-lunch upper dissipation (`dissipativeUpper`, `后储 + 耗 不逾 前储 + 补`)
     from lower floor-retention (`ZiRetentive`, `前储 + 补 不逾 后储 + 耗`), proving
     `ziRetentiveReplenishPreservesFloor` (`耗 不逾 补` preserves `floor ≤ storage`).
   - Proves cross-scale surgical write-isolation lifting (`coupledZiWriteIsolatedLift` on
     `liftSiteChannels`).
   - Proves discrete `Nat` unfed exhaustion (`ziDiscreteUnfedExhausts`),
     uniform-step `δ` Archimedean exhaustion (`ziArchimedeanUniformStepExhausts`), and the
     constructive `0`-axiom dyadic rational Zeno `2^{-(t+1)}` infinite-run countermodel
     (`zenoDyadicDrawInfiniteRunWitness`).
2. **`子 ↔ 蕴` Exact Duality (`ziCoherenceIffYunNoSplit`, `yunSplitBreaksMacroZi`) & Vertical `上下`
   Nested Preimage Factorization `(p₂ ∘ p₁)⁻¹(c)`:**
   - Formalizes preimages `YunPreimage` (`蕴`, `p⁻¹(b)`), localized preimage splits `YunSplitAt`
     (`裂蕴`), `StaticXiang` (`闭蕴` via `Observation.Closed`), `DynamicXiang`, and static
     `象`–`蕴` non-splitting equivalence `staticXiangIffNoYunSplit`.
   - Proves `ziCoherenceIffYunNoSplit` and `yunSplitBreaksMacroZi`
     (witnessed on `hiddenDrainDemoZi`).
   - Proves vertical nested disjoint-union factorization `nestedPreimageFactorization`
     (`蕴中复蕴`: `(p₂ ∘ p₁)⁻¹(c) = ⊔_{b ∈ p₂⁻¹(c)} p₁⁻¹(b)`), `lowerFateSplitUnshieldable`,
     `mesoSplitInducesMacroSplit`, exact two-level static iff `staticShieldingIffTwoLevelClosed`,
     and dynamic shielding asymmetry (`dynamicXiangVerticalComp` sufficiency vs
     `verticalShieldedVsLeakedSplitWitness` fast meso-oscillation shielding & upward cascade leak).
3. **Multi-Patch `HorizonAtlas` (`图册 / 覆境 · 贯 / 阻 / 戾`), Endomorphic Emergence
   (`ziComposeEmergesMacroZi`), Cross-Coupled Two-Stage Vertical Iteration (`微域 [0] ↠ 中域 [1] ↠ 宏域 [2]`),
   & Three Hypothesis-Independence Countermodels:**
   - Self-contained `0`-axiom `HorizonAtlas` and 3-cycle Möbius loop holonomy obstruction
     (`twistHolonomyRefutesGlobalSection`, `环贯 / 环阻 / 环戾`).
   - `CoupledZiWeb.toMacroZi` consumes an indexed family of lower-scale `Zi` units coupled via
     partner-driven local actions `localAct` and produces a macro unit of the **exact same `Zi`
     type** (`ziComposeEmergesMacroZi`).
   - `ziVerticalTwoStageIteration` iterates `ziComposeEmergesMacroZi` twice (`stratum 0 ↠ 1 ↠ 2`)
     with genuine inter-unit dynamical coupling and non-vacuous multi-channel `ZiWriteIsolated`
     propagation at every scale.
   - Three finite countermodel theorems (`pillarOneSplitDefeatsMacroZi`,
     `pillarTwoDrainDefeatsMacroZi`, `pillarThreeTwistDefeatsMacroZi`) show that the three
     `CoupledZiWeb.toMacroZi` conditions (`P1` horizon coherence, `P2` non-deficit budget,
     `P3` global gluing) are mutually independent (they do not prove general "pillar necessity").
4. **Emergent `临` (`LinSection`) & `名` (`StructMingCondensation` / `CalibratedMingCondensation`)
   Inside a Macro-`子` (`macroZiBoundedRehearsalSection`, M1–M5):**
   - **(M1)** Rehearsal depth & branch width bounded by `P2` headroom × `P3` crowding
     (`linHeadroomBoundsRehearsalDepth`, `linCrowdingBoundsBranchWidth`);
   - **(M2)** Counterfactual rollback (`暂临 / 退临`) restores state & `ViableBasin` while enforcing
     the **Fork Hygiene Law** across `理 · 验 · 愿 · 闻` (`linRollbackPreservesViabilityAndForkHygiene`);
   - **(M3)** Scoped temporary lens `以` restores outer `S2` `LueGuard` entries, whereas world
     horizon shift `移境` permanently invalidates out-of-scope guards (`linTemporaryLensVsPermanentShift`);
   - **(M4)** Capacity-gated `AmbiguityPool` with absorbing `.ambiguityOverflow` adjudicates
     fail-closed into `Openness.TriVerdict.openLocus` (`ambiguityOverflowAbsorbingAndSound`);
   - **(M5)** Reuses `SituationOperator.{CarrierBijection, SitOp, LueGuard}` directly to separate
     acyclic `S1` `StructMingCondensation` (`契`, `depRank < rank`) from `S2`-quarantined
     `CalibratedMingCondensation` (`structMingTracksMacroXiang`,
     `calibratedMingShiftReopensOpenLocusZeroS1Impact`).

Not proved (Rule 2 / `验 ⊭` / `独 ⊭`): finite traces never certify eternal external reality;
cross-scale persistence never entails normative `愿`; biological self-organization remains open.
-/

namespace Dao.Core.ScaleUnit

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Openness
open Dao.Core.SituationOperator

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

/-- **`Zi` (`子` — Cross-Scale Persistent Causal Operator Unit):**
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
  Unfolding.stepRel Z.toProcess

/-- Coinductive persistence basin (`守`) of `Z`, defined via `Persistence.Gfp` and `guardBoxOp`. -/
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
@[pillar P1 construction, refines Dao.Core.Observation.agreeRefutesClosedCert]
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

/-! ## 3. Multi-Patch `HorizonAtlas` (`图册 / 覆境 · 贯 / 阻 / 戾`) & Möbius Loop Holonomy -/

/-- Multi-patch horizon atlas (`图册 / 覆境`) over patches `Patch`, claims `Claim`, and values `Val`. -/
structure HorizonAtlas (Patch : Type u) (Claim : Type v) (Val : Type w) where
  covers : Patch → Claim → Prop
  admissible : Patch → (Claim → Val) → Prop

/-- Locality of patch admissibility: depends only on claims covered by that patch. -/
def AtlasLocal {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ (k : Patch) (s s' : Claim → Val),
    (∀ c : Claim, A.covers k c → s c = s' c) → A.admissible k s → A.admissible k s'

/-- Valid local section on patch `k`. -/
structure LocalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (k : Patch) where
  sec : Claim → Val
  valid : A.admissible k sec

/-- Global section simultaneously admissible on every patch (`贯`). -/
def GlobalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∃ global : Claim → Val, ∀ k : Patch, A.admissible k global

/-- Pairwise overlap agreement of a local section family across all patch intersections. -/
def PairwiseOverlapAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (σ : (k : Patch) → LocalSection A k) : Prop :=
  ∀ k₁ k₂ : Patch, ∀ c : Claim,
    A.covers k₁ c → A.covers k₂ c → (σ k₁).sec c = (σ k₂).sec c

/-- Unforced local realizability: every value at any covered claim extends to an admissible section. -/
def AtlasUnforced {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ (k : Patch) (c : Claim) (v : Val),
    A.covers k c → ∃ sec : Claim → Val, A.admissible k sec ∧ sec c = v

/-- Local triviality of an atlas: every patch is inhabited and unforced. -/
def LocalTriviality {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  (∀ k : Patch, Nonempty (LocalSection A k)) ∧ AtlasUnforced A

/-- Every pair of patches admits locally consistent sections agreeing on their overlap. -/
def PairwiseOverlapConsistent {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ k₁ k₂ : Patch, ∃ (s₁ : LocalSection A k₁) (s₂ : LocalSection A k₂),
    ∀ c : Claim, A.covers k₁ c → A.covers k₂ c → s₁.sec c = s₂.sec c

theorem HorizonAtlas.pairwiseAgreeImpliesGlobal {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (σ : (k : Patch) → LocalSection A k) (hAgree : PairwiseOverlapAgree A σ) :
    GlobalSection A :=
  ⟨fun c => (σ (home c)).sec c,
   fun k => hLoc k (σ k).sec (fun c => (σ (home c)).sec c)
     (fun c hc => hAgree k (home c) c hc (hCov c)) (σ k).valid⟩

theorem HorizonAtlas.globalImpliesPairwiseAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (hGlobal : GlobalSection A) :
    ∃ σ : (k : Patch) → LocalSection A k, PairwiseOverlapAgree A σ :=
  match hGlobal with
  | ⟨g, hg⟩ => ⟨fun k => ⟨g, hg k⟩, fun _ _ _ _ _ => rfl⟩

theorem HorizonAtlas.globalIffPairwiseAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection A ↔ ∃ σ : (k : Patch) → LocalSection A k, PairwiseOverlapAgree A σ :=
  ⟨HorizonAtlas.globalImpliesPairwiseAgree,
   fun ⟨σ, hAgree⟩ => HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov σ hAgree⟩

/-- Single transport step enforced by `patch` from `src` to `dst`. -/
structure TransportStep {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (src dst : Claim) where
  patch : Patch
  covSrc : A.covers patch src
  covDst : A.covers patch dst
  step : Val → Val
  preserves : ∀ g : Claim → Val, A.admissible patch g → g dst = step (g src)

/-- Composable chain of local transport steps along patches of `A`. -/
inductive HolonomyChain {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Claim → Claim → Type (max u v w) where
  | nil (c : Claim) : HolonomyChain A c c
  | cons {c₁ c₂ c₃ : Claim} (edge : TransportStep A c₁ c₂)
      (rest : HolonomyChain A c₂ c₃) : HolonomyChain A c₁ c₃

/-- Composite monodromy induced along a `HolonomyChain`. -/
def HolonomyChain.holonomy {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} :
    {c₁ c₂ : Claim} → HolonomyChain A c₁ c₂ → Val → Val
  | _, _, .nil _ => fun x => x
  | _, _, .cons edge rest => fun x => rest.holonomy (edge.step x)

private theorem holonomyChainForcesGlobal {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} {c₁ c₂ : Claim}
    (ch : HolonomyChain A c₁ c₂) {g : Claim → Val} (hg : ∀ k, A.admissible k g) :
    g c₂ = ch.holonomy (g c₁) := by
  induction ch with
  | nil _ => rfl
  | cons edge _ ih =>
    have h12 : g _ = edge.step (g _) := edge.preserves g (hg edge.patch)
    rw [ih, h12]
    rfl

/-- Loop holonomy obstruction (`环阻 / 环戾`): closed transport loop whose monodromy has no fixed
point (`Openness.Moves Eq loop.holonomy`). -/
structure TwistHolonomy {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) where
  base : Claim
  loop : HolonomyChain A base base
  noFixpoint : Moves Eq loop.holonomy

/-- **Loop Twist Holonomy Refutes `GlobalSection` (`twistHolonomyRefutesGlobalSection`, P3 obstruction):**
Any closed loop with fixed-point-free monodromy (`环戾`) forbids global gluing (`¬ GlobalSection`). -/
@[pillar P3 obstruction]
theorem twistHolonomyRefutesGlobalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (tw : TwistHolonomy A) :
    ¬ GlobalSection A := by
  intro ⟨g, hg⟩
  exact tw.noFixpoint (g tw.base) (holonomyChainForcesGlobal tw.loop hg)

/-- Covered `(patch, claim, val)` triple on `A`. -/
structure CoveredVal {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) where
  patch : Patch
  claim : Claim
  val : Val
  covered : A.covers patch claim

/-- Horizon forgetting which patch `Patch` hosts `(Claim × Val)`. -/
def patchForgetHorizon {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (p : CoveredVal A) : Claim × Val :=
  (p.claim, p.val)

/-- Flat realization predicate for a local section family `σ`. -/
def FlatSectionPred {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (σ : (k : Patch) → LocalSection A k)
    (p : CoveredVal A) : Prop :=
  (σ p.patch).sec p.claim = p.val

/-- Over any local covering atlas without a global section (`环阻`), no local section family `σ`
admits a flat context-free `StaticXiang` summary. -/
theorem twistedAtlasRefutesFlatStaticXiang {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (hNoGlobal : ¬ GlobalSection A)
    (σ : (k : Patch) → LocalSection A k) :
    ¬ StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) := by
  intro hClosed
  have hPair : PairwiseOverlapAgree A σ := by
    intro k₁ k₂ c h1 h2
    have hAt1 : FlatSectionPred σ ⟨k₁, c, (σ k₁).sec c, h1⟩ := rfl
    exact (hClosed ⟨k₁, c, (σ k₁).sec c, h1⟩ hAt1 ⟨k₂, c, (σ k₁).sec c, h2⟩ rfl).symm
  exact hNoGlobal (HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov σ hPair)

/-- Three patches forming a 3-cycle cover. -/
inductive TriPatch where
  | p0
  | p1
  | p2

/-- Three base claims around the 3-cycle. -/
inductive TriClaim where
  | v0
  | v1
  | v2

/-- Each patch covers two adjacent claims on the 3-cycle. -/
def mobiusCovers : TriPatch → TriClaim → Prop
  | .p0, c => c = .v0 ∨ c = .v1
  | .p1, c => c = .v1 ∨ c = .v2
  | .p2, c => c = .v2 ∨ c = .v0

/-- Trivial transitions on `p0, p1` and parity-flipping twist (`v0 = !v2`) on `p2`. -/
def mobiusAdmissible : TriPatch → (TriClaim → Bool) → Prop
  | .p0, s => s .v0 = s .v1
  | .p1, s => s .v1 = s .v2
  | .p2, s => s .v0 = !(s .v2)

/-- Concrete `0`-axiom Möbius 3-cycle `HorizonAtlas`. -/
def mobiusAtlas : HorizonAtlas TriPatch TriClaim Bool where
  covers := mobiusCovers
  admissible := mobiusAdmissible

/-- Home patch assigning each `TriClaim` to a covering patch. -/
def mobiusHome : TriClaim → TriPatch
  | .v0 => .p0
  | .v1 => .p1
  | .v2 => .p2

theorem mobiusHomeCovers : ∀ c : TriClaim, mobiusAtlas.covers (mobiusHome c) c
  | .v0 => .inl rfl
  | .v1 => .inl rfl
  | .v2 => .inl rfl

theorem mobiusAtlasLocal : AtlasLocal mobiusAtlas := by
  intro k s s' hSame hAdm
  cases k with
  | p0 =>
    exact (hSame .v0 (.inl rfl)).symm.trans (hAdm.trans (hSame .v1 (.inr rfl)))
  | p1 =>
    exact (hSame .v1 (.inl rfl)).symm.trans (hAdm.trans (hSame .v2 (.inr rfl)))
  | p2 =>
    exact (hSame .v0 (.inr rfl)).symm.trans (hAdm.trans (congrArg Bool.not (hSame .v2 (.inl rfl))))

theorem mobiusLocalTriviality : LocalTriviality mobiusAtlas := by
  constructor
  · intro k
    cases k with
    | p0 => exact ⟨⟨fun _ => false, rfl⟩⟩
    | p1 => exact ⟨⟨fun _ => false, rfl⟩⟩
    | p2 => exact ⟨⟨fun c => match c with | .v0 => true | .v1 => false | .v2 => false, rfl⟩⟩
  · intro k c b hc
    cases k with
    | p0 => exact ⟨fun _ => b, rfl, rfl⟩
    | p1 => exact ⟨fun _ => b, rfl, rfl⟩
    | p2 =>
      cases hc with
      | inl h2 =>
        subst h2
        exact ⟨fun x => match x with | .v0 => !b | .v1 => false | .v2 => b, rfl, rfl⟩
      | inr h0 =>
        subst h0
        refine ⟨fun x => match x with | .v0 => b | .v1 => false | .v2 => !b, ?_, rfl⟩
        cases b <;> rfl

theorem mobiusPairwiseOverlapConsistent : PairwiseOverlapConsistent mobiusAtlas := by
  intro k₁ k₂
  cases k₁ <;> cases k₂
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩,
      ⟨fun x => match x with | .v0 => false | .v1 => true | .v2 => true, rfl⟩,
      fun c h1 h2 => ?_⟩
    cases c with
    | v0 => rfl
    | v1 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩,
      ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      fun c h1 h2 => ?_⟩
    cases c with
    | v0 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v1 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => rfl
  · refine ⟨⟨fun x => match x with | .v0 => false | .v1 => true | .v2 => true, rfl⟩,
      ⟨fun _ => false, rfl⟩, fun c h1 h2 => ?_⟩
    cases c with
    | v0 => rfl
    | v1 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
  · refine ⟨⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      ⟨fun _ => false, rfl⟩, fun c h1 h2 => ?_⟩
    cases c with
    | v0 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v1 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => rfl
  · exact ⟨⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      fun _ _ _ => rfl⟩

/-- Explicit 3-cycle transport loop `v0 → v1 → v2 → v0` whose holonomy flips parity (`!b`). -/
def mobiusTwistHolonomy : TwistHolonomy mobiusAtlas where
  base := TriClaim.v0
  loop :=
    .cons ⟨TriPatch.p0, .inl rfl, .inr rfl, id, fun _ h => h.symm⟩
      (.cons ⟨TriPatch.p1, .inl rfl, .inr rfl, id, fun _ h => h.symm⟩
        (.cons ⟨TriPatch.p2, .inl rfl, .inr rfl, Bool.not, fun _ h => h⟩
          (.nil TriClaim.v0)))
  noFixpoint := flipMoves

theorem mobiusTricycleLocallyValidNoGlobal :
    LocalTriviality mobiusAtlas ∧
    PairwiseOverlapConsistent mobiusAtlas ∧
    ¬ GlobalSection mobiusAtlas ∧
    (∀ σ : (k : TriPatch) → LocalSection mobiusAtlas k,
      ¬ StaticXiang (patchForgetHorizon mobiusAtlas) (FlatSectionPred σ)) := by
  have hNo : ¬ GlobalSection mobiusAtlas := twistHolonomyRefutesGlobalSection mobiusTwistHolonomy
  exact ⟨mobiusLocalTriviality, mobiusPairwiseOverlapConsistent, hNo,
    twistedAtlasRefutesFlatStaticXiang mobiusAtlasLocal mobiusHome mobiusHomeCovers hNo⟩

/-! ## 4. Endomorphic Multi-Scale Emergence (`微域 ↠ 中域 ↠ 宏域`) & 3 Pillar Countermodels -/

/-- **Endomorphic Coupled `Zi` Web (`CoupledZiWeb`):**
Couples an indexed family of lower-scale `Zi` units `microUnits : Idx → Zi MicroS ... V` through
partner-dependent local actions `localAct : Idx → JointS → Act → Act`, boundary atlas `atlas`
(`P3 图册`), and `macroHorizon` (`P1 境`), lifting from `microStratum` to `macroStratum` (`P4 格`). -/
structure CoupledZiWeb (Idx : Type u) (MicroS : Type z) (MicroOut : Type z)
    (JointS : Type v) (MacroOut : Type y) (Act : Type w)
    (Chan : Type x) (ChanVal : Type x)
    (Patch : Type u) (Claim : Type v) (AtlasVal : Type w) (V : Type q) where
  microStratum : Nat
  macroStratum : Nat
  sites : List Idx
  scale : OrderedScale V
  interchange : Interchange scale
  cancellative : RightCancellative scale
  microUnits : Idx → Zi MicroS MicroOut Act Chan ChanVal V
  projSite : Idx → JointS → MicroS
  localAct : Idx → JointS → Act → Act
  scaleSync : ∀ i : Idx, (microUnits i).scale = scale
  stratumSync : ∀ i : Idx, (microUnits i).stratum = microStratum
  jointNext : JointS → Act → JointS
  allowed : JointS → Act → Prop
  macroChannels : ZiModularChannels JointS Chan ChanVal Act
  macroHorizon : JointS → MacroOut
  atlas : HorizonAtlas Patch Claim AtlasVal
  siteStepConsistent : ∀ i, i ∈ sites → ∀ s a, allowed s a → GlobalSection atlas →
    (microUnits i).step (projSite i s) (localAct i s a) (projSite i (jointNext s a))
  siteRetentive : ∀ i, i ∈ sites → ZiRetentive (microUnits i)

/-- Pooled storage across all coupled micro-`Zi` units. -/
def CoupledZiWeb.pooledStorage {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (s : JointS) : V :=
  W.scale.sum W.sites (fun i => (W.microUnits i).storage (W.projSite i s))

/-- Pooled supply across all coupled micro-`Zi` units under `W.localAct`. -/
def CoupledZiWeb.pooledSupply {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (s : JointS) (a : Act) : V :=
  W.scale.sum W.sites (fun i => (W.microUnits i).supply (W.projSite i s) (W.localAct i s a))

/-- Pooled draw across all coupled micro-`Zi` units under `W.localAct`. -/
def CoupledZiWeb.pooledDraw {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (s : JointS) (a : Act) : V :=
  W.scale.sum W.sites (fun i => (W.microUnits i).draw (W.projSite i s) (W.localAct i s a))

/-- Pooled reserve floor across all coupled micro-`Zi` units. -/
def CoupledZiWeb.pooledFloor {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V) : V :=
  W.scale.sum W.sites (fun i => (W.microUnits i).floor)

private theorem siteScaleUpperTransport {MicroS MicroOut : Type z} {Act : Type w}
    {Chan ChanVal : Type x} {V : Type q}
    (U : Zi MicroS MicroOut Act Chan ChanVal V) (sc : OrderedScale V)
    (hSync : U.scale = sc) {m m' : MicroS} {a : Act} (hStep : U.step m a m') :
    sc.le (sc.add (U.storage m') (U.draw m a)) (sc.add (U.storage m) (U.supply m a)) := by
  have hD := U.dissipativeUpper m a m' hStep
  rw [hSync] at hD
  exact hD

private theorem siteScaleLowerTransport {MicroS MicroOut : Type z} {Act : Type w}
    {Chan ChanVal : Type x} {V : Type q}
    (U : Zi MicroS MicroOut Act Chan ChanVal V) (sc : OrderedScale V)
    (hSync : U.scale = sc) (hRet : ZiRetentive U) {m m' : MicroS} {a : Act} (hStep : U.step m a m') :
    sc.le (sc.add (U.storage m) (U.supply m a)) (sc.add (U.storage m') (U.draw m a)) := by
  have hR := hRet m a m' hStep
  rw [hSync] at hR
  exact hR

/-- **Endomorphic Macro-`Zi` Constructor (`CoupledZiWeb.toMacroZi`):**
Outputs a `Zi` of the **exact same `Zi` structure type** as its constituent `microUnits`,
formalizing vertical `上下` `母 ↔ 子` self-similarity. -/
def CoupledZiWeb.toMacroZi {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V) :
    Zi JointS MacroOut Act Chan ChanVal V where
  stratum := W.macroStratum
  step := fun s a s' => W.allowed s a ∧ GlobalSection W.atlas ∧ s' = W.jointNext s a
  channels := W.macroChannels
  horizon := W.macroHorizon
  scale := W.scale
  storage := W.pooledStorage
  supply := W.pooledSupply
  draw := W.pooledDraw
  floor := W.pooledFloor
  guard := fun s => W.scale.le W.pooledFloor (W.pooledStorage s) ∧ GlobalSection W.atlas
  guardFloor := fun _ h => h.1
  dissipativeUpper := fun s a s' hStep => by
    obtain ⟨hAllow, hGlue, hEq⟩ := hStep
    rw [hEq]
    exact OrderedScale.sumPairedLe W.scale W.interchange
      (fun i => (W.microUnits i).storage (W.projSite i (W.jointNext s a)))
      (fun i => (W.microUnits i).draw (W.projSite i s) (W.localAct i s a))
      (fun i => (W.microUnits i).storage (W.projSite i s))
      (fun i => (W.microUnits i).supply (W.projSite i s) (W.localAct i s a))
      W.sites
      (fun i hi =>
        siteScaleUpperTransport (W.microUnits i) W.scale (W.scaleSync i)
          (W.siteStepConsistent i hi s a hAllow hGlue))

theorem coupledZiWebMacroRetentive
    {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V) :
    ZiRetentive W.toMacroZi := by
  intro s a s' hStep
  obtain ⟨hAllow, hGlue, hEq⟩ := hStep
  rw [hEq]
  exact OrderedScale.sumPairedLe W.scale W.interchange
    (fun i => (W.microUnits i).storage (W.projSite i s))
    (fun i => (W.microUnits i).supply (W.projSite i s) (W.localAct i s a))
    (fun i => (W.microUnits i).storage (W.projSite i (W.jointNext s a)))
    (fun i => (W.microUnits i).draw (W.projSite i s) (W.localAct i s a))
    W.sites
    (fun i hi =>
      siteScaleLowerTransport (W.microUnits i) W.scale (W.scaleSync i)
        (W.siteRetentive i hi)
        (W.siteStepConsistent i hi s a hAllow hGlue))

/-- **`ziComposeEmergesMacroZi` (`小「子」持续相合，复生大「子」`, P2 construction, `0` axioms):**
When a coupled web of micro-`Zi` units satisfies `P1` (`闭蕴`), `P2` (`耗不逾补`), `P3` (`环贯`),
and `P4` (`QuoteSeam.wellStratified` `microStratum < macroStratum`), `W.toMacroZi` emerges as a
retentive, macro-coherent, coinductively viable (`ViableBasin`) `Zi` at `W.macroStratum`. -/
@[pillar P2 construction, refines Dao.Core.Persistence.neutralPairGfpViability]
theorem ziComposeEmergesMacroZi
    {Idx : Type u} {MicroS MicroOut : Type z}
    {JointS : Type v} {MacroOut : Type y} {Act : Type w}
    {Chan ChanVal : Type x}
    {Patch : Type u} {Claim : Type v} {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (sectionMap : MacroOut → JointS) (hSection : ∀ b, W.macroHorizon (sectionMap b) = b)
    (hP1Dyn : ∀ s₁ s₂, W.macroHorizon s₁ = W.macroHorizon s₂ → ∀ a,
      W.macroHorizon (W.jointNext s₁ a) = W.macroHorizon (W.jointNext s₂ a))
    (hP1Guard : StaticXiang W.macroHorizon W.toMacroZi.guard)
    (hP2Net : ∀ s a, W.allowed s a → W.scale.le (W.pooledDraw s a) (W.pooledSupply s a))
    (hP3Glue : GlobalSection W.atlas)
    (hP4Lift : W.microStratum < W.macroStratum)
    {s₀ : JointS} (hInitFloor : W.scale.le W.pooledFloor (W.pooledStorage s₀)) :
    (QuoteSeam.wellStratified ⟨W.microStratum, W.macroStratum, none⟩ ∧
      W.microStratum ≠ W.macroStratum) ∧
    ZiRetentive W.toMacroZi ∧
    ZiMacroCoherent W.toMacroZi W.jointNext W.toMacroZi.guard ∧
    W.toMacroZi.ViableBasin s₀ := by
  have hNe : W.microStratum ≠ W.macroStratum := fun hEq =>
    Nat.lt_irrefl W.microStratum (hEq ▸ hP4Lift)
  have hDx := (dynamicXiangExistsIffYunClosed W.macroHorizon W.jointNext sectionMap hSection).mpr hP1Dyn
  have hRet := coupledZiWebMacroRetentive W
  have hGuard0 : W.toMacroZi.guard s₀ := ⟨hInitFloor, hP3Glue⟩
  have hViable : W.toMacroZi.ViableBasin s₀ :=
    (gfpStepViabilityIffCert W.toMacroZi.toProcess W.toMacroZi.guard s₀).mpr
      ⟨W.toMacroZi.guard, hGuard0, fun _ h => h, fun s a _ hStep hGs =>
        ⟨ziRetentiveReplenishPreservesFloor W.toMacroZi W.cancellative
          hRet hGs.1 (hP2Net s a hStep.1) hStep, hGs.2⟩⟩
  exact ⟨⟨hP4Lift, hNe⟩, hRet, ⟨hP1Guard, hDx⟩, hViable⟩

/-! ### 4.1 Cross-Coupled Two-Stage Vertical `上下` Iteration (`微域 [0] ↠ 中域 [1] ↠ 宏域 [2]`) -/

/-- Boolean exclusive-or used for genuine cross-unit phase coupling. -/
def bxorBool : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

private def trivialTwoUnitAtlas : HorizonAtlas Unit Unit Bool where
  covers _ _ := True
  admissible _ _ := True

private theorem trivialTwoUnitAtlasGlues : GlobalSection trivialTwoUnitAtlas :=
  ⟨fun _ => true, fun _ => trivial⟩

/-- Elementary Level-0 micro-`Zi` (`stratum = 0`, `Act := Bool`, `Chan := Nat`, `ChanVal := Bool`):
action `a` selectively toggles the micro-oscillator phase `cond a (!b) b` while surgical `intervene`
writes `a` directly to the micro-phase. -/
def baseMicroZi : Zi Bool Bool Bool Nat Bool Nat where
  stratum := 0
  step := fun b a b' => b' = cond a (!b) b
  channels :=
    { readChan := fun _ b => b
      intervene := fun _ a _ => a
      causalScope := fun _ _ => True
      scopeRefl := fun _ => trivial }
  horizon := id
  scale := natOrderedScale
  storage := fun _ => 1
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 1
  guard := fun _ => 1 ≤ 1
  guardFloor := fun _ h => h
  dissipativeUpper := fun _ _ _ _ => Nat.le_refl 2

/-- Two-site surgical channel multiplexer on `Bool × Bool` (`c = 0` addresses left micro-unit,
`c ≠ 0` addresses right micro-unit) with genuine inter-site surgical write isolation. -/
def stageOneChannels : ZiModularChannels (Bool × Bool) Nat Bool Bool where
  readChan c s := cond (Nat.beq c 0) s.1 s.2
  intervene c a s := cond (Nat.beq c 0) (a, s.2) (s.1, a)
  causalScope c₁ c₂ := Nat.beq c₁ 0 = Nat.beq c₂ 0
  scopeRefl _ := rfl

theorem stageOneChannelsWriteIsolated : ZiWriteIsolated stageOneChannels := by
  intro c₁ c₂ _ _ hNotScope
  cases c₁ with
  | zero =>
    cases c₂ with
    | zero => exact False.elim (hNotScope rfl)
    | succ _ => rfl
  | succ _ =>
    cases c₂ with
    | zero => rfl
    | succ _ => exact False.elim (hNotScope rfl)

/-- Stage-1 coupling web (`stratum 0 ↠ stratum 1`): micro-unit `false` (`s.1`) actively drives
micro-unit `true` (`s.2`) via `localAct true s a := bxorBool s.1 a` (`jointNext s a` cross-couples
`s.1` into `s.2`!), while `stageOneChannels` maintains surgical write isolation across sites `0, 1`. -/
def stageOneWeb :
    CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat where
  microStratum := 0
  macroStratum := 1
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => baseMicroZi
  projSite := fun idx s => match idx with | false => s.1 | true => s.2
  localAct := fun idx s a => match idx with | false => a | true => bxorBool s.1 a
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s a => (cond a (!s.1) s.1, cond (bxorBool s.1 a) (!s.2) s.2)
  allowed := fun _ _ => True
  macroChannels := stageOneChannels
  macroHorizon := Prod.fst
  atlas := trivialTwoUnitAtlas
  siteStepConsistent := fun idx _ _ _ _ _ => by cases idx <;> rfl
  siteRetentive := fun _ _ _ _ _ _ => Nat.le_refl 2

private def slotTagFour : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 3

/-- Four-site surgical channel multiplexer on `(Bool × Bool) × (Bool × Bool)` routing channels
`0, 1` to meso-unit 1 (`stageOneChannels`) and `2, 3+` to meso-unit 2 (`stageOneChannels`). -/
def stageTwoChannels : ZiModularChannels ((Bool × Bool) × (Bool × Bool)) Nat Bool Bool where
  readChan c s :=
    match c with
    | 0 => s.1.1
    | 1 => s.1.2
    | 2 => s.2.1
    | _ => s.2.2
  intervene c a s :=
    match c with
    | 0 => ((a, s.1.2), s.2)
    | 1 => ((s.1.1, a), s.2)
    | 2 => (s.1, (a, s.2.2))
    | _ => (s.1, (s.2.1, a))
  causalScope c₁ c₂ := slotTagFour c₁ = slotTagFour c₂
  scopeRefl _ := rfl

theorem stageTwoChannelsWriteIsolated : ZiWriteIsolated stageTwoChannels := by
  intro c₁ c₂ _ _ hNotScope
  cases c₁ with
  | zero =>
    cases c₂ with
    | zero => exact False.elim (hNotScope rfl)
    | succ k₂ =>
      cases k₂ with
      | zero => rfl
      | succ m₂ =>
        cases m₂ <;> rfl
  | succ k₁ =>
    cases k₁ with
    | zero =>
      cases c₂ with
      | zero => rfl
      | succ k₂ =>
        cases k₂ with
        | zero => exact False.elim (hNotScope rfl)
        | succ m₂ =>
          cases m₂ <;> rfl
    | succ m₁ =>
      cases m₁ with
      | zero =>
        cases c₂ with
        | zero => rfl
        | succ k₂ =>
          cases k₂ with
          | zero => rfl
          | succ m₂ =>
            cases m₂ with
            | zero => exact False.elim (hNotScope rfl)
            | succ _ => rfl
      | succ _ =>
        cases c₂ with
        | zero => rfl
        | succ k₂ =>
          cases k₂ with
          | zero => rfl
          | succ m₂ =>
            cases m₂ with
            | zero => rfl
            | succ _ => exact False.elim (hNotScope rfl)

/-- Stage-2 coupling web (`stratum 1 ↠ stratum 2`): consumes two emergent `stageOneWeb.toMacroZi`
meso-`Zi` units directly as `microUnits`, cross-couples meso-unit 1's horizon `s.1.1` into
meso-unit 2's action (`localAct true s a := bxorBool s.1.1 a`), and lifts surgical write isolation
across all 4 micro-channels (`stageTwoChannels`). -/
def stageTwoWeb :
    CoupledZiWeb Bool (Bool × Bool) Bool ((Bool × Bool) × (Bool × Bool)) Bool Bool
      Nat Bool Unit Unit Bool Nat where
  microStratum := 1
  macroStratum := 2
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => stageOneWeb.toMacroZi
  projSite := fun idx s => match idx with | false => s.1 | true => s.2
  localAct := fun idx s a => match idx with | false => a | true => bxorBool s.1.1 a
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s a =>
    (stageOneWeb.jointNext s.1 a, stageOneWeb.jointNext s.2 (bxorBool s.1.1 a))
  allowed := fun _ _ => True
  macroChannels := stageTwoChannels
  macroHorizon := fun s => s.1.1
  atlas := trivialTwoUnitAtlas
  siteStepConsistent := fun idx _ _ _ _ _ => by
    cases idx <;> exact ⟨trivial, trivialTwoUnitAtlasGlues, rfl⟩
  siteRetentive := fun _ _ => coupledZiWebMacroRetentive stageOneWeb

/-- **Cross-Coupled Two-Stage Self-Similar Emergence (`ziVerticalTwoStageIteration`, `0` axioms):**
Applies `ziComposeEmergesMacroZi` twice in succession (`微域 [0] ↠ 中域 [1] ↠ 宏域 [2]`):
1. Genuine cross-unit coupling holds (`stageOneWeb.jointNext (true, false) false = (true, true)` ≠
   `(true, false)` because unit 1 flips unit 2);
2. Non-vacuous multi-channel `ZiWriteIsolated` holds at both emergent scales (`¬ causalScope 0 1`
   at stratum 1 and `¬ causalScope 0 2` at stratum 2);
3. Both emergent `Zi` units (`floor = 2` and `floor = 4`) satisfy `ZiMacroCoherent` and `ViableBasin`. -/
theorem ziVerticalTwoStageIteration :
    stageOneWeb.toMacroZi.stratum = 1 ∧
    stageTwoWeb.toMacroZi.stratum = 2 ∧
    stageOneWeb.jointNext (true, false) false = (true, true) ∧
    ZiWriteIsolated stageOneWeb.toMacroZi.channels ∧
    ¬ stageOneWeb.toMacroZi.channels.causalScope 0 1 ∧
    ZiWriteIsolated stageTwoWeb.toMacroZi.channels ∧
    ¬ stageTwoWeb.toMacroZi.channels.causalScope 0 2 ∧
    ZiMacroCoherent stageOneWeb.toMacroZi stageOneWeb.jointNext stageOneWeb.toMacroZi.guard ∧
    stageOneWeb.toMacroZi.ViableBasin (true, false) ∧
    ZiMacroCoherent stageTwoWeb.toMacroZi stageTwoWeb.jointNext stageTwoWeb.toMacroZi.guard ∧
    stageTwoWeb.toMacroZi.ViableBasin ((true, false), (false, true)) := by
  have hStage1 := ziComposeEmergesMacroZi stageOneWeb
    (fun b => (b, false)) (fun _ => rfl)
    (fun _ _ hAg a => congrArg (fun b => cond a (!b) b) hAg)
    (fun _ hx _ _ => hx)
    (fun _ _ _ => Nat.le_refl 2)
    trivialTwoUnitAtlasGlues
    Nat.zero_lt_one
    (s₀ := (true, false)) (Nat.le_refl 2)
  have hStage2 := ziComposeEmergesMacroZi stageTwoWeb
    (fun b => ((b, false), (false, false))) (fun _ => rfl)
    (fun _ _ hAg a => congrArg (fun b => cond a (!b) b) hAg)
    (fun _ hx _ _ => hx)
    (fun _ _ _ => Nat.le_refl 4)
    trivialTwoUnitAtlasGlues
    (Nat.succ_lt_succ Nat.zero_lt_one)
    (s₀ := ((true, false), (false, true))) (Nat.le_refl 4)
  have hSep1 : ¬ stageOneWeb.toMacroZi.channels.causalScope 0 1 :=
    fun h => Bool.noConfusion h
  have hSep2 : ¬ stageTwoWeb.toMacroZi.channels.causalScope 0 2 :=
    fun h => Nat.noConfusion h
  exact ⟨rfl, rfl, rfl, stageOneChannelsWriteIsolated, hSep1,
    stageTwoChannelsWriteIsolated, hSep2,
    hStage1.2.2.1, hStage1.2.2.2, hStage2.2.2.1, hStage2.2.2.2⟩

/-! ### 4.2 Three Concrete Pillar-Breakdown Countermodels Defeating Macro-`子` Emergence -/

private def dummyChannels (S : Type u) : ZiModularChannels S Unit Unit Unit where
  readChan _ _ := ()
  intervene _ _ s := s
  causalScope _ _ := True
  scopeRefl _ := trivial

private def permissiveBoolMicroZi : Zi Bool Bool Unit Unit Unit Nat where
  stratum := 0
  step := fun _ _ _ => True
  channels := dummyChannels Bool
  horizon := id
  scale := natOrderedScale
  storage := fun _ => 1
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 1
  guard := fun _ => 1 ≤ 1
  guardFloor := fun _ h => h
  dissipativeUpper := fun _ _ _ _ => Nat.le_refl 2

/-- Torn transition swapping observable and hidden coordinates (`裂蕴`). -/
def tornPairNext (s : Bool × Bool) (_ : Unit) : Bool × Bool :=
  (s.2, s.1)

/-- Countermodel Web 1 (`P1 裂蕴`): `P2` neutral reserve and `P3` global gluing hold, but
`tornPairNext` tears `Prod.fst` preimages apart. -/
def brokenPillarOneWeb :
    CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Unit Unit Unit Unit Unit Bool Nat where
  microStratum := 0
  macroStratum := 1
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => permissiveBoolMicroZi
  projSite := fun idx s => match idx with | false => s.1 | true => s.2
  localAct := fun _ _ a => a
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := tornPairNext
  allowed := fun _ _ => True
  macroChannels := dummyChannels (Bool × Bool)
  macroHorizon := Prod.fst
  atlas := trivialTwoUnitAtlas
  siteStepConsistent := fun _ _ _ _ _ _ => trivial
  siteRetentive := fun _ _ _ _ _ _ => Nat.le_refl 2

/-- **Hypothesis-Independence Countermodel 1 (`P1 裂蕴` Prevents `DynamicXiang` on `brokenPillarOneWeb`, `0` axioms):**
`brokenPillarOneWeb` satisfies pooled budget (`P2`), `GlobalSection` (`P3`), and stratum lift,
showing that `DynamicXiang` / `ZiMacroCoherent` fails independently when `tornPairNext` tears
`Prod.fst` preimages. -/
theorem pillarOneSplitDefeatsMacroZi :
    (∀ s a, brokenPillarOneWeb.pooledDraw s a ≤ brokenPillarOneWeb.pooledSupply s a) ∧
    GlobalSection brokenPillarOneWeb.atlas ∧
    brokenPillarOneWeb.microStratum < brokenPillarOneWeb.macroStratum ∧
    ¬ ZiMacroCoherent brokenPillarOneWeb.toMacroZi brokenPillarOneWeb.jointNext
        brokenPillarOneWeb.toMacroZi.guard := by
  refine ⟨fun _ _ => Nat.le_refl 2, trivialTwoUnitAtlasGlues, Nat.zero_lt_one, ?_⟩
  rintro ⟨_, dx, hp, hn⟩
  have hPres := dynamicXiangPreservesYun dx
    (s := (true, true)) (t := (true, false)) (by rw [hp]; rfl) ()
  rw [hp, hn] at hPres
  exact Bool.noConfusion hPres

private def unfedNatMicroZi : Zi Nat Nat Unit Unit Unit Nat where
  stratum := 0
  step := fun n _ n' => 1 ≤ n ∧ n' = n - 1
  channels := dummyChannels Nat
  horizon := id
  scale := natOrderedScale
  storage := id
  supply := fun _ _ => 0
  draw := fun _ _ => 1
  floor := 1
  guard := fun n => 1 ≤ n
  guardFloor := fun _ h => h
  dissipativeUpper := fun n _ n' hStep => by
    change n' + 1 ≤ n + 0
    rw [Nat.add_zero, hStep.2, subAddCancel hStep.1]
    exact Nat.le_refl n

/-- Countermodel Web 2 (`P2 竭`): `P1` lossless horizon and `P3` global gluing hold,
but two coupled `unfedNatMicroZi` units draw `1` each with `0` supply (`耗 逾 补`). -/
def brokenPillarTwoWeb :
    CoupledZiWeb Bool Nat Nat (Nat × Nat) (Nat × Nat) Unit Unit Unit Unit Unit Bool Nat where
  microStratum := 0
  macroStratum := 1
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => unfedNatMicroZi
  projSite := fun idx s => match idx with | false => s.1 | true => s.2
  localAct := fun _ _ a => a
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s _ => (s.1 - 1, s.2 - 1)
  allowed := fun s _ => 1 ≤ s.1 ∧ 1 ≤ s.2
  macroChannels := dummyChannels (Nat × Nat)
  macroHorizon := id
  atlas := trivialTwoUnitAtlas
  siteStepConsistent := fun idx _ _ _ hAllow _ => by
    cases idx with
    | false => exact ⟨hAllow.1, rfl⟩
    | true => exact ⟨hAllow.2, rfl⟩
  siteRetentive := fun _ _ n _ n' hStep => by
    change n + 0 ≤ n' + 1
    rw [Nat.add_zero, hStep.2, subAddCancel hStep.1]
    exact Nat.le_refl n

/-- **Hypothesis-Independence Countermodel 2 (`P2 竭` Halts Infinite Runs on `brokenPillarTwoWeb`, `0` axioms):**
`brokenPillarTwoWeb` satisfies `ZiMacroCoherent` (`P1`), `GlobalSection` (`P3`), and stratum lift,
showing that net deficit (`pooledSupply = 0 < 2`) independently halts every infinite trajectory
in finite steps (note: invariant-only `ViableBasin` can still hold at finite states before exhaustion;
liveness requires `CanStep` as in `Unit`/`JointKernel`). -/
theorem pillarTwoDrainDefeatsMacroZi :
    ZiMacroCoherent brokenPillarTwoWeb.toMacroZi brokenPillarTwoWeb.jointNext
      brokenPillarTwoWeb.toMacroZi.guard ∧
    GlobalSection brokenPillarTwoWeb.atlas ∧
    brokenPillarTwoWeb.microStratum < brokenPillarTwoWeb.macroStratum ∧
    (∀ (x : Nat → Nat × Nat) (a : Nat → Unit),
      ¬ ∀ t : Nat, brokenPillarTwoWeb.toMacroZi.step (x t) (a t) (x (t + 1))) := by
  have hStat : StaticXiang brokenPillarTwoWeb.toMacroZi.horizon
      brokenPillarTwoWeb.toMacroZi.guard := by
    intro s₁ hs₁ s₂ hEq
    change s₁ = s₂ at hEq
    rw [← hEq]
    exact hs₁
  let dxId : DynamicXiang (Nat × Nat) (Nat × Nat) Unit :=
    { proj := brokenPillarTwoWeb.toMacroZi.horizon
      microNext := brokenPillarTwoWeb.jointNext
      reduced := brokenPillarTwoWeb.jointNext
      equivariant := fun _ _ => rfl }
  have hHalt : ∀ (x : Nat → Nat × Nat) (a : Nat → Unit),
      ¬ ∀ t : Nat, brokenPillarTwoWeb.toMacroZi.step (x t) (a t) (x (t + 1)) :=
    fun x a => ziDiscreteUnfedExhausts brokenPillarTwoWeb.toMacroZi rfl
      (fun _ _ => rfl) (fun _ _ => Nat.le_succ 1) x a
  exact ⟨⟨hStat, ⟨dxId, rfl, rfl⟩⟩, trivialTwoUnitAtlasGlues, Nat.zero_lt_one, hHalt⟩

/-- Countermodel Web 3 (`P3 环阻 / 环戾`): three `permissiveBoolMicroZi` units coupled across
`mobiusAtlas` obey local triviality, pairwise overlap consistency, `P1`, and `P2`, yet the 3-cycle
parity twist obstructs global gluing. -/
def brokenPillarThreeWeb :
    CoupledZiWeb TriPatch Bool Bool Bool Bool Unit Unit Unit TriPatch TriClaim Bool Nat where
  microStratum := 0
  macroStratum := 1
  sites := [.p0, .p1, .p2]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => permissiveBoolMicroZi
  projSite := fun _ s => s
  localAct := fun _ _ a => a
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s _ => s
  allowed := fun _ _ => True
  macroChannels := dummyChannels Bool
  macroHorizon := id
  atlas := mobiusAtlas
  siteStepConsistent := fun _ _ _ _ _ _ => trivial
  siteRetentive := fun _ _ _ _ _ _ => Nat.le_refl 2

/-- **Hypothesis-Independence Countermodel 3 (`P3 环戾` Twist Holonomy Empties `GlobalSection` on `brokenPillarThreeWeb`, `0` axioms):**
Every patch of `brokenPillarThreeWeb` is locally trivial, pairwise overlap-consistent, and pooled-budget
neutral (`P2`), yet `mobiusTwistHolonomy` refutes `GlobalSection` (and thus `ViableBasin`, since
`toMacroZi.guard` explicitly includes `GlobalSection W.atlas`) and forbids any flat context-free
`StaticXiang`. -/
theorem pillarThreeTwistDefeatsMacroZi :
    LocalTriviality brokenPillarThreeWeb.atlas ∧
    PairwiseOverlapConsistent brokenPillarThreeWeb.atlas ∧
    (∀ s a, brokenPillarThreeWeb.pooledDraw s a ≤ brokenPillarThreeWeb.pooledSupply s a) ∧
    ¬ GlobalSection brokenPillarThreeWeb.atlas ∧
    (∀ s : Bool, ¬ brokenPillarThreeWeb.toMacroZi.ViableBasin s) ∧
    (∀ σ : (k : TriPatch) → LocalSection mobiusAtlas k,
      ¬ StaticXiang (patchForgetHorizon mobiusAtlas) (FlatSectionPred σ)) := by
  have hMob := mobiusTricycleLocallyValidNoGlobal
  have hNoViable : ∀ s : Bool, ¬ brokenPillarThreeWeb.toMacroZi.ViableBasin s := by
    intro s hV
    have hGuard : brokenPillarThreeWeb.toMacroZi.guard s :=
      (gfpStepViability brokenPillarThreeWeb.toMacroZi.toProcess
        brokenPillarThreeWeb.toMacroZi.guard s).mp hV s
        (Reach.refl brokenPillarThreeWeb.toMacroZi.toProcess s)
    exact hMob.2.2.1 hGuard.2
  exact ⟨hMob.1, hMob.2.1, fun _ _ => Nat.le_refl 3, hMob.2.2.1, hNoViable, hMob.2.2.2⟩

/-! ## 5. Emergent `临` (`LinSection`) & `名` (`StructMingCondensation`) Inside a Macro-`子` (M1–M5) -/

/-- Epistemic four-mode ledger over `SituationOperator.Stratum` (`理 [s1] · 验 [s2] · 愿 [s3] · 闻 [uStratum]`). -/
structure ModeLedger where
  stratum : Stratum
  yuanTags : List Nat
  yanGuards : List Nat

/-- Clean analytic `理` (`S1`) ledger with zero empirical `验` guards and zero normative `愿` tags. -/
def ModeLedger.cleanLi : ModeLedger :=
  { stratum := .s1, yuanTags := [], yanGuards := [] }

/-- Normative `愿` (`S3`) ledger carrying explicit evaluative tags. -/
def ModeLedger.ofYuan (tags : List Nat) : ModeLedger :=
  { stratum := .s3, yuanTags := tags, yanGuards := [] }

/-- Isolated `闻` (`U` — unverified hearsay/surface claim) ledger. -/
def ModeLedger.ofWen : ModeLedger :=
  { stratum := .uStratum, yuanTags := [], yanGuards := [] }

/-- Predicate characterizing a pure, untainted `理` (`S1`) ledger. -/
def IsCleanS1Ledger (m : ModeLedger) : Prop :=
  m.stratum = .s1 ∧ m.yuanTags = [] ∧ m.yanGuards = []

private def isWenBool : Stratum → Bool
  | .uStratum => true
  | .s1 => false
  | .s2 => false
  | .s3 => false

/-- Numeric Lattice Rank on non-`闻` modes (`理 = 1 ≤ 验 = 2 ≤ 愿 = 3`, `闻 = 4` quarantine ceiling). -/
def stratumRank : Stratum → Nat
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3
  | .uStratum => 4

/-- Total conservative fork-join across `理 · 验 · 愿 · 闻`:
any `闻` (`uStratum`) branch quarantines the merged stratum to `.uStratum`; otherwise takes the
upper join across `.s1 ≤ .s2 ≤ .s3`. -/
def forkJoinStratum (a b : Stratum) : Stratum :=
  match a with
  | .uStratum => .uStratum
  | .s3 =>
    match b with
    | .uStratum => .uStratum
    | .s3 => .s3
    | .s2 => .s3
    | .s1 => .s3
  | .s2 =>
    match b with
    | .uStratum => .uStratum
    | .s3 => .s3
    | .s2 => .s2
    | .s1 => .s2
  | .s1 =>
    match b with
    | .uStratum => .uStratum
    | .s3 => .s3
    | .s2 => .s2
    | .s1 => .s1

/-- Conservative upper join of two `ModeLedger` records upon counterfactual rollback (`退临`). -/
def forkJoinLedger (m₁ m₂ : ModeLedger) : ModeLedger :=
  cond (isWenBool m₁.stratum || isWenBool m₂.stratum)
    ModeLedger.ofWen
    { stratum := forkJoinStratum m₁.stratum m₂.stratum
      yuanTags := m₁.yuanTags ++ m₂.yuanTags
      yanGuards := m₁.yanGuards ++ m₂.yanGuards }

/-- Active empirical `验` (`S2`) `LueGuard` entry tracked inside a running `LinSection` (`临`). -/
structure CalibratedGuardEntry where
  guardId : Nat
  homeHorizon : Nat
  intact : Bool

/-- Snapshot pushed onto a macro-`子`'s internal rehearsal stack during `暂临` (`若`) or `以`. -/
structure RehearsalFrame (State : Type u) (Outer : Type y) where
  savedState : State
  savedFocus : Outer
  savedHorizon : Nat
  savedGuards : List CalibratedGuardEntry
  frameDraw : Nat

/-- Bounded candidate-resolution pool with absorbing `.ambiguityOverflow` element. -/
inductive AmbiguityPool (α : Type u) where
  | resolved (branches : List α)
  | ambiguityOverflow (estimatedBranches : Nat)

/-- Singleton injection for `AmbiguityPool` (note: `AmbiguityPool` with `ambBind` is not a monad). -/
def ambPure {α : Type u} (x : α) : AmbiguityPool α :=
  .resolved [x]

private def isAllowBool : TriVerdict → Bool
  | .allow => true
  | .openLocus => false
  | .reject => false

private def allAllowList : List TriVerdict → Bool
  | [] => true
  | v :: vs => isAllowBool v && allAllowList vs

/-- Capacity-gated sequential branch composition for `AmbiguityPool` (NOT a monadic bind):
short-circuits fail-closed to `.ambiguityOverflow` whenever accumulated branches exceed `cap`.
Note: at capacity `cap = 2`, `ambBind` is not associative—for example,
`ambBind 2 (ambBind 2 (ambPure ()) k₁) k₂` can return `.ambiguityOverflow 3` when `k₁ ()` produces
3 branches, whereas `ambBind 2 (ambPure ()) (fun a => ambBind 2 (k₁ a) k₂)` returns `.resolved []`
when `k₂` maps every branch to `.resolved []`. -/
def ambBind {α : Type u} {β : Type v} (cap : Nat)
    (ma : AmbiguityPool α) (k : α → AmbiguityPool β) : AmbiguityPool β :=
  match ma with
  | .ambiguityOverflow n => .ambiguityOverflow n
  | .resolved xs =>
    let rec stepList : List α → AmbiguityPool β
      | [] => .resolved []
      | a :: rest =>
        match k a with
        | .ambiguityOverflow m => .ambiguityOverflow m
        | .resolved ys =>
          match stepList rest with
          | .ambiguityOverflow m => .ambiguityOverflow m
          | .resolved zs =>
            let combined := ys ++ zs
            cond (Nat.blt cap combined.length)
              (.ambiguityOverflow combined.length)
              (.resolved combined)
    stepList xs

/-- Fail-closed adjudication over `AmbiguityPool TriVerdict` (`Openness.TriVerdict`):
`.ambiguityOverflow` and `.resolved []` map to `.openLocus` (`缺`); `.resolved (b :: bs)` maps to
`.allow` (`定`) iff every branch is `.allow`. -/
def adjudicateAmbiguity (pool : AmbiguityPool TriVerdict) : TriVerdict :=
  match pool with
  | .ambiguityOverflow _ => .openLocus
  | .resolved [] => .openLocus
  | .resolved (b :: bs) =>
    cond (allAllowList (b :: bs)) .allow .openLocus

/-- Total metabolic draw consumed by active transient rehearsal frames inside `临`. -/
def totalRehearsalDraw {State : Type u} {Outer : Type y} :
    List (RehearsalFrame State Outer) → Nat
  | [] => 0
  | f :: fs => f.frameDraw + totalRehearsalDraw fs

/-- Active branch count occupying concurrent channel slots inside `临`. -/
def activeBranchSlots {α : Type u} : AmbiguityPool α → Nat
  | .resolved xs => xs.length
  | .ambiguityOverflow _ => 0

/-- **`LinSection` (`临` — Sequential Running Section of a Host Macro-`子`):**
Emerges strictly inside a `Nat`-scaled host `Zi` as a low-dissipation counterfactual sandbox. -/
structure LinSection {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x}
    (host : Zi State Outer Act Chan ChanVal Nat) (Cand : Type) where
  hostState : State
  focus : Outer
  focusSync : focus = host.horizon hostState
  activeHorizon : Nat
  s2Guards : List CalibratedGuardEntry
  frames : List (RehearsalFrame State Outer)
  modeLedger : ModeLedger
  candidates : AmbiguityPool Cand

/-- Metabolic headroom & crowding envelope (`P2 × P3`) of a `LinSection` inside `host`:
`host.floor + rehearsalDraw + branchCrowding 不逾 host.storage hostState`. -/
def LinWithinHeadroom {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (crowdingPerSlot : Nat) : Prop :=
  host.floor + totalRehearsalDraw lin.frames +
    activeBranchSlots lin.candidates * crowdingPerSlot ≤ host.storage lin.hostState

/-! ### 5.1 (M1) Bounded Rehearsal Depth & Branch Capacity from `P2` Headroom × `P3` Crowding -/

private theorem uniformFrameUpkeepLeTotal {State : Type u} {Outer : Type y}
    (upkeep : Nat) :
    ∀ fs : List (RehearsalFrame State Outer),
      (∀ f, f ∈ fs → upkeep ≤ f.frameDraw) → fs.length * upkeep ≤ totalRehearsalDraw fs
  | [], _ => by
    change 0 * upkeep ≤ 0
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | f :: fs, hMin => by
    have hHead : upkeep ≤ f.frameDraw := hMin f (.head fs)
    have hTail : fs.length * upkeep ≤ totalRehearsalDraw fs :=
      uniformFrameUpkeepLeTotal upkeep fs (fun g hg => hMin g (.tail f hg))
    change (fs.length + 1) * upkeep ≤ f.frameDraw + totalRehearsalDraw fs
    rw [addMulSplit fs.length 1 upkeep, Nat.one_mul, Nat.add_comm (fs.length * upkeep) upkeep]
    exact Nat.add_le_add hHead hTail

/-- **(M1a — `linHeadroomBoundsRehearsalDepth`, `0` axioms):**
Derived directly from `P2` reserve headroom `storage - floor` with zero external finiteness axiom. -/
theorem linHeadroomBoundsRehearsalDepth
    {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (crowdingPerSlot frameUpkeep : Nat)
    (hPosUpkeep : 1 ≤ frameUpkeep)
    (hFrameMin : ∀ f, f ∈ lin.frames → frameUpkeep ≤ f.frameDraw)
    (hWithin : LinWithinHeadroom lin crowdingPerSlot) :
    lin.frames.length * frameUpkeep ≤ host.storage lin.hostState - host.floor ∧
    lin.frames.length ≤ host.storage lin.hostState - host.floor := by
  have hDrawGe := uniformFrameUpkeepLeTotal frameUpkeep lin.frames hFrameMin
  have hBase : host.floor + lin.frames.length * frameUpkeep ≤ host.storage lin.hostState := by
    have h1 : host.floor + lin.frames.length * frameUpkeep ≤
        host.floor + totalRehearsalDraw lin.frames :=
      Nat.add_le_add_left hDrawGe host.floor
    have h2 : host.floor + totalRehearsalDraw lin.frames ≤
        host.floor + totalRehearsalDraw lin.frames +
          activeBranchSlots lin.candidates * crowdingPerSlot :=
      Nat.le_add_right _ _
    exact Nat.le_trans h1 (Nat.le_trans h2 hWithin)
  have hSub : lin.frames.length * frameUpkeep ≤ host.storage lin.hostState - host.floor :=
    leSubOfAddLe hBase
  have hLenLe : lin.frames.length ≤ lin.frames.length * frameUpkeep := by
    have hOne := Nat.mul_le_mul_left lin.frames.length hPosUpkeep
    rw [Nat.mul_one] at hOne
    exact hOne
  exact ⟨hSub, Nat.le_trans hLenLe hSub⟩

/-- **(M1b — `linCrowdingBoundsBranchWidth`, `P2 × P3` Joint Capacity Bound, `0` axioms):**
Rehearsal depth and concurrent branch width are jointly bounded by `storage - floor`. -/
theorem linCrowdingBoundsBranchWidth
    {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (crowdingPerSlot frameUpkeep : Nat)
    (hFrameMin : ∀ f, f ∈ lin.frames → frameUpkeep ≤ f.frameDraw)
    (hWithin : LinWithinHeadroom lin crowdingPerSlot) :
    lin.frames.length * frameUpkeep + activeBranchSlots lin.candidates * crowdingPerSlot ≤
      host.storage lin.hostState - host.floor := by
  have hDrawGe := uniformFrameUpkeepLeTotal frameUpkeep lin.frames hFrameMin
  have hSum : host.floor + (lin.frames.length * frameUpkeep +
      activeBranchSlots lin.candidates * crowdingPerSlot) ≤ host.storage lin.hostState := by
    rw [← Nat.add_assoc]
    exact Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add_left hDrawGe host.floor) _)
      hWithin
  exact leSubOfAddLe hSum

/-! ### 5.2 (M2) Transient Rehearsal Rollback (`暂临 / 退临`) & Fork Hygiene Law -/

/-- Push a transient counterfactual rehearsal snapshot (`暂临 / 若`). -/
def enterRehearsal {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (tentativeState : State) (tentativeHorizon : Nat)
    (upkeep : Nat) : LinSection host Cand where
  hostState := tentativeState
  focus := host.horizon tentativeState
  focusSync := rfl
  activeHorizon := tentativeHorizon
  s2Guards := lin.s2Guards
  frames := ⟨lin.hostState, lin.focus, lin.activeHorizon, lin.s2Guards, upkeep⟩ :: lin.frames
  modeLedger := lin.modeLedger
  candidates := lin.candidates

/-- Pop a transient rehearsal frame (`退临`), restoring saved state, focus, active horizon, and
`验` guards while conservatively joining `branchEffect` (`愿 / 闻` taint) into `modeLedger`. -/
def rollbackRehearsal {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (branchEffect : ModeLedger) :
    LinSection host Cand :=
  match lin.frames with
  | [] =>
    { lin with modeLedger := forkJoinLedger lin.modeLedger branchEffect }
  | top :: rest =>
    { hostState := top.savedState
      focus := host.horizon top.savedState
      focusSync := rfl
      activeHorizon := top.savedHorizon
      s2Guards := top.savedGuards
      frames := rest
      modeLedger := forkJoinLedger lin.modeLedger branchEffect
      candidates := lin.candidates }

private theorem forkJoinRankMonotone (a b : Stratum) :
    stratumRank a ≤ stratumRank (forkJoinStratum a b) ∧
    stratumRank b ≤ stratumRank (forkJoinStratum a b) := by
  cases a <;> cases b <;>
    exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- **(M2 — `linRollbackPreservesViabilityAndForkHygiene`, `0` axioms):**
Entering `enterRehearsal` and rolling back (`rollbackRehearsal`):
1. Restores `hostState`, `focus`, `activeHorizon`, `s2Guards`, and `frames`, preserving
   `host.ViableBasin`;
2. **Fork Hygiene Law (`假言卫生律` across `理 · 验 · 愿 · 闻`):** `stratumRank` increases
   monotonically from both parent and branch, and neither `闻` (`.uStratum`) nor `愿` (`.s3`)
   touched inside a hypothetical branch can ever wash back to `IsCleanS1Ledger` (`理`) on rollback! -/
theorem linRollbackPreservesViabilityAndForkHygiene
    {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand)
    (tentativeState : State) (tentativeHorizon upkeep : Nat)
    (branchEffect : ModeLedger)
    (hHostViable : host.ViableBasin lin.hostState) :
    let rolled := rollbackRehearsal
      (enterRehearsal lin tentativeState tentativeHorizon upkeep) branchEffect
    rolled.hostState = lin.hostState ∧
    rolled.focus = lin.focus ∧
    rolled.activeHorizon = lin.activeHorizon ∧
    rolled.s2Guards = lin.s2Guards ∧
    rolled.frames = lin.frames ∧
    host.ViableBasin rolled.hostState ∧
    (stratumRank lin.modeLedger.stratum ≤ stratumRank rolled.modeLedger.stratum ∧
      stratumRank branchEffect.stratum ≤ stratumRank rolled.modeLedger.stratum) ∧
    (branchEffect.stratum = .uStratum →
      rolled.modeLedger.stratum = .uStratum ∧ ¬ IsCleanS1Ledger rolled.modeLedger) ∧
    (branchEffect.stratum = .s3 →
      ¬ IsCleanS1Ledger rolled.modeLedger) := by
  intro rolled
  have hMono : stratumRank lin.modeLedger.stratum ≤ stratumRank rolled.modeLedger.stratum ∧
      stratumRank branchEffect.stratum ≤ stratumRank rolled.modeLedger.stratum := by
    show stratumRank lin.modeLedger.stratum ≤
        stratumRank (forkJoinLedger lin.modeLedger branchEffect).stratum ∧
      stratumRank branchEffect.stratum ≤
        stratumRank (forkJoinLedger lin.modeLedger branchEffect).stratum
    unfold forkJoinLedger
    cases (isWenBool lin.modeLedger.stratum || isWenBool branchEffect.stratum) with
    | true =>
      change stratumRank lin.modeLedger.stratum ≤ 4 ∧ stratumRank branchEffect.stratum ≤ 4
      constructor
      · cases lin.modeLedger.stratum <;> exact Nat.le_of_ble_eq_true rfl
      · cases branchEffect.stratum <;> exact Nat.le_of_ble_eq_true rfl
    | false =>
      exact forkJoinRankMonotone lin.modeLedger.stratum branchEffect.stratum
  have hWen : branchEffect.stratum = .uStratum →
      rolled.modeLedger.stratum = .uStratum ∧ ¬ IsCleanS1Ledger rolled.modeLedger := by
    intro hb
    have hEq : rolled.modeLedger = ModeLedger.ofWen := by
      show forkJoinLedger lin.modeLedger branchEffect = ModeLedger.ofWen
      unfold forkJoinLedger
      rw [hb]
      cases isWenBool lin.modeLedger.stratum <;> rfl
    rw [hEq]
    exact ⟨rfl, fun hClean => Stratum.noConfusion hClean.1⟩
  have hYuan : branchEffect.stratum = .s3 → ¬ IsCleanS1Ledger rolled.modeLedger := by
    intro hb hClean
    have hLe3 : 3 ≤ stratumRank rolled.modeLedger.stratum := by
      have hr := hMono.2
      rw [hb] at hr
      exact hr
    have hEq1 : stratumRank rolled.modeLedger.stratum = 1 := by
      rw [hClean.1]; rfl
    rw [hEq1] at hLe3
    exact Nat.not_succ_le_zero 1 (Nat.le_of_succ_le_succ hLe3)
  exact ⟨rfl, lin.focusSync.symm, rfl, rfl, rfl, hHostViable, hMono, hWen, hYuan⟩

/-! ### 5.3 (M3) Scoped Temporary Lens `以` vs. Permanent World Horizon Shift `移境` -/

private def invalidateShiftedGuards (newHorizon : Nat) :
    List CalibratedGuardEntry → List CalibratedGuardEntry
  | [] => []
  | g :: gs =>
    let stayIntact := g.intact && Nat.beq g.homeHorizon newHorizon
    { g with intact := stayIntact } :: invalidateShiftedGuards newHorizon gs

/-- Enter a temporary observation lens `以` (`enterTemporaryLens`). -/
def enterTemporaryLens {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (lensHorizon upkeep : Nat) : LinSection host Cand where
  hostState := lin.hostState
  focus := lin.focus
  focusSync := lin.focusSync
  activeHorizon := lensHorizon
  s2Guards := invalidateShiftedGuards lensHorizon lin.s2Guards
  frames := ⟨lin.hostState, lin.focus, lin.activeHorizon, lin.s2Guards, upkeep⟩ :: lin.frames
  modeLedger := lin.modeLedger
  candidates := lin.candidates

/-- Exit a temporary observation lens `以` (`exitTemporaryLens`), restoring outer `activeHorizon`
and outer `验` (`S2`) guards intact. -/
def exitTemporaryLens {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) : LinSection host Cand :=
  rollbackRehearsal lin lin.modeLedger

/-- Permanent world horizon shift `移境` (`shiftWorldHorizon`): permanently invalidates
out-of-scope `验` (`S2`) guards (`intact = false`) without pushing a rollback frame. -/
def shiftWorldHorizon {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand) (newHorizon : Nat) : LinSection host Cand where
  hostState := lin.hostState
  focus := lin.focus
  focusSync := lin.focusSync
  activeHorizon := newHorizon
  s2Guards := invalidateShiftedGuards newHorizon lin.s2Guards
  frames := lin.frames
  modeLedger := lin.modeLedger
  candidates := lin.candidates

/-- **(M3 — `linTemporaryLensVsPermanentShift`, `0` axioms):**
Scoped temporary lens `以 h₁` followed by `exitTemporaryLens` restores `activeHorizon = h₀` and
preserves `intact = true` on `h₀`-scoped `验` guards, whereas permanent `移境 h₁` flips them to
`intact = false`. -/
theorem linTemporaryLensVsPermanentShift
    {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {Cand : Type}
    {host : Zi State Outer Act Chan ChanVal Nat}
    (lin : LinSection host Cand)
    (gid h₀ h₁ upkeep : Nat) (restGuards : List CalibratedGuardEntry)
    (hHome : lin.activeHorizon = h₀)
    (hGuards : lin.s2Guards = ⟨gid, h₀, true⟩ :: restGuards)
    (hDistinct : Nat.beq h₀ h₁ = false) :
    let afterTemp := exitTemporaryLens (enterTemporaryLens lin h₁ upkeep)
    let afterShift := shiftWorldHorizon lin h₁
    afterTemp.activeHorizon = h₀ ∧
    afterTemp.s2Guards = ⟨gid, h₀, true⟩ :: restGuards ∧
    afterShift.activeHorizon = h₁ ∧
    afterShift.s2Guards = ⟨gid, h₀, false⟩ :: invalidateShiftedGuards h₁ restGuards := by
  intro afterTemp afterShift
  have hShiftGuards :
      afterShift.s2Guards = ⟨gid, h₀, false⟩ :: invalidateShiftedGuards h₁ restGuards := by
    change invalidateShiftedGuards h₁ lin.s2Guards = _
    rw [hGuards]
    show { guardId := gid, homeHorizon := h₀, intact := (true && Nat.beq h₀ h₁) } ::
      invalidateShiftedGuards h₁ restGuards = _
    rw [hDistinct]
    rfl
  exact ⟨hHome, hGuards, rfl, hShiftGuards⟩

/-! ### 5.4 (M4) `AMBIGUITY_OVERFLOW` Absorbing Composition & Fail-Closed Soundness -/

private theorem ambBindRightOverflowList {α : Type u} {β : Type v}
    (cap m : Nat) :
    ∀ xs : List α, xs ≠ [] →
      ambBind cap (.resolved xs) (fun _ => (AmbiguityPool.ambiguityOverflow m : AmbiguityPool β)) =
        .ambiguityOverflow m
  | [], hNe => False.elim (hNe rfl)
  | _ :: _, _ => rfl

/-- **(M4 — `ambiguityOverflowAbsorbingAndSound`, `0` axioms):**
Left & right overflow absorption, `3 + 3 = 6 > 4` sequential lower-bound overflow witness on `3 × 3`
fan-out, and fail-closed `TriVerdict` soundness (`.allow` never fires on `.ambiguityOverflow`). -/
theorem ambiguityOverflowAbsorbingAndSound :
    (∀ (cap n : Nat) (k : Nat → AmbiguityPool TriVerdict),
      ambBind cap (.ambiguityOverflow n) k = .ambiguityOverflow n) ∧
    (∀ (cap m : Nat) (xs : List Nat), xs ≠ [] →
      ambBind cap (.resolved xs)
        (fun _ => (AmbiguityPool.ambiguityOverflow m : AmbiguityPool TriVerdict)) =
        .ambiguityOverflow m) ∧
    (let stepOne : AmbiguityPool Nat := .resolved [0, 1, 2]
     let twoAnaphora := ambBind 4 stepOne (fun _ => AmbiguityPool.resolved [.allow, .allow, .allow])
     (∃ cnt : Nat, 5 ≤ cnt ∧ twoAnaphora = .ambiguityOverflow cnt) ∧
     adjudicateAmbiguity twoAnaphora = .openLocus) ∧
    (∀ pool : AmbiguityPool TriVerdict,
      adjudicateAmbiguity pool = .allow →
        ∃ bs : List TriVerdict, bs ≠ [] ∧ pool = .resolved bs) := by
  refine ⟨fun _ _ _ => rfl, ambBindRightOverflowList, ?_, ?_⟩
  · exact ⟨⟨6, Nat.le_succ 5, rfl⟩, rfl⟩
  · intro pool hAllow
    cases pool with
    | ambiguityOverflow _ => exact TriVerdict.noConfusion hAllow
    | resolved bs =>
      cases bs with
      | nil => exact TriVerdict.noConfusion hAllow
      | cons b rest => exact ⟨b :: rest, ⟨(fun h => nomatch h), rfl⟩⟩

/-! ### 5.5 (M5) Emergent `名` Condensation Inside a Macro-`子` (`S1` Acyclic `契` vs `S2` `LueGuard`) -/

/-- **`理` (`S1`) Structural `名` Condensation (`StructMingCondensation`):**
A compact internal sub-`子` running on `Code` with strict DAG rank (`depRank < rank`), bijectively
isomorphic (`契`, reusing `SituationOperator.CarrierBijection`) to a stable macro-`DynamicXiang`. -/
structure StructMingCondensation (S : Type u) (Q : Type v) (Code : Type y) (Act : Type w) where
  stratum : Nat
  depRank : Nat
  rank : Nat
  acyclicRank : depRank < rank
  macroXiang : DynamicXiang S Q Act
  qiIso : CarrierBijection Q Code
  codeNext : Code → Act → Code
  codeEquivariant : ∀ (q : Q) (a : Act),
    qiIso.toFun (macroXiang.reduced q a) = codeNext (qiIso.toFun q) a

/-- Multi-step rollout on microscopic states `S`. -/
def rolloutMicro {S : Type u} {Act : Type w} (next : S → Act → S) : S → List Act → S
  | s, [] => s
  | s, a :: as => rolloutMicro next (next s a) as

/-- Multi-step rollout on compact internal `名` handles `Code`. -/
def rolloutCode {Code : Type y} {Act : Type w} (codeNext : Code → Act → Code) :
    Code → List Act → Code
  | c, [] => c
  | c, a :: as => rolloutCode codeNext (codeNext c a) as

/-- **`验` (`S2`) Calibrated `名` Condensation (`CalibratedMingCondensation`):**
Reuses `SituationOperator.{SitOp, LueGuard, SketchOrigin}` directly to quarantine empirical `名`
handles under their active horizon `LueGuard`. -/
structure CalibratedMingCondensation (S : Type u) (Code : Type y) where
  op : SitOp S
  activeGuard : LueGuard S
  guardInOp : activeGuard ∈ op.gammaS2
  codeProj : S → Code
  isS2Origin : op.origin = .s2UntrustedSketch

/-- **(M5a — `structMingTracksMacroXiang`, `0` axioms):**
Every `理` (`S1`) `StructMingCondensation` forbids rank self-loops (`depRank ≠ rank`) and
losslessly tracks multi-step microscopic trajectories across arbitrary `as : List Act`. -/
theorem structMingTracksMacroXiang {S : Type u} {Q : Type v} {Code : Type y} {Act : Type w}
    (M : StructMingCondensation S Q Code Act) (s : S) (as : List Act) :
    M.depRank ≠ M.rank ∧
    M.qiIso.invFun (rolloutCode M.codeNext (M.qiIso.toFun (M.macroXiang.proj s)) as) =
      M.macroXiang.proj (rolloutMicro M.macroXiang.microNext s as) := by
  have hNe : M.depRank ≠ M.rank := fun hEq =>
    Nat.lt_irrefl M.depRank (hEq ▸ M.acyclicRank)
  have hTrack : ∀ (st : S) (acts : List Act),
      M.qiIso.invFun (rolloutCode M.codeNext (M.qiIso.toFun (M.macroXiang.proj st)) acts) =
        M.macroXiang.proj (rolloutMicro M.macroXiang.microNext st acts) := by
    intro st acts
    induction acts generalizing st with
    | nil => exact M.qiIso.leftInv (M.macroXiang.proj st)
    | cons a rest ih =>
      show M.qiIso.invFun (rolloutCode M.codeNext
        (M.codeNext (M.qiIso.toFun (M.macroXiang.proj st)) a) rest) = _
      rw [← M.codeEquivariant (M.macroXiang.proj st) a]
      rw [← M.macroXiang.equivariant st a]
      exact ih (M.macroXiang.microNext st a)
  exact ⟨hNe, hTrack s as⟩

/-- **(M5b — `calibratedMingShiftReopensOpenLocusZeroS1Impact`, `0` axioms):**
An `验` (`S2`) `CalibratedMingCondensation` is clamped to `.s2UntrustedSketch`; shifting outside
`activeGuard.scope` across surface-identical `(σ₀, σShift)` triggers `FiberSplit` (`裂蕴`) and
blocks `.allow` (`lueGuardShiftReopensQue`), while every `理` (`S1`) `StructMingCondensation`
continues tracking losslessly with zero impact. -/
theorem calibratedMingShiftReopensOpenLocusZeroS1Impact
    {S : Type u} {Q : Type v} {Code : Type y} {Act : Type w}
    (sOneMing : StructMingCondensation S Q Code Act)
    (sTwoMing : CalibratedMingCondensation S Code)
    (H : S → Prop) {σ₀ σShift : S}
    (hAgree : sTwoMing.codeProj σ₀ = sTwoMing.codeProj σShift)
    (hIn : sTwoMing.op.admits H σ₀)
    (hOutside : ¬ sTwoMing.activeGuard.scope σShift)
    (verdict : Code → TriVerdict)
    (hSound : ∀ σ, verdict (sTwoMing.codeProj σ) = .allow → sTwoMing.op.admits H σ)
    (s : S) (as : List Act) :
    trustBadgeClamp sTwoMing.op.origin .l1NativeWen none .verifiedS1DualKernel = .s2UntrustedSketch ∧
    ¬ sTwoMing.op.withinHorizons σShift ∧
    FiberSplit sTwoMing.codeProj (sTwoMing.op.admits H) ∧
    verdict (sTwoMing.codeProj σ₀) ≠ .allow ∧
    sOneMing.qiIso.invFun
      (rolloutCode sOneMing.codeNext (sOneMing.qiIso.toFun (sOneMing.macroXiang.proj s)) as) =
      sOneMing.macroXiang.proj (rolloutMicro sOneMing.macroXiang.microNext s as) := by
  have hClamp :
      trustBadgeClamp sTwoMing.op.origin .l1NativeWen none .verifiedS1DualKernel = .s2UntrustedSketch := by
    rw [sTwoMing.isS2Origin]
    exact trustBadgeClampS2CeilingLeft .l1NativeWen none .verifiedS1DualKernel
  have hReopen := lueGuardShiftReopensQue sTwoMing.op H sTwoMing.codeProj
    sTwoMing.guardInOp hAgree hIn hOutside verdict hSound
  have hS1 := (structMingTracksMacroXiang sOneMing s as).2
  exact ⟨hClamp, hReopen.1, hReopen.2.2.1, hReopen.2.2.2.1, hS1⟩

/-! ### 5.6 Master Inhabited Synthesis (`macroZiBoundedRehearsalSection`) -/

/-- Concrete inhabited host macro-`Zi` (`storage = 5`, `floor = 2`, `headroom = 3`, neutral supply)
witnessing non-vacuous M1–M5 simultaneously (`0` axioms). -/
def inhabitedHostMacroZi : Zi (Bool × Nat) Bool Bool Unit Bool Nat where
  stratum := 1
  step := fun s a s' => 2 ≤ s.2 ∧ s' = (cond a (!s.1) s.1, s.2)
  channels :=
    { readChan := fun _ s => s.1
      intervene := fun _ a s => (a, s.2)
      causalScope := fun _ _ => True
      scopeRefl := fun _ => trivial }
  horizon := Prod.fst
  scale := natOrderedScale
  storage := Prod.snd
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 2
  guard := fun s => 2 ≤ s.2
  guardFloor := fun _ h => h
  dissipativeUpper := fun s _ s' hStep => by
    rw [hStep.2]
    exact Nat.le_refl (s.2 + 1)

/-- Concrete inhabited `LinSection` running inside `inhabitedHostMacroZi` at `(true, 5)` (`余 = 3`). -/
def inhabitedLinSection : LinSection inhabitedHostMacroZi Nat where
  hostState := (true, 5)
  focus := true
  focusSync := rfl
  activeHorizon := 0
  s2Guards := [⟨0, 0, true⟩]
  frames := [⟨(true, 5), true, 0, [⟨0, 0, true⟩], 1⟩]
  modeLedger := ModeLedger.cleanLi
  candidates := .resolved [0, 1]

/-- Valid `DynamicXiang` over `Bool × Bool` with hidden toggling bit. -/
def validToggleMacroXiang : DynamicXiang (Bool × Bool) Bool Bool where
  proj := Prod.fst
  microNext := fun s a => (cond a (!s.1) s.1, !s.2)
  reduced := fun q a => cond a (!q) q
  equivariant := fun _ _ => rfl

/-- Concrete inhabited `理` (`S1`) `StructMingCondensation` (`rank = 1 > depRank = 0`) isomorphic
(`契`, `CarrierBijection.id Bool`) to `validToggleMacroXiang`. -/
def inhabitedStructMing : StructMingCondensation (Bool × Bool) Bool Bool Bool where
  stratum := 1
  depRank := 0
  rank := 1
  acyclicRank := Nat.zero_lt_one
  macroXiang := validToggleMacroXiang
  qiIso := CarrierBijection.id Bool
  codeNext := fun q a => cond a (!q) q
  codeEquivariant := fun _ _ => rfl

/-- **`macroZiBoundedRehearsalSection` (`大「子」内之「临 · 名」运行截面总成`, P4 construction, `0` axioms):**
Jointly witnesses non-vacuous M1–M5 on `inhabitedHostMacroZi`, `inhabitedLinSection`, and
`inhabitedStructMing`. -/
@[pillar P4 construction]
theorem macroZiBoundedRehearsalSection :
    inhabitedHostMacroZi.ViableBasin inhabitedLinSection.hostState ∧
    (inhabitedLinSection.frames.length ≤
      inhabitedHostMacroZi.storage inhabitedLinSection.hostState - inhabitedHostMacroZi.floor ∧
     inhabitedLinSection.frames.length * 1 +
      activeBranchSlots inhabitedLinSection.candidates * 1 ≤
      inhabitedHostMacroZi.storage inhabitedLinSection.hostState - inhabitedHostMacroZi.floor) ∧
    (let rolled := rollbackRehearsal
        (enterRehearsal inhabitedLinSection (false, 5) 2 1) (ModeLedger.ofYuan [1])
     rolled.hostState = inhabitedLinSection.hostState ∧
     inhabitedHostMacroZi.ViableBasin rolled.hostState ∧
     ¬ IsCleanS1Ledger rolled.modeLedger) ∧
    ((exitTemporaryLens (enterTemporaryLens inhabitedLinSection 1 1)).s2Guards =
        [⟨0, 0, true⟩] ∧
     (shiftWorldHorizon inhabitedLinSection 1).s2Guards =
        [⟨0, 0, false⟩]) ∧
    (adjudicateAmbiguity
      (ambBind 4 (.resolved [0, 1, 2]) (fun _ => AmbiguityPool.resolved [.allow, .allow, .allow])) =
        .openLocus) ∧
    (inhabitedStructMing.depRank ≠ inhabitedStructMing.rank ∧
     ∀ (s : Bool × Bool) (as : List Bool),
       inhabitedStructMing.qiIso.invFun
         (rolloutCode inhabitedStructMing.codeNext
           (inhabitedStructMing.qiIso.toFun (inhabitedStructMing.macroXiang.proj s)) as) =
         inhabitedStructMing.macroXiang.proj
           (rolloutMicro inhabitedStructMing.macroXiang.microNext s as)) := by
  have hViable : inhabitedHostMacroZi.ViableBasin inhabitedLinSection.hostState :=
    (gfpStepViabilityIffCert inhabitedHostMacroZi.toProcess inhabitedHostMacroZi.guard
      inhabitedLinSection.hostState).mpr
      ⟨fun s => s.2 = 5, rfl,
       fun x hx => by
         show 2 ≤ x.2
         rw [hx]
         exact Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 2))),
       fun _ _ _ hStep hx => by
         rw [hStep.2]
         exact hx⟩
  have hWithin : LinWithinHeadroom inhabitedLinSection 1 := by
    unfold LinWithinHeadroom inhabitedLinSection inhabitedHostMacroZi
    exact Nat.le_refl 5
  have hFrameMin : ∀ f, f ∈ inhabitedLinSection.frames → 1 ≤ f.frameDraw := by
    intro f hf
    change f ∈ [⟨(true, 5), true, 0, [⟨0, 0, true⟩], 1⟩] at hf
    cases hf with
    | head => exact Nat.le_refl 1
    | tail _ ht => cases ht
  have hM1a := linHeadroomBoundsRehearsalDepth inhabitedLinSection 1 1
    (Nat.le_refl 1) hFrameMin hWithin
  have hM1b := linCrowdingBoundsBranchWidth inhabitedLinSection 1 1 hFrameMin hWithin
  have hM2 := linRollbackPreservesViabilityAndForkHygiene inhabitedLinSection
    (false, 5) 2 1 (ModeLedger.ofYuan [1]) hViable
  have hM3 := linTemporaryLensVsPermanentShift inhabitedLinSection
    0 0 1 1 [] rfl rfl rfl
  have hM4 := ambiguityOverflowAbsorbingAndSound.2.2.1
  exact ⟨hViable,
    ⟨hM1a.2, hM1b⟩,
    ⟨hM2.1, hM2.2.2.2.2.2.1, hM2.2.2.2.2.2.2.2.2 rfl⟩,
    ⟨hM3.2.1, hM3.2.2.2⟩,
    hM4.2,
    ⟨(structMingTracksMacroXiang inhabitedStructMing (true, true) []).1,
     fun s as => (structMingTracksMacroXiang inhabitedStructMing s as).2⟩⟩

end Dao.Core.ScaleUnit

/-! ## Downstream `Dao.Core.Unit` adapter (`ofZi`, placed here to keep `Unit` independent of `ScaleUnit`) -/

namespace Dao.Core.Unit

open Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence Dao.Core.JointKernel Dao.Core.ScaleUnit

section OfZi

variable {State : Type u} {Outer : Type y} {Act : Type w}
variable {Chan : Type v} {ChanVal : Type x} {V : Type q}

/-- The process, horizon and guard of a `Zi`; the other nine fields are forgotten. -/
def ofZi (Z : Zi State Outer Act Chan ChanVal V) : Triple State Act Outer :=
  ⟨Z.toProcess, Z.horizon, Z.guard⟩

/-- `Zi.ViableBasin` is `BestSound` at the step relation, by definition; the horizon does not
occur in it. -/
example (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    Z.ViableBasin s = BestSound Z.stepRel Z.guard s :=
  rfl

/-- `Zi.ViableBasin` is the invariance kernel of the guard of `ofZi Z`. -/
example (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    Z.ViableBasin s ↔ ViabilityKernel (ofZi Z).proc (ofZi Z).guard s :=
  kernelIffGfp.symm

/-- The last clause of `ScaleUnit.yunSplitBreaksMacroZi` (a sound certificate on readings rejects
a reading shared with a state outside the basin) is `knowsAlwaysLargest` at that reading. -/
example (Z : Zi State Outer Act Chan ChanVal V) {b : Outer} {sSafe sDrained : State}
    (hSafeYun : YunPreimage Z.horizon b sSafe) (hDrainYun : YunPreimage Z.horizon b sDrained)
    (hDrainDead : ¬ Z.ViableBasin sDrained) :
    ∀ cert : Outer → Prop, (∀ s : State, cert (Z.horizon s) → Z.ViableBasin s) → ¬ cert b :=
  fun cert hSound hb =>
    hDrainDead (kernelIffGfp.mp
      (knowsAlwaysLargest (P := Z.toProcess) (q := Z.horizon) (G := Z.guard)
        (K := fun a => cert (Z.horizon a))
        (fun _ ha _ e => Eq.subst (motive := cert) e ha)
        (fun a ha => kernelIffGfp.mpr (hSound a ha))
        sSafe (Eq.subst (motive := cert) hSafeYun.symm hb)
        sDrained (hSafeYun.trans hDrainYun.symm)))

/-- On `ScaleUnit.hiddenDrainDemoZi` the basin is inhabited (`hiddenDrainSplitsYunWitness`) and
the joint kernel of the guard through the horizon is empty. -/
example : ∀ s, ¬ JointKernel hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon
    hiddenDrainDemoZi.guard s :=
  fun s h =>
    have j : (withJumps hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon).step
        s none (s.1, 0) := rfl
    Nat.not_succ_le_zero 0 (h (s.1, 0) (Reach.ofStep j))

end OfZi

end Dao.Core.Unit
