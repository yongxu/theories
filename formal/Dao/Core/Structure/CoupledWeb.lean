import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.JointKernel
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.ZiOperator
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.Carrier

set_option genInjectivity false

/-!
# Coupled Zi Web & Its Pooled Macro Unit

**Main theorem.** `ziComposeEmergesMacroZi`: given a section and compatibility for the horizon,
pooled draw bounded by pooled supply at each allowed move, a global atlas section, a higher macro
stratum, and a start above the pooled floor, the pooled unit `toMacroZi` is retentive, its horizon
carries a dynamics, and every path from the start stays in the guard.

**Proved inside this model:** a `CoupledZiWeb` is given with its joint step, atlas, macro horizon,
scale and strata. `toMacroZi` is defined from it by pooling the site ledgers. The theorem
`ziComposeEmergesMacroZi` assumes that the horizon has a section and respects the joint step and the
guard, that pooled draw is at most pooled supply at each allowed move, that the atlas has a global
section, that the macro stratum is higher, and that the start is above the pooled floor. Then the
pooled unit is retentive, its horizon carries a dynamics, and every path from the start stays in the
guard. It does not say that a step exists. `ziVerticalTwoStageIteration` applies this twice to a
given example. The file also has three countermodels and the `Dao.Core.Kernel.Unit.ofZi` adapter.

**External assumptions & scope:** Three webs with finitely many sites each break one
premise. In them, in turn, the horizon has no dynamics, no infinite run exists, and no start is
viable. How a macro unit forms, or how its horizon and strata arise, is not treated.
-/

namespace Dao.Core.Structure.CoupledWeb

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Openness
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.WenSemantics.SituationOperator

universe u v w x y z q

/-! ## 4. Pooling a Coupled Web into a Macro `Zi` (`微域 ↠ 中域 ↠ 宏域`) & 3 Countermodels -/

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
so the construction can be applied again (`上下`, `母 ↔ 子`). This is a definition by pooling. -/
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

/-- **`ziComposeEmergesMacroZi` (`小「子」持续相合，复生大「子」`, P2 construction):**
Premises: the horizon has a section, respects the joint step and the guard (`P1`, `闭蕴`); pooled draw
is at most pooled supply (`P2`, `耗不逾补`); the atlas has a global section (`P3`, `环贯`); the macro
stratum is higher (`P4`); the start is above the pooled floor. Then `W.toMacroZi`, which is defined
by pooling, is retentive and macro-coherent, and every path from the start stays in its guard
(`ViableBasin`). A step need not exist. The strata conclusion restates `P4`. -/
@[pillar P2 construction, analogous_to Dao.Core.Dissipation.OrderedScale.neutralPairGfpViability]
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

/-- Stage-2 coupling web (`stratum 1 ↠ stratum 2`): consumes two pooled `stageOneWeb.toMacroZi`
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

/-- **Pooling Twice on a Given Example (`ziVerticalTwoStageIteration`):**
Applies `ziComposeEmergesMacroZi` twice in succession (`微域 [0] ↠ 中域 [1] ↠ 宏域 [2]`):
1. Genuine cross-unit coupling holds (`stageOneWeb.jointNext (true, false) false = (true, true)` ≠
   `(true, false)` because unit 1 flips unit 2);
2. Non-vacuous multi-channel `ZiWriteIsolated` holds at both pooled scales (`¬ causalScope 0 1`
   at stratum 1 and `¬ causalScope 0 2` at stratum 2);
3. Both pooled units (`floor = 2`, `floor = 4`) satisfy `ZiMacroCoherent` and `ViableBasin`. -/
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

/-! ### 4.2 Three Webs, Each Breaking One Premise of the Macro-`子` Theorem -/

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

/-- **Countermodel 1 (`P1 裂蕴`: no `ZiMacroCoherent` on `brokenPillarOneWeb`, `0` axioms):**
`brokenPillarOneWeb` satisfies pooled budget (`P2`), `GlobalSection` (`P3`), and stratum lift, but
`tornPairNext` tears `Prod.fst` preimages and `ZiMacroCoherent` fails. This is one web: these
premises together do not give coherence. Full independence of the premises is not shown. -/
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

/-- **Countermodel 2 (`P2 竭`: no infinite run on `brokenPillarTwoWeb`, `0` axioms):**
`brokenPillarTwoWeb` satisfies `ZiMacroCoherent` (`P1`), `GlobalSection` (`P3`), and stratum lift,
but its net deficit (`pooledSupply = 0 < 2`) leaves no infinite trajectory. This is one web, not
full independence (note: invariant-only `ViableBasin` can still hold at finite states before
exhaustion; liveness requires `CanStep` as in `Unit`/`JointKernel`). -/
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

/-- **Countermodel 3 (`P3 环戾`: one web, `brokenPillarThreeWeb`, without a `GlobalSection`):**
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

end Dao.Core.Structure.CoupledWeb

/-! ## Downstream `Dao.Core.Kernel.Unit` adapter (`ofZi`)

Placed here so that `Kernel.Unit` need not import `ZiOperator`. -/

namespace Dao.Core.Kernel.Unit

open Dao.Core.Kernel.Unfolding Dao.Core.Kernel.Observation Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.JointKernel Dao.Core.Structure.ZiOperator Dao.Core.Structure.CoupledWeb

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

/-- The last clause of `ZiOperator.yunSplitBreaksMacroZi` (a sound certificate on readings rejects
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

/-- On `ZiOperator.hiddenDrainDemoZi` the basin is inhabited (`hiddenDrainSplitsYunWitness`) and
the joint kernel of the guard through the horizon is empty. -/
example : ∀ s, ¬ JointKernel hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon
    hiddenDrainDemoZi.guard s :=
  fun s h =>
    have j : (withJumps hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon).step
        s none (s.1, 0) := rfl
    Nat.not_succ_le_zero 0 (h (s.1, 0) (Reach.ofStep j))

end OfZi

end Dao.Core.Kernel.Unit
