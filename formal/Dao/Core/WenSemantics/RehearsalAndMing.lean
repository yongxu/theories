import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale
import Dao.Core.Kernel.Openness
import Dao.Core.WenSemantics.SituationOperator
import Dao.Core.Structure.ZiOperator

set_option genInjectivity false

/-!
# Bounded Rehearsal Sections and Ming Condensation

**Main theorem.** `structMingTracksMacroXiang`: a structural `Ming` condensation places the dependent code at a distinct rank and intertwines code rollout with micro rollout via `qiIso`.

**Main theorem.** `macroZiBoundedRehearsalSection`: exhibits a concrete inhabited host macro-`Zi` with a viable basin whose bounded rehearsal frames and active branch slots stay within available headroom.

**Proved inside this model:** `ModeLedger`, `RehearsalFrame`, `AmbiguityPool`,
`boundedPoolBind` (compat alias `ambBind`; non-associative at `cap=2`), `LinSection`,
`StructMingCondensation`, `CalibratedMingCondensation`, and M1–M5 as separate results, with
examples.

**External assumptions & scope:** Finite capacity-clipped rehearsal inside a macro-`Zi`; `boundedPoolBind` is explicitly not a monad.

**Contract:** `Init`-only extension.
-/

namespace Dao.Core.WenSemantics.RehearsalAndMing

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.Carrier
open Dao.Core.WenSemantics.SituationOperator
open Dao.Core.Structure.ZiOperator

universe u v w x y z q

/-! ## 5. `临` (`LinSection`) & `名` (`StructMingCondensation`) as Records of Given Data (M1–M5) -/

/-- Epistemic four-mode ledger over `Carrier.Stratum` (`理 [s1] · 验 [s2] · 愿 [s3] · 闻 [uStratum]`). -/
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

/-- Singleton injection for `AmbiguityPool` (note: `AmbiguityPool` with `boundedPoolBind` is not a monad). -/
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
Note: at capacity `cap = 2`, `boundedPoolBind` is not associative—for example,
`boundedPoolBind 2 (boundedPoolBind 2 (ambPure ()) k₁) k₂` can return `.ambiguityOverflow 3` when `k₁ ()` produces
3 branches, whereas `boundedPoolBind 2 (ambPure ()) (fun a => boundedPoolBind 2 (k₁ a) k₂)` returns `.resolved []`
when `k₂` maps every branch to `.resolved []`. -/
def boundedPoolBind {α : Type u} {β : Type v} (cap : Nat)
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

/-- [COMPAT ALIAS] Legacy name for `boundedPoolBind` (fails associativity at cap=2). -/
abbrev ambBind := @boundedPoolBind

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
A record over a given `Nat`-scaled host `Zi`: a host state, its reading, an active horizon index,
guards, frames, a mode ledger and candidates. All fields are supplied. -/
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
If the section stays within the headroom `storage - floor` (`hWithin`) and every frame costs at
least `frameUpkeep ≥ 1`, then the number of frames is at most that headroom. -/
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
      boundedPoolBind cap (.resolved xs) (fun _ => (AmbiguityPool.ambiguityOverflow m : AmbiguityPool β)) =
        .ambiguityOverflow m
  | [], hNe => False.elim (hNe rfl)
  | _ :: _, _ => rfl

/-- **(M4 — `ambiguityOverflowAbsorbingAndSound`, `0` axioms):**
Left & right overflow absorption, `3 + 3 = 6 > 4` sequential lower-bound overflow witness on `3 × 3`
fan-out, and fail-closed `TriVerdict` soundness (`.allow` never fires on `.ambiguityOverflow`). -/
theorem ambiguityOverflowAbsorbingAndSound :
    (∀ (cap n : Nat) (k : Nat → AmbiguityPool TriVerdict),
      boundedPoolBind cap (.ambiguityOverflow n) k = .ambiguityOverflow n) ∧
    (∀ (cap m : Nat) (xs : List Nat), xs ≠ [] →
      boundedPoolBind cap (.resolved xs)
        (fun _ => (AmbiguityPool.ambiguityOverflow m : AmbiguityPool TriVerdict)) =
        .ambiguityOverflow m) ∧
    (let stepOne : AmbiguityPool Nat := .resolved [0, 1, 2]
     let twoAnaphora := boundedPoolBind 4 stepOne (fun _ => AmbiguityPool.resolved [.allow, .allow, .allow])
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

/-! ### 5.5 (M5) Given `名` Codes: `S1` Bijection `契` and `S2` `LueGuard` -/

/-- **`理` (`S1`) Structural `名` Condensation (`StructMingCondensation`):**
A given `DynamicXiang` with quotient `Q`, a given bijection `Q ≃ Code` (`契`, reusing
`Carrier.CarrierBijection`), given steps on `Code` that agree with the quotient steps, and
two numbers with `depRank < rank`. The codes rename `Q`; they compress nothing further. -/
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

/-- **(M5b — `calibratedShiftBlocksAllow`, `0` axioms):**
the badge of `sTwoMing` is `.s2UntrustedSketch`. If an admitted `σ₀` and a `σShift` outside
`activeGuard.scope` have one code, there is a `FiberSplit` (`裂蕴`) and a sound verdict on codes is
not `.allow` at that code. The last conjunct restates M5a for `sOneMing`,
which shares no data with `sTwoMing`, so the effect of a shift on `sOneMing` is not tested. -/
theorem calibratedShiftBlocksAllow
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

/-! ### 5.6 Examples for M1–M4 and M5a (`macroZiBoundedRehearsalSection`) -/

/-- Concrete inhabited host macro-`Zi` (`storage = 5`, `floor = 2`, `headroom = 3`, neutral supply)
on which the examples for M1–M3 run (`0` axioms). -/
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
Separate checks: M1–M3 on `inhabitedHostMacroZi` and `inhabitedLinSection`, M4 on one fixed pool,
and M5a on `inhabitedStructMing`. M5b has no example here. -/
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
      (boundedPoolBind 4 (.resolved [0, 1, 2]) (fun _ => AmbiguityPool.resolved [.allow, .allow, .allow])) =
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

end Dao.Core.WenSemantics.RehearsalAndMing
