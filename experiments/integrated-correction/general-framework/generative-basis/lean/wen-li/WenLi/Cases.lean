import WenLi.Laws
import WenLi.Naming
import WenLi.Taxonomy
import Becoming.SeamLoop

set_option genInjectivity false

/-!
# WenLi.Cases — Unified `CliffScene` (6 Cases), Eightfold `IronChainCase`, `TianXingJian`, & `SeamLoop` (`0` axioms)

Verifies end-to-end live scenarios directly inside `WenLi`:
1. **`CliffScene` (All 6 Unified Anti-Cyc & Dynamic Cases):**
   - Case 1 (**`AncientPine` / `古松`**): holds `LifeNode ∧ RigidBoundedVessel` → `DingV` (`定`, `NoErasure`) on `grabStable`;
   - Case 2 (**`FlyingBird` / `飞鸟`**): hits `S1` `StructEdge` `LightFlyingNode → NotLoadBearingAnchor` → `FalseV` (`⊥`);
   - Case 3 (**`StoneBird` / `石雕鸟`**): coarse `表` (`birdShapeView`) merges `flyingBird` & `stoneBird` → `QueV` (`表≠里`) → `ProbeSubst` / `materialView` discharges to `DingV` (`定`);
   - Case 4 (**`ClippedWingBird` / `折翼鸟`**): `ClipStep` retires `Flying` (`StepRetired` + `Footprint` without `⊥`) while retaining `LifeNode ∧ LightUnanchoredNode` → `FalseV` (`⊥`) on `grabStable`;
   - Case 5 (**`Penguin` / `企鹅`**): empirical counterexample splits `S2` `CalibratedEdge` (`birdView → canFly`) via `shift_reopens_que`, refining `S2` into `FlyingBirdScope` vs `FlightlessBirdScope` with **0 `S1` breakage**;
   - Case 6 (**`BrokenIronChain` / `断铁索`**): `ChainSnapStep` retires `Intact` (`StepRetired` + `Footprint` without `⊥`) → `FalseV` on `grabStable` and `StepReach` → `Fall`.
2. **`IronChainCase` (All 9 Eightfold Taxonomy Case Theorems ported verbatim onto `WenLi`).**
3. **`TianXingJian` (`天行健，君子以自强不息` under `独 ⊭`) & `Becoming.SeamLoop` Dual-Clock Guard.**
-/

namespace WenLi.Cases

open WenLi
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.EvaluativeIndependence
open Becoming.PerformativeRecognition
open Becoming.PremiseRecognition
open Becoming.SeamLoop

/-! ## Part 1: `CliffScene` — All 6 Unified Cases under the 2-Edge Anti-Cyc Schema -/

/-- Six canonical cliff entities exercising both `StructEdge [S1]` and `CalibratedEdge [S2]`. -/
inductive CliffEntity where
  | ancientPine
  | flyingBird
  | stoneBird
  | clippedWingBird
  | penguin
  | intactIronChain
  | brokenIronChain
  | backupIronChain

/-- Finite physical traits of each `CliffEntity`. -/
def isOpenDissipative : CliffEntity → Bool
  | .ancientPine => true
  | .flyingBird => true
  | .stoneBird => false
  | .clippedWingBird => true
  | .penguin => true
  | .intactIronChain => false
  | .brokenIronChain => false
  | .backupIronChain => false

def isFlying : CliffEntity → Bool
  | .ancientPine => false
  | .flyingBird => true
  | .stoneBird => false
  | .clippedWingBird => false
  | .penguin => false
  | .intactIronChain => false
  | .brokenIronChain => false
  | .backupIronChain => false

def isAnchored : CliffEntity → Bool
  | .ancientPine => true
  | .stoneBird => true
  | .intactIronChain => true
  | .backupIronChain => true
  | .flyingBird => false
  | .clippedWingBird => false
  | .penguin => false
  | .brokenIronChain => false

def isLightWeight : CliffEntity → Bool
  | .ancientPine => false
  | .flyingBird => true
  | .stoneBird => false
  | .clippedWingBird => true
  | .penguin => true
  | .intactIronChain => false
  | .brokenIronChain => false
  | .backupIronChain => false

def isIntactAnchor : CliffEntity → Bool
  | .ancientPine => true
  | .flyingBird => false
  | .stoneBird => true
  | .clippedWingBird => false
  | .penguin => false
  | .intactIronChain => true
  | .brokenIronChain => false
  | .backupIronChain => true

def isRigidBounded : CliffEntity → Bool
  | .ancientPine => true
  | .flyingBird => false
  | .stoneBird => true
  | .clippedWingBird => false
  | .penguin => false
  | .intactIronChain => true
  | .brokenIronChain => true
  | .backupIronChain => true

def hasBirdShape : CliffEntity → Bool
  | .ancientPine => false
  | .flyingBird => true
  | .stoneBird => true
  | .clippedWingBird => true
  | .penguin => true
  | .intactIronChain => false
  | .brokenIronChain => false
  | .backupIronChain => false

def isBiologicalBird : CliffEntity → Bool
  | .ancientPine => false
  | .flyingBird => true
  | .stoneBird => false
  | .clippedWingBird => true
  | .penguin => true
  | .intactIronChain => false
  | .brokenIronChain => false
  | .backupIronChain => false

/-- Concrete `AntiCycOntology` on `CliffEntity` satisfying all 3 analytic `S1` laws
while keeping `LifeNode` neutral on anchoring/load. -/
def cliffOntology : AntiCycOntology CliffEntity where
  openDissipative e := isOpenDissipative e = true
  flying e := isFlying e = true
  anchored e := isAnchored e = true
  lightWeight e := isLightWeight e = true
  loadBearingAnchor e := isAnchored e = true ∧ isIntactAnchor e = true
  rigidBounded e := isRigidBounded e = true
  discreteDissipative e := isRigidBounded e = true
  flying_unanchored e hF hA := by
    cases e <;> first | exact Bool.noConfusion hF | exact Bool.noConfusion hA
  lightUnanchored_not_loadBearing e _ hNA hLB := hNA hLB.1
  rigidBounded_dissipative _ h := h

/-- Cliff grab state pairing an entity with whether the climber grabs it. -/
structure CliffState where
  entity : CliffEntity
  grabbed : Bool

/-- Stability predicate (`抓则稳`): entity is a load-bearing anchor and is grabbed. -/
def cliffStable (s : CliffState) : Prop :=
  cliffOntology.loadBearingAnchor s.entity ∧ s.grabbed = true

/-- Full entity-resolved horizon (`里`-faithful view). -/
def cliffFullView : View CliffState (CliffEntity × Bool) where
  proj s := (s.entity, s.grabbed)

/-- Coarse `表` view seeing only bird-silhouette shape + grab action (`表≠里` on `石雕鸟`). -/
def birdShapeView : View CliffState (Bool × Bool) where
  proj s := (hasBirdShape s.entity, s.grabbed)

/-- Refined material/substance view distinguishing anchored stone from light bird (`探` result). -/
def materialView : View CliffState (Bool × Bool × Bool) where
  proj s := (hasBirdShape s.entity, isAnchored s.entity, s.grabbed)

def materialRefinesBirdShape : RefinesView materialView birdShapeView where
  factor t := (t.1, t.2.2)
  comm _ := rfl

/-! ### Case 1: `古松` (`AncientPine`) → `LifeNode ∧ RigidBoundedVessel` → `DingV` (`定`) -/

theorem cliff_case1_ancientPine_ding :
    (LifeNode cliffOntology).spec .ancientPine ∧
    (RigidBoundedVessel cliffOntology).spec .ancientPine ∧
    DingV cliffFullView cliffStable (.ancientPine, true) := by
  refine ⟨rfl, rfl, ⟨⟨.ancientPine, true⟩, rfl, trivial⟩, fun e he => ?_⟩
  cases e with
  | mk ent gr =>
    have hEnt : ent = .ancientPine := congrArg Prod.fst he
    have hGr : gr = true := congrArg Prod.snd he
    subst hEnt; subst hGr
    exact ⟨⟨rfl, rfl⟩, rfl⟩

/-! ### Case 2: `飞鸟` (`FlyingBird`) → `S1` `StructEdge` → `FalseV` (`⊥`) -/

theorem cliff_case2_flyingBird_false :
    (LifeNode cliffOntology).spec .flyingBird ∧
    (NotLoadBearingAnchor cliffOntology).spec .flyingBird ∧
    FalseV cliffFullView cliffStable (.flyingBird, true) := by
  have hNotLB : (NotLoadBearingAnchor cliffOntology).spec .flyingBird :=
    (structEdge_lightFlying_to_notLoadBearing cliffOntology).entails .flyingBird ⟨rfl, rfl⟩
  refine ⟨rfl, hNotLB, ⟨⟨.flyingBird, true⟩, rfl, trivial⟩, fun ⟨e, he, hSt⟩ => ?_⟩
  cases e with
  | mk ent gr =>
    have hEnt : ent = .flyingBird := congrArg Prod.fst he
    subst hEnt
    exact hNotLB hSt.1

/-! ### Case 3: `石雕鸟` (`StoneBird`) → `QueV` (`表≠里`) → `ProbeSubst` → `DingV` (`定`) -/

/-- Open debt telescope requiring an anchoring witness over a coarse `(shape, grabbed)` surface. -/
def stoneBirdDebt : DebtTel (Bool × Bool) :=
  DebtTel.cons (fun _ => { e : CliffEntity // isAnchored e = true ∧ isIntactAnchor e = true })
    DebtTel.nil

/-- Concrete probe substitution (`探`) discharging `stoneBirdDebt` via the `stoneBird` witness. -/
def stoneBirdProbe : ProbeSubst (DebtTel.nil : DebtTel Unit) stoneBirdDebt where
  mapCtx _ := (true, true)
  mapWitness _ _ := ⟨⟨.stoneBird, ⟨rfl, rfl⟩⟩, PUnit.unit⟩

theorem cliff_case3_stoneBird_que_probe_ding :
    (QueV birdShapeView cliffStable (true, true) ∧ ¬ ExactName birdShapeView cliffStable) ∧
    (stoneBirdProbe.mapWitness () PUnit.unit).1.val = .stoneBird ∧
    DingV materialView cliffStable (true, true, true) ∧
    DingV cliffFullView cliffStable (.stoneBird, true) := by
  have hQueAndNotExact :
      QueV birdShapeView cliffStable (true, true) ∧ ¬ ExactName birdShapeView cliffStable :=
    coarseName_splits_fiber birdShapeView cliffStable
      (n := (true, true)) (e₁ := ⟨.stoneBird, true⟩) (e₂ := ⟨.flyingBird, true⟩)
      rfl rfl ⟨⟨rfl, rfl⟩, rfl⟩ (fun hSt => Bool.noConfusion hSt.1.1)
  have hMatDing : DingV materialView cliffStable (true, true, true) := by
    refine ⟨⟨⟨.stoneBird, true⟩, rfl, trivial⟩, fun e he => ?_⟩
    cases e with
    | mk ent gr =>
      have hSh : hasBirdShape ent = true := congrArg Prod.fst he
      have hAn : isAnchored ent = true := congrArg (fun t => t.2.1) he
      have hGr : gr = true := congrArg (fun t => t.2.2) he
      subst hGr
      cases ent <;> first
        | exact Bool.noConfusion hSh
        | exact Bool.noConfusion hAn
        | exact ⟨⟨rfl, rfl⟩, rfl⟩
  have hFullDing : DingV cliffFullView cliffStable (.stoneBird, true) := by
    refine ⟨⟨⟨.stoneBird, true⟩, rfl, trivial⟩, fun e he => ?_⟩
    cases e with
    | mk ent gr =>
      have hEnt : ent = .stoneBird := congrArg Prod.fst he
      have hGr : gr = true := congrArg Prod.snd he
      subst hEnt; subst hGr
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  exact ⟨hQueAndNotExact, rfl, hMatDing, hFullDing⟩

/-! ### Case 4: `折翼鸟` (`ClippedWingBird`) → `StepRetired(Flying) ∧ FalseV(anchor)` -/

inductive ClipStep : CliffEntity → CliffEntity → Prop where
  | clip : ClipStep .flyingBird .clippedWingBird

/-- Footprint linking aerial flight-stability to `Flying`. -/
def aerialFlightFootprint : Footprint CliffEntity cliffOntology.flying where
  dep e := cliffOntology.flying e ∧ cliffOntology.openDissipative e
  dependsOn _ h := h.1

theorem cliff_case4_clippedWingBird_retired_and_false :
    StepRetired ClipStep cliffOntology.flying .flyingBird .clippedWingBird ∧
    StepRetired ClipStep aerialFlightFootprint.dep .flyingBird .clippedWingBird ∧
    (LifeNode cliffOntology).spec .clippedWingBird ∧
    (LightUnanchoredNode cliffOntology).spec .clippedWingBird ∧
    FalseV cliffFullView cliffStable (.clippedWingBird, true) := by
  have hRet : StepRetired ClipStep cliffOntology.flying .flyingBird .clippedWingBird :=
    ⟨rfl, .clip, Bool.noConfusion⟩
  have hCascade : StepRetired ClipStep aerialFlightFootprint.dep .flyingBird .clippedWingBird :=
    footprint_cascade_retire hRet aerialFlightFootprint ⟨rfl, rfl⟩
  have hNotLB : (NotLoadBearingAnchor cliffOntology).spec .clippedWingBird :=
    (structEdge_lightUnanchored_to_notLoadBearing cliffOntology).entails .clippedWingBird
      ⟨rfl, Bool.noConfusion⟩
  refine ⟨hRet, hCascade, rfl, ⟨rfl, Bool.noConfusion⟩,
          ⟨⟨.clippedWingBird, true⟩, rfl, trivial⟩, fun ⟨e, he, hSt⟩ => ?_⟩
  cases e with
  | mk ent gr =>
    have hEnt : ent = .clippedWingBird := congrArg Prod.fst he
    subst hEnt
    exact hNotLB hSt.1

/-! ### Case 5: `企鹅` (`Penguin`) → `S2 CalibratedEdge` Split with `0` `S1` Breakage -/

/-- Coarse `S2` observation view recognizing biological birds (`p_名("鸟")`). -/
def birdNameView : View CliffEntity Bool where
  proj := isBiologicalBird

/-- Calibrated `S2` scope covering flying birds (`flyingBird` only). -/
def flyingBirdScope (e : CliffEntity) : Prop :=
  e = .flyingBird

/-- Refined complementary `S2` scope covering flightless biological birds (`penguin` / `clippedWingBird`). -/
def flightlessBirdScope (e : CliffEntity) : Prop :=
  isBiologicalBird e = true ∧ isFlying e = false

/-- Empirical `S2` `CalibratedEdge`: within `flyingBirdScope`, `birdNameView` safely predicts `isFlying`. -/
def birdFliesCalibratedEdge : CalibratedEdge CliffEntity Bool cliffOntology.flying where
  view := birdNameView
  subScope := flyingBirdScope
  mode := .yan
  isYan := rfl
  calibratedLue := fun _ _ y _ => by
    have hy : y.val = .flyingBird := y.property
    dsimp only
    rw [hy]
    rfl

/-- Refined `S2` `CalibratedEdge` for the newly discovered flightless-bird scope (`penguin`). -/
def flightlessBirdCalibratedEdge :
    CalibratedEdge CliffEntity Bool (fun e => ¬ cliffOntology.flying e) where
  view := birdNameView
  subScope := flightlessBirdScope
  mode := .yan
  isYan := rfl
  calibratedLue := fun _ _ y _ => by
    have hnf : isFlying y.val = false := y.property.2
    intro hF
    exact Bool.noConfusion (hnf.symm.trans hF)

structure PenguinSplitRecord : Prop where
  /-- (1) Penguin counterexample lies outside `flyingBirdScope`, splits `S2 CalibratedEdge`
  (`p_名("鸟") → 飞`), and reopens `QueV`. -/
  reopensQue : ¬ birdFliesCalibratedEdge.subScope .penguin ∧
      ¬ LueV birdFliesCalibratedEdge.view cliffOntology.flying ∧
      QueV birdFliesCalibratedEdge.view cliffOntology.flying true
  /-- (2) S2 refines cleanly into flyingBirdScope vs flightlessBirdScope (`penguin ∈ flightlessBirdScope`). -/
  scopesRefined : flyingBirdScope .flyingBird ∧ flightlessBirdScope .penguin ∧
      ¬ ModeHom birdFliesCalibratedEdge.mode (.li 0) ∧
      ¬ ModeHom flightlessBirdCalibratedEdge.mode (.li 0)
  /-- (3) Zero S1 breakage: all 3 analytic StructEdges remain 100% intact across CliffEntity. -/
  s1Intact : StructEdge (FlyingNode cliffOntology) (UnanchoredNode cliffOntology) ∧
      StructEdge (LightUnanchoredNode cliffOntology) (NotLoadBearingAnchor cliffOntology) ∧
      StructEdge (RigidBoundedVessel cliffOntology) (DiscreteDissipativeNode cliffOntology)

theorem cliff_case5_penguin_splits_s2_zero_s1_breakage : PenguinSplitRecord where
  reopensQue :=
    calibratedEdge_shift_reopens_que birdFliesCalibratedEdge
      (b := true) (ePos := .flyingBird) (eNeg := .penguin) rfl rfl rfl rfl Bool.noConfusion
  scopesRefined :=
    ⟨rfl, ⟨rfl, rfl⟩,
     calibratedEdge_not_s1 birdFliesCalibratedEdge 0,
     calibratedEdge_not_s1 flightlessBirdCalibratedEdge 0⟩
  s1Intact :=
    ⟨structEdge_flying_to_unanchored cliffOntology,
     structEdge_lightUnanchored_to_notLoadBearing cliffOntology,
     structEdge_rigidBounded_to_discreteDissipative cliffOntology⟩

/-! ### Case 6: `断铁索` (`BrokenIronChain`) → `StepRetired(Intact)` → `Fall` -/

inductive ChainSnapStage where
  | seeChain
  | grabIntactChain
  | brokenChainFall

inductive ChainSnapStep : ChainSnapStage → ChainSnapStage → Prop where
  | grab : ChainSnapStep .seeChain .grabIntactChain
  | snap : ChainSnapStep .grabIntactChain .brokenChainFall

def chainStageEntity : ChainSnapStage → CliffEntity
  | .seeChain => .intactIronChain
  | .grabIntactChain => .intactIronChain
  | .brokenChainFall => .brokenIronChain

def chainStageIntact (st : ChainSnapStage) : Prop :=
  isIntactAnchor (chainStageEntity st) = true

def chainStageStable (st : ChainSnapStage) : Prop :=
  cliffOntology.loadBearingAnchor (chainStageEntity st)

def chainStageFalls : ChainSnapStage → Prop
  | .seeChain => False
  | .grabIntactChain => False
  | .brokenChainFall => True

def chainStableFootprint : Footprint ChainSnapStage chainStageIntact where
  dep := chainStageStable
  dependsOn _ h := h.2

theorem cliff_case6_brokenIronChain_retired_to_fall :
    StepRetired ChainSnapStep chainStageIntact .grabIntactChain .brokenChainFall ∧
    StepRetired ChainSnapStep chainStableFootprint.dep .grabIntactChain .brokenChainFall ∧
    FalseV cliffFullView cliffStable (.brokenIronChain, true) ∧
    (StepReach ChainSnapStep .seeChain .brokenChainFall ∧ chainStageFalls .brokenChainFall) := by
  have hRet : StepRetired ChainSnapStep chainStageIntact .grabIntactChain .brokenChainFall :=
    ⟨rfl, .snap, Bool.noConfusion⟩
  have hCasc : StepRetired ChainSnapStep chainStableFootprint.dep .grabIntactChain .brokenChainFall :=
    footprint_cascade_retire hRet chainStableFootprint ⟨rfl, rfl⟩
  have hFalse : FalseV cliffFullView cliffStable (.brokenIronChain, true) := by
    refine ⟨⟨⟨.brokenIronChain, true⟩, rfl, trivial⟩, fun ⟨e, he, hSt⟩ => ?_⟩
    cases e with
    | mk ent gr =>
      have hEnt : ent = .brokenIronChain := congrArg Prod.fst he
      subst hEnt
      exact Bool.noConfusion hSt.1.1
  exact ⟨hRet, hCasc, hFalse, ⟨.step .grab (.step .snap (.refl ChainSnapStage.brokenChainFall)), trivial⟩⟩

/-! ## Part 2: Eightfold `IronChainCase` (All 9 `WenFibTaxonomy.IronChainCase` Theorems Ported) -/

inductive AnchorKind where
  | goodIronChain
  | rottenRope
  | flyingBird
  | backupIronChain

inductive ValChoice where
  | preserveLife
  | abandon

def isGrounded (k : AnchorKind) : Bool :=
  match k with
  | .goodIronChain => true
  | .backupIronChain => true
  | .rottenRope => false
  | .flyingBird => false

def isIntact (primaryBroken : Bool) (k : AnchorKind) : Bool :=
  match k with
  | .goodIronChain => !primaryBroken
  | .backupIronChain => true
  | .rottenRope => false
  | .flyingBird => true

def AnchorViable (primaryBroken : Bool) (_s : AnchorKind) (k : AnchorKind) : Prop :=
  isGrounded k = true ∧ isIntact primaryBroken k = true

def CliffDomain (_primaryBroken : Bool) : Prop := True

theorem ironChain_lu_holds (primaryBroken : Bool) (k : AnchorKind) :
    (isGrounded k = true ∧ isIntact primaryBroken k = true → AnchorViable primaryBroken k k) ∧
    (isGrounded k = false → ¬ AnchorViable primaryBroken k k) :=
  ⟨fun h => h, fun hFalse hV => Bool.noConfusion (hFalse.symm.trans hV.1)⟩

theorem ironChain_lu_blocks_yuan :
    let law : Bool → ValChoice → Prop := fun b _ => AnchorViable b .goodIronChain .goodIronChain
    let Target : ValChoice → Prop := fun v => v = .preserveLife
    Independent law ∧ ¬ (∀ b v, law b v → Target v) :=
  let law : Bool → ValChoice → Prop := fun b _ => AnchorViable b .goodIronChain .goodIronChain
  let Target : ValChoice → Prop := fun v => v = .preserveLife
  have hInd : Independent law :=
    independent_of_dynamics (fun b => AnchorViable b .goodIronChain .goodIronChain)
  have hHolds : law false .preserveLife := ⟨rfl, rfl⟩
  have hFails : ¬ Target .abandon := ValChoice.noConfusion
  ⟨hInd, lu_blocks_yuan hInd (d := false) (v := .preserveLife) hHolds hFails⟩

def groundedView : View AnchorKind Bool := ⟨isGrounded⟩

def grabObservedShu : ShuCraft Bool AnchorKind Bool AnchorKind AnchorViable where
  w₀ := false
  σ₀ := groundedView
  act₀ := fun k => k
  homeClosed := fun x hx y hEq => by
    cases x <;> cases y
    · exact hx
    · exact Bool.noConfusion hEq
    · exact Bool.noConfusion hEq
    · exact ⟨rfl, rfl⟩
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact Bool.noConfusion hx.1
    · exact ⟨rfl, rfl⟩
    · exact Bool.noConfusion hEq
    · exact Bool.noConfusion hEq
    · exact hx

theorem ironChain_shu_works_on_good_chain :
    AnchorViable false .goodIronChain (grabObservedShu.act₀ .goodIronChain) :=
  ⟨rfl, rfl⟩

theorem ironChain_ke_zhou_qiu_jian_on_broken :
    ¬ LueV groundedView (fun s => AnchorViable true s (grabObservedShu.act₀ s)) ∧
    (∃ s, groundedView.proj s = true ∧ ¬ AnchorViable true s (grabObservedShu.act₀ s)) :=
  ke_zhou_qiu_jian_shift_breaks_shu grabObservedShu true groundedView
    ⟨⟨.backupIronChain, rfl, ⟨rfl, rfl⟩⟩,
     ⟨.goodIronChain, rfl, fun hV => Bool.noConfusion hV.2⟩⟩

def blindView : View AnchorKind Unit := ⟨fun _ => ()⟩

theorem ironChain_ke_zhou_qiu_jian_on_bird :
    ¬ LueV blindView (fun s => AnchorViable false s (grabObservedShu.act₀ s)) ∧
    (∃ s, blindView.proj s = () ∧ ¬ AnchorViable false s (grabObservedShu.act₀ s)) :=
  ⟨fun hCl =>
    (fun hV : AnchorViable false .flyingBird .flyingBird => Bool.noConfusion hV.1)
      (hCl .goodIronChain ⟨rfl, rfl⟩ .flyingBird rfl),
   ⟨.flyingBird, rfl, fun hV => Bool.noConfusion hV.1⟩⟩

def chainVesselDissipative : DiscreteDissipative Nat natOrderedScale Nat Unit Unit where
  step := fun integrity _ integrity' => integrity' + 1 ≤ integrity
  out := fun _ _ => ()
  storage := fun integrity => integrity
  inRate := fun _ _ => 0
  outRate := fun _ _ => 1
  dissipative := fun _ _ _ h => h

theorem ironChain_qi_unfed_breaks (x : Nat → Nat) (u : Nat → Unit) :
    ¬ (∀ t, chainVesselDissipative.step (x t) (u t) (x (t + 1))) :=
  qi_finite_dissipation_fails_unfed chainVesselDissipative
    (fun _ _ => rfl) (fun _ _ => Nat.le_refl 1) x u

def cliffFa : FaPrinciple Bool AnchorKind AnchorKind CliffDomain AnchorViable where
  choose := fun primaryBroken _ _ =>
    match primaryBroken with
    | true => .backupIronChain
    | false => .goodIronChain
  sound := fun primaryBroken _ _ => by
    cases primaryBroken with
    | false => exact ⟨rfl, rfl⟩
    | true => exact ⟨rfl, rfl⟩

theorem ironChain_fa_switches_to_backup :
    ∃ k₂ : AnchorKind, k₂ ≠ .goodIronChain ∧ AnchorViable true .goodIronChain k₂ :=
  non_vessel_fa_survives_qi_break cliffFa (w₁ := true) trivial .goodIronChain .goodIronChain
    (fun hV => Bool.noConfusion hV.2)

theorem ironChain_yan_refutes_and_blocks_eternal :
    (¬ ∀ k, AnchorViable false k k) ∧
    ∀ cert : (Nat → Bool) → Prop,
      Closed (fun a b => a 0 = b 0) cert →
      (∀ tr, cert tr → ∀ n, tr n = true) → ¬ cert (fun _ => true) :=
  ⟨yan_refutes_false_claim (fun k => AnchorViable false k k) (t := .flyingBird)
     (fun hV => Bool.noConfusion hV.1),
   fun cert hCl =>
     (yan_blocks_eternal_cert (fun T (tr : Nat → Bool) => tr T) 0
       (trGood := fun _ => true)
       (trBad := fun n => match n with | 0 => true | _ + 1 => false)
       rfl (fun _ => rfl) (fun h => Bool.noConfusion (h 1)) cert hCl).1⟩

def coarseNameView : NameView AnchorKind Unit := ⟨fun _ => ()⟩

def exactNameView : NameView AnchorKind Bool :=
  ⟨fun k => isGrounded k && isIntact false k⟩

theorem ironChain_coarse_vs_exact_name :
    (QueV coarseNameView (fun k => AnchorViable false k k) () ∧
      ¬ ExactName coarseNameView (fun k => AnchorViable false k k)) ∧
    ExactName exactNameView (fun k => AnchorViable false k k) :=
  ⟨coarseName_splits_fiber coarseNameView (fun k => AnchorViable false k k)
     (e₁ := .goodIronChain) (e₂ := .flyingBird)
     rfl rfl ⟨rfl, rfl⟩ (fun hV => Bool.noConfusion hV.1),
   fun x hx y hEq => by
     cases x <;> cases y
     · exact hx
     · exact Bool.noConfusion hEq
     · exact Bool.noConfusion hEq
     · exact ⟨rfl, rfl⟩
     · exact Bool.noConfusion hx.2
     · exact Bool.noConfusion hx.2
     · exact Bool.noConfusion hx.2
     · exact Bool.noConfusion hx.2
     · exact Bool.noConfusion hx.1
     · exact Bool.noConfusion hx.1
     · exact Bool.noConfusion hx.1
     · exact Bool.noConfusion hx.1
     · exact ⟨rfl, rfl⟩
     · exact Bool.noConfusion hEq
     · exact Bool.noConfusion hEq
     · exact hx⟩

/-! ## Part 3: `天行健` (`独 ⊭`) & `Becoming.SeamLoop` Dual-Clock Alignment Guard -/

def tianDyn (d : Bool) : Prop := d = true

def junziTarget : Bool × Bool → Prop
  | (d, v) => d = true ∧ v = true

theorem tianxingjian_dynamics_cannot_entail_stance :
    QueV (forgetValView : View (Bool × Bool) Bool) junziTarget true ∧
    ¬ (∀ p : Bool × Bool, pullback (forgetValView : View (Bool × Bool) Bool) tianDyn p → junziTarget p) := by
  have hQ : QueV (forgetValView : View (Bool × Bool) Bool) junziTarget true :=
    ⟨⟨(true, true), rfl, rfl, rfl⟩,
     ⟨(true, false), rfl, fun ⟨_, hv⟩ => Bool.noConfusion hv⟩⟩
  refine ⟨hQ, ?_⟩
  intro hEnt
  exact (wall2_forgetVal_split_refutes_normative_entailment hQ tianDyn).1 hEnt rfl

theorem tianxingjian_with_offer_holds : junziTarget (true, true) :=
  ⟨rfl, rfl⟩

def seamPrefixView : View FinitePlantHistory (List Nat) where
  proj := obsPrefix 3

theorem seamLoop_prefix3_is_que :
    ∃ q₀ : List Nat, QueV seamPrefixView historyViable q₀ := by
  obtain ⟨h₁, h₂, hEq, hv₁, hv₂⟩ := recognition_backedge_witness.2.2
  exact ⟨seamPrefixView.proj h₁, ⟨h₁, rfl, hv₁⟩, ⟨h₂, hEq.symm, hv₂⟩⟩

theorem seamLoop_yan_cannot_certify_li (n : Nat) : ¬ ModeHom .yan (.li n) :=
  no_yan_to_li n

theorem seamLoop_reserve_refinement_restores_ding :
    let s₀ := initPlant 6
    let mFast := stepViolationMonitor 1
    (rawDrainOrbit sharedFacadePlant s₀ 3).sub = 0 ∧
    (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ 2).2.1 = true ∧
    ∀ t, 1 ≤ (monitorControlledOrbit sharedFacadePlant (fun s => s.sub) mFast s₀ t).1.sub :=
  recognition_backedge_witness.1

end WenLi.Cases
