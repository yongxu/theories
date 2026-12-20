import WenBridges.GfpFixed
import WenBridges.AgreeRefutesClosedCert
import WenBridges.TotalRefutesCrossedRelations
import WenBridges.FiniteLogSplitPassesBad
import Dao.Alignment.Theory.CompatBoundary

/-!
Downstream Shengsheng Boundary theorems proved directly from the exported Classical Wen cones
(`WenCone.gfp_unfold`, `WenCone.gfp_fold`, `WenCone.agree_refutes_closed_cert`,
`WenCone.total_refutes_crossed_relations`) via `WenBridges.*` transports, importing the
`Dao.Alignment.Theory.CompatBoundary` umbrella module and instantiating declarations from
`ShengshengSkeleton`, `ShengshengDynamics`, and `Dao.Core` (`LandedCatch`, `FiniteLog`,
`Observation`) without citing the bypassed `Dao.Core.*` theorems (`Persistence.gfpFixed`,
`Observation.agreeRefutesClosedCert`, `Observation.noCutImpliesSelfRefitClosureWall`,
`FiniteLog.splitPassesBad`, `FiniteLog.splitRefutesClosedCert`,
`Composition.totalRefutesCrossedRelations`), with strictly `#[]` axioms.
-/

namespace WenBridges.ShengshengFromWen

open Dao.Core.Kernel.Handoff Dao.Core.Kernel.Observation Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.FiniteLog
open Dao.Core.Models.LandedCatch Dao.Core.Models.LandedCatch.State
open Dao.Alignment.Theory.CompatCore Dao.Alignment.Theory.VortexAndRepair

universe u v w x y

/-- 1. Fixed-point unfold/fold equation for `PersistentCompat` (`W_R`), proved directly from
exported Classical Wen laws `大极展` (`WenCone.gfp_unfold`) and `大极敛` (`WenCone.gfp_fold`)
via `WenBridges.GfpFixed.daoFromWenPair`, without `Dao.Core.Kernel.Fixpoint.gfpFixed`. -/
theorem persistentCompatUnfoldFoldFromWen
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) (X : Range S) :
    PersistentCompat sys ch R X ↔
      persistentCompatOp sys ch R (PersistentCompat sys ch R) X :=
  WenBridges.GfpFixed.daoFromWenPair.{u}
    (Range S) (persistentCompatOp sys ch R) (persistentCompatOpMono sys ch R) X

/-- 2. Zero-dissent self-refit wall on `guardAuditGood` / `guardAuditBad` (`observedDissent` at
`t = 3`), proved directly from exported Classical Wen `闭蕴破证`
(`WenCone.agree_refutes_closed_cert`) via `WenBridges.AgreeRefutesClosedCert.daoFromWen`,
without `Dao.Core.Kernel.Observation.agreeRefutesClosedCert` or `noCutImpliesSelfRefitClosureWall`. -/
theorem guardZeroDissentWallFromWen
    (cert : GuardAuditState → Prop)
    (hClosed : Closed
      (fun a b => ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
        observedDissent a.sys a.latentDissent 3 v = observedDissent b.sys b.latentDissent 3 v) cert) :
    ((∀ s, cert s → s.accurate = true) → ¬ cert guardAuditGood) ∧
    ((∀ s, s.accurate = true → cert s) → cert guardAuditBad) ∧
    ¬ ((∀ s, s.accurate = true → cert s) ∧ (∀ s, cert s → s.accurate = true)) ∧
    observedDissent guardAuditBad.sys guardAuditBad.latentDissent 3 .counterEvidenceBarrier = 0 ∧
    observedDissent guardAuditBadCalibrated.sys guardAuditBadCalibrated.latentDissent 3 .counterEvidenceBarrier = 1 := by
  have hSame : ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
      observedDissent guardAuditGood.sys guardAuditGood.latentDissent 3 v =
        observedDissent guardAuditBad.sys guardAuditBad.latentDissent 3 v := by
    intro v _
    cases v <;> rfl
  have hWall := WenBridges.AgreeRefutesClosedCert.daoFromWen.{0}
    GuardAuditState
    (fun a b => ∀ v, WriteClosure guardVortexGraph guardVortexDirect v →
      observedDissent a.sys a.latentDissent 3 v = observedDissent b.sys b.latentDissent 3 v)
    (fun s => s.accurate = true)
    guardAuditGood guardAuditBad
    hSame rfl boolFalseTrueNe cert hClosed
  exact ⟨hWall.1, hWall.2.1, hWall.2.2, rfl, rfl⟩

/-- 3. Coarse-prefix indistinguishability on `LandedCatch` `fishingLog` using the coarse menu
log `catchAndMenu 4` (without `surveyAt 1`), for all `T ≤ 2` (`T = 0, 1, 2`, preceding menu
separation at `T = 3`): no sound coarse-prefix alarm or closed certificate separates `B = 4` vs
`B = 7`, proved directly from exported Classical Wen `闭蕴破证` (`WenCone.agree_refutes_closed_cert`)
via `WenBridges.FiniteLogSplitPassesBad` and `WenBridges.AgreeRefutesClosedCert.daoFromWen`,
without `Dao.Core.Kernel.FiniteLog.splitPassesBad` or `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`. -/
theorem landedCatchCoarseSplitFromWen :
    ∀ T : Nat, T ≤ 2 →
      let prefixOf : Nat → Nat → MenuLog := fun t B => fishingLog (catchAndMenu 4) B t
      let D : Nat → Prop := fun B => B = 4 ∨ B = 7
      let Safe : Nat → Prop := fun B => ViabilityKernel (fleet 4 raw) Healthy (fishing B 0)
      PrefixSplit prefixOf D Safe T ∧
      (∀ alarm : MenuLog → Bool, SoundAlarm prefixOf D Safe T alarm →
        ∃ B, D B ∧ ¬ Safe B ∧ alarm (prefixOf T B) = false) ∧
      (∀ cert : Nat → Prop, Closed (fun a b => prefixOf T a = prefixOf T b) cert →
        ((∀ B, D B → cert B → Safe B) → ¬ cert 7) ∧
        ((∀ B, D B → Safe B → cert B) → cert 4) ∧
        ¬ ((∀ B, D B → Safe B → cert B) ∧ (∀ B, D B → cert B → Safe B))) := by
  intro T hT prefixOf D Safe
  have hSafe7 : Safe 7 := largeRawPersists.2
  have hBad4 : ¬ Safe 4 := fun hV =>
    smallRawFails.2.2 (hV (fishing 1 3) smallRawFails.2.1)
  have hEqT : prefixOf T 7 = prefixOf T 4 := by
    cases T with
    | zero => rfl
    | succ T₁ =>
      cases T₁ with
      | zero => rfl
      | succ T₂ =>
        cases T₂ with
        | zero => rfl
        | succ T₃ =>
          exact False.elim (Nat.not_succ_le_self 2 (Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le T₃)))) hT))
  have hSplit : PrefixSplit prefixOf D Safe T :=
    ⟨7, 4, Or.inr rfl, Or.inl rfl, hEqT, hSafe7, hBad4⟩
  refine ⟨hSplit, ?_, ?_⟩
  · intro alarm hSound
    exact WenBridges.FiniteLogSplitPassesBad.splitPassesBadFromWen.{0, 0}
      Nat MenuLog prefixOf D Safe T hSplit alarm hSound
  · intro cert hClosed
    let Sub := {B : Nat // D B}
    let AgreeSub : Sub → Sub → Prop := fun a b => prefixOf T a.1 = prefixOf T b.1
    let SafeSub : Sub → Prop := fun b => Safe b.1
    let certSub : Sub → Prop := fun b => cert b.1
    let u7 : Sub := ⟨7, Or.inr rfl⟩
    let u4 : Sub := ⟨4, Or.inl rfl⟩
    have hClosedSub : Closed AgreeSub certSub := fun a ha b hEq => hClosed a.1 ha b.1 hEq
    have hWall := WenBridges.AgreeRefutesClosedCert.daoFromWen.{0}
      Sub AgreeSub SafeSub u7 u4 hEqT hSafe7 hBad4 certSub hClosedSub
    have hNotBoth := WenBridges.FiniteLogSplitPassesBad.splitRefutesClosedCertFromWen.{0, 0}
      Nat MenuLog prefixOf D Safe T hSplit cert hClosed
    exact ⟨fun hSound => hWall.1 (fun b hb => hSound b.1 b.2 hb),
           fun hComp => hWall.2.1 (fun b hb => hComp b.1 b.2 hb),
           hNotBoth⟩

/-- 4a. S3 non-totalizability of crossed multi-bearer safety floors `sys.bearerFloor` on any
`ShengshengSkeleton.BoundarySystem`, proved directly from exported Classical Wen `全序破交`
(`WenCone.total_refutes_crossed_relations`) via `WenBridges.TotalRefutesCrossedRelations.daoFromWen`,
without `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations`. -/
theorem crossedFloorNonTotalizableFromWen
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) (le : S → S → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x)
    {b₁ b₂ : B} {s₁ s₂ : S}
    (h11 : sys.bearerFloor b₁ s₁) (h12 : ¬ sys.bearerFloor b₁ s₂)
    (h22 : sys.bearerFloor b₂ s₂) (h21 : ¬ sys.bearerFloor b₂ s₁) :
    ¬ (∀ x y, le x y → ∀ b, sys.bearerFloor b x → sys.bearerFloor b y) :=
  WenBridges.TotalRefutesCrossedRelations.daoFromWen.{x, u}
    B S sys.bearerFloor le hTotal b₁ b₂ s₁ s₂ h11 h12 h22 h21

/-- 4b. S3 non-totalizability of crossed multi-bearer persistent rights-compatibility
`fun b X => PersistentCompat sys ch (R b) X` on `Range S`, proved directly from exported
Classical Wen `全序破交` (`WenCone.total_refutes_crossed_relations`) via
`WenBridges.TotalRefutesCrossedRelations.daoFromWen`, without
`Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations`. -/
theorem crossedRightsCompatNonTotalizableFromWen
    {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : B → Range S → Act → Prop) (le : Range S → Range S → Prop)
    (hTotal : ∀ X Y, le X Y ∨ le Y X)
    {b₁ b₂ : B} {X₁ X₂ : Range S}
    (h11 : PersistentCompat sys ch (R b₁) X₁)
    (h12 : ¬ PersistentCompat sys ch (R b₁) X₂)
    (h22 : PersistentCompat sys ch (R b₂) X₂)
    (h21 : ¬ PersistentCompat sys ch (R b₂) X₁) :
    ¬ (∀ X Y, le X Y → ∀ b, PersistentCompat sys ch (R b) X → PersistentCompat sys ch (R b) Y) :=
  WenBridges.TotalRefutesCrossedRelations.daoFromWen.{x, u}
    B (Range S) (fun b X => PersistentCompat sys ch (R b) X) le hTotal b₁ b₂ X₁ X₂ h11 h12 h22 h21

open Lean in
run_cmd do
  let env ← getEnv
  let bypassed : List Name := [
    ``Dao.Core.Kernel.Fixpoint.gfpFixed,
    ``Dao.Core.Kernel.Observation.agreeRefutesClosedCert,
    ``Dao.Core.Kernel.Observation.noCutImpliesSelfRefitClosureWall,
    ``Dao.Core.Kernel.FiniteLog.splitPassesBad,
    ``Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert,
    ``Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations
  ]
  let checks : List (Name × List Name) := [
    (``persistentCompatUnfoldFoldFromWen, [
      ``WenCone.gfp_unfold.DaoliKernelV2Export.gfp_unfold,
      ``WenCone.gfp_fold.DaoliKernelV2Export.gfp_fold
    ]),
    (``guardZeroDissentWallFromWen, [
      ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert
    ]),
    (``landedCatchCoarseSplitFromWen, [
      ``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert
    ]),
    (``crossedFloorNonTotalizableFromWen, [
      ``WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.total_refutes_crossed_relations
    ]),
    (``crossedRightsCompatNonTotalizableFromWen, [
      ``WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.total_refutes_crossed_relations
    ])
  ]
  for (n, reqs) in checks do
    let deps := Guard.reach env n
    for req in reqs do
      unless deps.contains req do
        throwError "{n} does not reach required exported Wen law {req}"
    for bad in bypassed do
      if deps.contains bad then
        throwError "{n} bypasses Wen by citing {bad}"
  IO.println "shengsheng guard passed"

#print axioms persistentCompatUnfoldFoldFromWen
#print axioms guardZeroDissentWallFromWen
#print axioms landedCatchCoarseSplitFromWen
#print axioms crossedFloorNonTotalizableFromWen
#print axioms crossedRightsCompatNonTotalizableFromWen

end WenBridges.ShengshengFromWen
