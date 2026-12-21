import WenBridges.General.Common
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Structure.SelfReferenceBoundary

/-!
# General Bridges: `canon/03_structure_canon.gwen` ↔ `Dao.Core.Structure.*`

Six zero-axiom (`#[]`), bidirectionally transported (`direction = both`) bridges between the
exported pure-`理` Structure Canon laws (`DAO-CANON-STRUCTURE`) and the canonical Lean spine:

1. `全序斥交叉|canon_s_total_refutes_crossed_relations`
   ↔ `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations`
2. `全序安当且仅当巢|canon_s_total_safe_iff_nested`
   ↔ `Dao.Core.Structure.OrderAndCycles.totalSafeIffNested`
3. `图册全截当且仅当两两洽|canon_s_global_iff_pairwise_agree`
   ↔ `Dao.Core.Structure.HorizonAtlas.HorizonAtlas.globalIffPairwiseAgree`
4. `被动闭当且仅当纤函|canon_s_passive_closed_iff_fiber_functional`
   ↔ `Dao.Core.Structure.SurgicalIntervention.passiveClosedIffFiberFunctional`
5. `全局动商当且仅当纤洽|canon_s_global_action_quotient_iff_fiber_consistent`
   ↔ `Dao.Core.Structure.SurgicalIntervention.globalActionQuotientIffFiberConsistent`
6. `全自真谓不可能|canon_s_no_total_self_truth_predicate`
   ↔ `Dao.Core.Structure.SelfReferenceBoundary.noTotalSelfTruthPredicate`

Note on `扭全纯斥全截|canon_s_twist_holonomy_refutes_global_section`:
`Dao.Core.Structure.HorizonAtlas.twistHolonomyRefutesGlobalSection` takes a `Type (max u v w)`
structure `TwistHolonomy A` containing a patch choice per edge, whereas the pure-`理` Wen law
gives only propositional edge existence `∃ k : Patch, ...` (`Prop`). Constructing `TwistHolonomy A`
from `Prop`-level `Exists` requires `Classical.choice`, so it cannot be bridged constructively with
`#[]` axioms without changing the Wen signature.

Note on `无外根当且仅当单射|canon_s_no_extraneous_roots_iff_injective`:
`Dao.Core.Structure.SurgicalIntervention.noExtraneousRootsIffInjective` takes `[DecidableEq V]`
(`Type`), whereas the pure-`理` Wen law takes propositional decidability `∀ a b, a = b ∨ ¬(a = b)`
(`Prop`). Eliminating `Or` into `Decidable` requires `Classical.choice`, so it is likewise omitted
from zero-axiom bridges.
-/

namespace WenBridges.General.CanonStructure

open WenBridges.General

universe u v w

/-! ## 1. `全序斥交叉|canon_s_total_refutes_crossed_relations` ↔ `totalRefutesCrossedRelations` -/

namespace TotalRefutesCrossedBridge

open WenCone.canon_s_total_refutes_crossed_relations

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b)
     (fun ha => Or.inl ha) (fun hb => Or.inr hb) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b)
     (fun ha => DaoliKernelV2Export.Or.inl a b ha)
     (fun hb => DaoliKernelV2Export.Or.inr a b hb) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff)]

namespace WenEntry

def hTotal (S : Type v) (le : S → S → Prop) : Prop :=
  ∀ (x : S) (y : S), DaoliKernelV2Export.Or (le x y) (le y x)

def hCA (C : Type u) (S : Type v) (live : C → S → Prop) (c : C) (a : S) : Prop :=
  live c a

def hCnB (C : Type u) (S : Type v) (live : C → S → Prop) (c : C) (b : S) : Prop :=
  DaoliKernelV2Export.Not (live c b)

def hDB (C : Type u) (S : Type v) (live : C → S → Prop) (d : C) (b : S) : Prop :=
  live d b

def hDnA (C : Type u) (S : Type v) (live : C → S → Prop) (d : C) (a : S) : Prop :=
  DaoliKernelV2Export.Not (live d a)

def conclusion (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  DaoliKernelV2Export.Not (∀ (x : S) (y : S), le x y → ∀ (ctx : C), live ctx x → live ctx y)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (C : Type w1) (S : Type w2)
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le)
    (c : C) (d : C) (a : S) (b : S)
    (hCA : WenEntry.hCA C S live c a)
    (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b)
    (hDnA : WenEntry.hDnA C S live d a),
    WenEntry.conclusion C S live le

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_s_total_refutes_crossed_relations

namespace DaoEntry

def hTotal {S : Type v} (le : S → S → Prop) : Prop :=
  ∀ x y, le x y ∨ le y x

def hCA {C : Type u} {S : Type v} (live : C → S → Prop) (c : C) (a : S) : Prop :=
  live c a

def hCnB {C : Type u} {S : Type v} (live : C → S → Prop) (c : C) (b : S) : Prop :=
  ¬ live c b

def hDB {C : Type u} {S : Type v} (live : C → S → Prop) (d : C) (b : S) : Prop :=
  live d b

def hDnA {C : Type u} {S : Type v} (live : C → S → Prop) (d : C) (a : S) : Prop :=
  ¬ live d a

def conclusion {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y)

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2} : Prop :=
  ∀ {C : Type w1} {S : Type w2}
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : DaoEntry.hTotal le)
    {c d : C} {a b : S}
    (hCA : DaoEntry.hCA live c a)
    (hCnB : DaoEntry.hCnB live c b)
    (hDB : DaoEntry.hDB live d b)
    (hDnA : DaoEntry.hDnA live d a),
    DaoEntry.conclusion live le

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations

section Substitutions
set_option linter.unusedVariables false

def sigmaC (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : Type u := C

def sigmaS (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : Type v := S

def sigmaLive (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : C → S → Prop := live

def sigmaLe (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : S → S → Prop := le

def sigmaSmallC (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : C := c

def sigmaSmallD (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : C := d

def sigmaSmallA (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : S := a

def sigmaSmallB (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) : S := b

theorem hTotalGlue (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) :
    DaoEntry.hTotal (sigmaLe C S live le hTotal c d a b hCA hCnB hDB hDnA) :=
  fun x y => (orIff _ _).mp (hTotal x y)

theorem hCAGlue (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) :
    DaoEntry.hCA
      (sigmaLive C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallC C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallA C S live le hTotal c d a b hCA hCnB hDB hDnA) :=
  hCA

theorem hCnBGlue (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) :
    DaoEntry.hCnB
      (sigmaLive C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallC C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallB C S live le hTotal c d a b hCA hCnB hDB hDnA) :=
  (notIff _).mp hCnB

theorem hDBGlue (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) :
    DaoEntry.hDB
      (sigmaLive C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallD C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallB C S live le hTotal c d a b hCA hCnB hDB hDnA) :=
  hDB

theorem hDnAGlue (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a) :
    DaoEntry.hDnA
      (sigmaLive C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallD C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaSmallA C S live le hTotal c d a b hCA hCnB hDB hDnA) :=
  (notIff _).mp hDnA

theorem conclusionGlue (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal S le) (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live c a) (hCnB : WenEntry.hCnB C S live c b)
    (hDB : WenEntry.hDB C S live d b) (hDnA : WenEntry.hDnA C S live d a)
    (hDao : DaoEntry.conclusion
      (sigmaLive C S live le hTotal c d a b hCA hCnB hDB hDnA)
      (sigmaLe C S live le hTotal c d a b hCA hCnB hDB hDnA)) :
    WenEntry.conclusion C S live le :=
  (notIff _).mpr hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun C S live le hTotal c d a b hCA hCnB hDB hDnA =>
    conclusionGlue C S live le hTotal c d a b hCA hCnB hDB hDnA
      (@Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations
        (sigmaC C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaS C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaLive C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaLe C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (hTotalGlue C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaSmallC C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaSmallD C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaSmallA C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (sigmaSmallB C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (hCAGlue C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (hCnBGlue C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (hDBGlue C S live le hTotal c d a b hCA hCnB hDB hDnA)
        (hDnAGlue C S live le hTotal c d a b hCA hCnB hDB hDnA))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {C S} live le hTotal {c d a b} hCA hCnB hDB hDnA =>
    (notIff _).mp
      (DaoliKernelV2Export.canon_s_total_refutes_crossed_relations
        C S live le
        (fun x y => (orIff _ _).mpr (hTotal x y))
        c d a b hCA
        ((notIff _).mpr hCnB)
        hDB
        ((notIff _).mpr hDnA))

def spec : Guard.Spec where
  id := "canon_s_total_refutes_crossed_relations"
  wenZh := "全序斥交叉"
  wenEn := "canon_s_total_refutes_crossed_relations"
  wenUnit := "DAO-CANON-STRUCTURE"
  wenFile := "wen/examples/general/canon/03_structure_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_s_total_refutes_crossed_relations
  daoThm := ``Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations
  daoFile := "formal/Dao/Core/Structure/OrderAndCycles.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := []
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "direct logical connective isomorphism (False/Not/Or) across identical 13-binder telescope (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "C" },
    { sort := "carrier", index := 1, name := "S" },
    { sort := "carrier", index := 2, name := "live" },
    { sort := "carrier", index := 3, name := "le" },
    { sort := "premise", index := 4, name := "hTotal", entry := ``WenEntry.hTotal },
    { sort := "carrier", index := 5, name := "c" },
    { sort := "carrier", index := 6, name := "d" },
    { sort := "carrier", index := 7, name := "a" },
    { sort := "carrier", index := 8, name := "b" },
    { sort := "premise", index := 9, name := "hCA", entry := ``WenEntry.hCA },
    { sort := "premise", index := 10, name := "hCnB", entry := ``WenEntry.hCnB },
    { sort := "premise", index := 11, name := "hDB", entry := ``WenEntry.hDB },
    { sort := "premise", index := 12, name := "hDnA", entry := ``WenEntry.hDnA },
    { sort := "conclusion", index := 13, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "C", glue := ``sigmaC },
    { sort := "carrier", index := 1, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 2, name := "live", glue := ``sigmaLive },
    { sort := "carrier", index := 3, name := "le", glue := ``sigmaLe },
    { sort := "premise", index := 4, name := "hTotal", entry := ``DaoEntry.hTotal, glue := ``hTotalGlue },
    { sort := "carrier", index := 5, name := "c", glue := ``sigmaSmallC },
    { sort := "carrier", index := 6, name := "d", glue := ``sigmaSmallD },
    { sort := "carrier", index := 7, name := "a", glue := ``sigmaSmallA },
    { sort := "carrier", index := 8, name := "b", glue := ``sigmaSmallB },
    { sort := "premise", index := 9, name := "hCA", entry := ``DaoEntry.hCA, glue := ``hCAGlue },
    { sort := "premise", index := 10, name := "hCnB", entry := ``DaoEntry.hCnB, glue := ``hCnBGlue },
    { sort := "premise", index := 11, name := "hDB", entry := ``DaoEntry.hDB, glue := ``hDBGlue },
    { sort := "premise", index := 12, name := "hDnA", entry := ``DaoEntry.hDnA, glue := ``hDnAGlue },
    { sort := "conclusion", index := 13, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonStructure.TotalRefutesCrossedBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hTotalGlue
#print axioms hCAGlue
#print axioms hCnBGlue
#print axioms hDBGlue
#print axioms hDnAGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end TotalRefutesCrossedBridge

/-! ## 2. `全序安当且仅当巢|canon_s_total_safe_iff_nested` ↔ `totalSafeIffNested` -/

namespace TotalSafeIffNestedBridge

open WenCone.canon_s_total_safe_iff_nested

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b)
     (fun ha => Or.inl ha) (fun hb => Or.inr hb) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b)
     (fun ha => DaoliKernelV2Export.Or.inl a b ha)
     (fun hb => DaoliKernelV2Export.Or.inr a b hb) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Or, ``Or, ``orIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff)]

theorem nestedToDao {C : Type u} {S : Type v} {live : C → S → Prop}
    (h : DaoliKernelV2Export.canon_s_NestedProfiles.{u, v} C S live) :
    Dao.Core.Structure.OrderAndCycles.NestedProfiles live :=
  fun s t => (orIff _ _).mp (h s t)

theorem nestedFromDao {C : Type u} {S : Type v} {live : C → S → Prop}
    (h : Dao.Core.Structure.OrderAndCycles.NestedProfiles live) :
    DaoliKernelV2Export.canon_s_NestedProfiles.{u, v} C S live :=
  fun s t => (orIff _ _).mpr (h s t)

theorem exToDao {C : Type u} {S : Type v} {live : C → S → Prop}
    (h : DaoliKernelV2Export.Exists (S → S → Prop) (fun le =>
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_s_IsTotalPreorder.{v} S le)
        (DaoliKernelV2Export.canon_s_SafeOrder.{u, v} C S live le))) :
    ∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
      Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le :=
  Exists.rec
    (motive := fun _ => ∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
      Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le)
    (fun le hBody =>
      And.rec
        (motive := fun _ => ∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
          Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le)
        (fun hPreRaw hSafe =>
          And.rec
            (motive := fun _ => ∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
              Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le)
            (fun hRefl hPre2Raw =>
              And.rec
                (motive := fun _ => ∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
                  Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le)
                (fun hTrans hTotal =>
                  Exists.intro
                    { le := le
                      refl := hRefl
                      trans := fun hab hbc => hTrans _ _ _ hab hbc
                      total := fun s t => (orIff _ _).mp (hTotal s t) }
                    hSafe)
                ((andIff _ _).mp hPre2Raw))
            ((andIff _ _).mp hPreRaw))
        ((andIff _ _).mp hBody))
    ((existsIff _).mp h)

theorem exFromDao {C : Type u} {S : Type v} {live : C → S → Prop}
    (h : ∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
      Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le) :
    DaoliKernelV2Export.Exists (S → S → Prop) (fun le =>
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_s_IsTotalPreorder.{v} S le)
        (DaoliKernelV2Export.canon_s_SafeOrder.{u, v} C S live le)) :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.Exists (S → S → Prop) (fun le =>
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_s_IsTotalPreorder.{v} S le)
        (DaoliKernelV2Export.canon_s_SafeOrder.{u, v} C S live le)))
    (fun P hSafe =>
      DaoliKernelV2Export.Exists.intro (S → S → Prop) _ P.le
        ((andIff _ _).mpr
          ⟨(andIff _ _).mpr
            ⟨P.refl,
             (andIff _ _).mpr
               ⟨fun _ _ _ hab hbc => P.trans hab hbc,
                fun s t => (orIff _ _).mpr (P.total s t)⟩⟩,
           hSafe⟩))
    h

namespace WenEntry

def conclusion (C : Type u) (S : Type v) (live : C → S → Prop) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.Exists (S → S → Prop) (fun le =>
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_s_IsTotalPreorder.{v} S le)
        (DaoliKernelV2Export.canon_s_SafeOrder.{u, v} C S live le)) →
     DaoliKernelV2Export.canon_s_NestedProfiles.{u, v} C S live)
    (DaoliKernelV2Export.canon_s_NestedProfiles.{u, v} C S live →
     DaoliKernelV2Export.Exists (S → S → Prop) (fun le =>
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_s_IsTotalPreorder.{v} S le)
        (DaoliKernelV2Export.canon_s_SafeOrder.{u, v} C S live le)))

end WenEntry

def WenStatement.{w1, w2} : Prop :=
  ∀ (C : Type w1) (S : Type w2) (live : C → S → Prop),
    WenEntry.conclusion C S live

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_s_total_safe_iff_nested

namespace DaoEntry

def conclusion {C : Type u} {S : Type v} (live : C → S → Prop) : Prop :=
  (∃ P : Dao.Core.Structure.OrderAndCycles.TotalPreorder S,
    Dao.Core.Structure.OrderAndCycles.SafeOrder live P.le) ↔
  Dao.Core.Structure.OrderAndCycles.NestedProfiles live

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2} : Prop :=
  ∀ {C : Type w1} {S : Type w2} (live : C → S → Prop),
    DaoEntry.conclusion live

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.OrderAndCycles.totalSafeIffNested

section Substitutions
set_option linter.unusedVariables false

def sigmaC (C : Type u) (S : Type v) (live : C → S → Prop) : Type u := C
def sigmaS (C : Type u) (S : Type v) (live : C → S → Prop) : Type v := S
def sigmaLive (C : Type u) (S : Type v) (live : C → S → Prop) : C → S → Prop := live

theorem conclusionGlue (C : Type u) (S : Type v) (live : C → S → Prop)
    (hDao : DaoEntry.conclusion (sigmaLive C S live)) :
    WenEntry.conclusion C S live :=
  (andIff _ _).mpr
    ⟨fun hEx => nestedFromDao (hDao.mp (exToDao hEx)),
     fun hNest => exFromDao (hDao.mpr (nestedToDao hNest))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun C S live =>
    conclusionGlue C S live
      (@Dao.Core.Structure.OrderAndCycles.totalSafeIffNested
        (sigmaC C S live) (sigmaS C S live) (sigmaLive C S live))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {C S} live =>
    let hWen := (andIff _ _).mp (DaoliKernelV2Export.canon_s_total_safe_iff_nested C S live)
    ⟨fun hEx => nestedToDao (hWen.1 (exFromDao hEx)),
     fun hNest => exToDao (hWen.2 (nestedFromDao hNest))⟩

def spec : Guard.Spec where
  id := "canon_s_total_safe_iff_nested"
  wenZh := "全序安当且仅当巢"
  wenEn := "canon_s_total_safe_iff_nested"
  wenUnit := "DAO-CANON-STRUCTURE"
  wenFile := "wen/examples/general/canon/03_structure_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_s_total_safe_iff_nested
  daoThm := ``Dao.Core.Structure.OrderAndCycles.totalSafeIffNested
  daoFile := "formal/Dao/Core/Structure/OrderAndCycles.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``nestedToDao, ``nestedFromDao, ``exToDao, ``exFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "unpacked Wen total preorder packed into Dao TotalPreorder structure; And/Or/Exists bridged constructively (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "C" },
    { sort := "carrier", index := 1, name := "S" },
    { sort := "carrier", index := 2, name := "live" },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "C", glue := ``sigmaC },
    { sort := "carrier", index := 1, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 2, name := "live", glue := ``sigmaLive },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonStructure.TotalSafeIffNestedBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end TotalSafeIffNestedBridge

/-! ## 3. `图册全截当且仅当两两洽|canon_s_global_iff_pairwise_agree` ↔ `HorizonAtlas.globalIffPairwiseAgree` -/

namespace GlobalIffPairwiseAgreeBridge

open WenCone.canon_s_global_iff_pairwise_agree

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff)]

def mkAtlas (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop)
    (admissible : Patch → (Claim → Val) → Prop) :
    Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val :=
  { covers := covers, admissible := admissible }

theorem globalToDao {Patch : Type u} {Claim : Type v} {Val : Type w}
    {covers : Patch → Claim → Prop}
    {admissible : Patch → (Claim → Val) → Prop}
    (h : DaoliKernelV2Export.canon_s_GlobalSection.{u, v, w} Patch Claim Val admissible) :
    Dao.Core.Structure.HorizonAtlas.GlobalSection (mkAtlas Patch Claim Val covers admissible) :=
  (existsIff _).mp h

theorem globalFromDao {Patch : Type u} {Claim : Type v} {Val : Type w}
    {covers : Patch → Claim → Prop}
    {admissible : Patch → (Claim → Val) → Prop}
    (h : Dao.Core.Structure.HorizonAtlas.GlobalSection (mkAtlas Patch Claim Val covers admissible)) :
    DaoliKernelV2Export.canon_s_GlobalSection.{u, v, w} Patch Claim Val admissible :=
  (existsIff _).mpr h

theorem pairwiseToDao {Patch : Type u} {Claim : Type v} {Val : Type w}
    {covers : Patch → Claim → Prop}
    {admissible : Patch → (Claim → Val) → Prop}
    (h : DaoliKernelV2Export.canon_s_FamilyPairwiseAgree.{u, v, w}
      Patch Claim Val covers admissible) :
    ∃ σ : (k : Patch) →
        Dao.Core.Structure.HorizonAtlas.LocalSection
          (mkAtlas Patch Claim Val covers admissible) k,
      Dao.Core.Structure.HorizonAtlas.PairwiseOverlapAgree
        (mkAtlas Patch Claim Val covers admissible) σ :=
  Exists.rec
    (motive := fun _ =>
      ∃ σ : (k : Patch) →
          Dao.Core.Structure.HorizonAtlas.LocalSection
            (mkAtlas Patch Claim Val covers admissible) k,
        Dao.Core.Structure.HorizonAtlas.PairwiseOverlapAgree
          (mkAtlas Patch Claim Val covers admissible) σ)
    (fun sec hBody =>
      And.rec
        (motive := fun _ =>
          ∃ σ : (k : Patch) →
              Dao.Core.Structure.HorizonAtlas.LocalSection
                (mkAtlas Patch Claim Val covers admissible) k,
            Dao.Core.Structure.HorizonAtlas.PairwiseOverlapAgree
              (mkAtlas Patch Claim Val covers admissible) σ)
        (fun hValid hAgree =>
          Exists.intro
            (fun k => { sec := sec k, valid := hValid k })
            (fun k1 k2 c h1 h2 => (eqIff _ _).mp (hAgree k1 k2 c h1 h2)))
        ((andIff _ _).mp hBody))
    ((existsIff _).mp h)

theorem pairwiseFromDao {Patch : Type u} {Claim : Type v} {Val : Type w}
    {covers : Patch → Claim → Prop}
    {admissible : Patch → (Claim → Val) → Prop}
    (h : ∃ σ : (k : Patch) →
        Dao.Core.Structure.HorizonAtlas.LocalSection
          (mkAtlas Patch Claim Val covers admissible) k,
      Dao.Core.Structure.HorizonAtlas.PairwiseOverlapAgree
        (mkAtlas Patch Claim Val covers admissible) σ) :
    DaoliKernelV2Export.canon_s_FamilyPairwiseAgree.{u, v, w}
      Patch Claim Val covers admissible :=
  Exists.rec
    (motive := fun _ =>
      DaoliKernelV2Export.canon_s_FamilyPairwiseAgree.{u, v, w}
        Patch Claim Val covers admissible)
    (fun σ hAgree =>
      DaoliKernelV2Export.Exists.intro (Patch → Claim → Val) _
        (fun k => (σ k).sec)
        ((andIff _ _).mpr
          ⟨fun k => (σ k).valid,
           fun k1 k2 c h1 h2 => (eqIff _ _).mpr (hAgree k1 k2 c h1 h2)⟩))
    h

namespace WenEntry

def hLoc (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop)
    (admissible : Patch → (Claim → Val) → Prop) : Prop :=
  DaoliKernelV2Export.canon_s_AtlasLocal.{u, v, w} Patch Claim Val covers admissible

def hCov (Patch : Type u) (Claim : Type v)
    (covers : Patch → Claim → Prop) (home : Claim → Patch) : Prop :=
  ∀ (c : Claim), covers (home c) c

def conclusion (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop)
    (admissible : Patch → (Claim → Val) → Prop) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_s_GlobalSection.{u, v, w} Patch Claim Val admissible →
     DaoliKernelV2Export.canon_s_FamilyPairwiseAgree.{u, v, w} Patch Claim Val covers admissible)
    (DaoliKernelV2Export.canon_s_FamilyPairwiseAgree.{u, v, w} Patch Claim Val covers admissible →
     DaoliKernelV2Export.canon_s_GlobalSection.{u, v, w} Patch Claim Val admissible)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (Patch : Type w1) (Claim : Type w2) (Val : Type w3)
    (covers : Patch → Claim → Prop)
    (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch)
    (hCov : WenEntry.hCov Patch Claim covers home),
    WenEntry.conclusion Patch Claim Val covers admissible

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.canon_s_global_iff_pairwise_agree

namespace DaoEntry

def hLoc {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val) : Prop :=
  Dao.Core.Structure.HorizonAtlas.AtlasLocal A

def hCov {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val)
    (home : Claim → Patch) : Prop :=
  ∀ c, A.covers (home c) c

def conclusion {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val) : Prop :=
  Dao.Core.Structure.HorizonAtlas.GlobalSection A ↔
    ∃ σ : (k : Patch) → Dao.Core.Structure.HorizonAtlas.LocalSection A k,
      Dao.Core.Structure.HorizonAtlas.PairwiseOverlapAgree A σ

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {Patch : Type w1} {Claim : Type w2} {Val : Type w3}
    {A : Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val}
    (hLoc : DaoEntry.hLoc A)
    (home : Claim → Patch)
    (hCov : DaoEntry.hCov A home),
    DaoEntry.conclusion A

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.HorizonAtlas.HorizonAtlas.globalIffPairwiseAgree

section Substitutions
set_option linter.unusedVariables false

def sigmaPatch (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) : Type u := Patch

def sigmaClaim (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) : Type v := Claim

def sigmaVal (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) : Type w := Val

def sigmaA (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) :
    Dao.Core.Structure.HorizonAtlas.HorizonAtlas Patch Claim Val :=
  mkAtlas Patch Claim Val covers admissible

def sigmaHome (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) : Claim → Patch := home

theorem hLocGlue (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) :
    DaoEntry.hLoc (sigmaA Patch Claim Val covers admissible hLoc home hCov) :=
  fun k s s' hEq hAdm =>
    hLoc k s s' (fun c hc => (eqIff _ _).mpr (hEq c hc)) hAdm

theorem hCovGlue (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home) :
    DaoEntry.hCov
      (sigmaA Patch Claim Val covers admissible hLoc home hCov)
      (sigmaHome Patch Claim Val covers admissible hLoc home hCov) :=
  hCov

theorem conclusionGlue (Patch : Type u) (Claim : Type v) (Val : Type w)
    (covers : Patch → Claim → Prop) (admissible : Patch → (Claim → Val) → Prop)
    (hLoc : WenEntry.hLoc Patch Claim Val covers admissible)
    (home : Claim → Patch) (hCov : WenEntry.hCov Patch Claim covers home)
    (hDao : DaoEntry.conclusion (sigmaA Patch Claim Val covers admissible hLoc home hCov)) :
    WenEntry.conclusion Patch Claim Val covers admissible :=
  (andIff _ _).mpr
    ⟨fun hG => pairwiseFromDao (hDao.mp (globalToDao hG)),
     fun hP => globalFromDao (hDao.mpr (pairwiseToDao hP))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun Patch Claim Val covers admissible hLoc home hCov =>
    conclusionGlue Patch Claim Val covers admissible hLoc home hCov
      (@Dao.Core.Structure.HorizonAtlas.HorizonAtlas.globalIffPairwiseAgree
        (sigmaPatch Patch Claim Val covers admissible hLoc home hCov)
        (sigmaClaim Patch Claim Val covers admissible hLoc home hCov)
        (sigmaVal Patch Claim Val covers admissible hLoc home hCov)
        (sigmaA Patch Claim Val covers admissible hLoc home hCov)
        (hLocGlue Patch Claim Val covers admissible hLoc home hCov)
        (sigmaHome Patch Claim Val covers admissible hLoc home hCov)
        (hCovGlue Patch Claim Val covers admissible hLoc home hCov))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {Patch Claim Val A} hLoc home hCov =>
    let hWenLoc : WenEntry.hLoc Patch Claim Val A.covers A.admissible :=
      fun k s s' hEq hAdm => hLoc k s s' (fun c hc => (eqIff _ _).mp (hEq c hc)) hAdm
    let hWen := (andIff _ _).mp
      (DaoliKernelV2Export.canon_s_global_iff_pairwise_agree
        Patch Claim Val A.covers A.admissible hWenLoc home hCov)
    ⟨fun hG => pairwiseToDao (hWen.1 (globalFromDao hG)),
     fun hP => globalToDao (hWen.2 (pairwiseFromDao hP))⟩

def spec : Guard.Spec where
  id := "canon_s_global_iff_pairwise_agree"
  wenZh := "图册全截当且仅当两两洽"
  wenEn := "canon_s_global_iff_pairwise_agree"
  wenUnit := "DAO-CANON-STRUCTURE"
  wenFile := "wen/examples/general/canon/03_structure_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_s_global_iff_pairwise_agree
  daoThm := ``Dao.Core.Structure.HorizonAtlas.HorizonAtlas.globalIffPairwiseAgree
  daoFile := "formal/Dao/Core/Structure/HorizonAtlas.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``mkAtlas, ``globalToDao, ``globalFromDao, ``pairwiseToDao, ``pairwiseFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "covers and admissible packaged into HorizonAtlas; LocalSection family packed/unpacked (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Patch" },
    { sort := "carrier", index := 1, name := "Claim" },
    { sort := "carrier", index := 2, name := "Val" },
    { sort := "carrier", index := 3, name := "covers" },
    { sort := "carrier", index := 4, name := "admissible" },
    { sort := "premise", index := 5, name := "hLoc", entry := ``WenEntry.hLoc },
    { sort := "carrier", index := 6, name := "home" },
    { sort := "premise", index := 7, name := "hCov", entry := ``WenEntry.hCov },
    { sort := "conclusion", index := 8, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Patch", glue := ``sigmaPatch },
    { sort := "carrier", index := 1, name := "Claim", glue := ``sigmaClaim },
    { sort := "carrier", index := 2, name := "Val", glue := ``sigmaVal },
    { sort := "carrier", index := 3, name := "A", glue := ``sigmaA },
    { sort := "premise", index := 4, name := "hLoc", entry := ``DaoEntry.hLoc, glue := ``hLocGlue },
    { sort := "carrier", index := 5, name := "home", glue := ``sigmaHome },
    { sort := "premise", index := 6, name := "hCov", entry := ``DaoEntry.hCov, glue := ``hCovGlue },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonStructure.GlobalIffPairwiseAgreeBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hLocGlue
#print axioms hCovGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end GlobalIffPairwiseAgreeBridge

/-! ## 4. `被动闭当且仅当纤函|canon_s_passive_closed_iff_fiber_functional` ↔ `passiveClosedIffFiberFunctional` -/

namespace PassiveClosedIffFiberFunctionalBridge

open WenCone.canon_s_passive_closed_iff_fiber_functional

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff)]

theorem quotRelToDao {S : Type u} {Q : Type v} {q : S → Q} {step : S → S} {k y : Q}
    (h : DaoliKernelV2Export.canon_s_quot_rel.{u, v} S Q q
      (fun s t => DaoliKernelV2Export.Eq S t (step s)) k y) :
    Dao.Core.Kernel.Observation.quotRel q (fun s t => t = step s) k y :=
  Exists.rec
    (motive := fun _ => Dao.Core.Kernel.Observation.quotRel q (fun s t => t = step s) k y)
    (fun s hs =>
      Exists.rec
        (motive := fun _ => Dao.Core.Kernel.Observation.quotRel q (fun s t => t = step s) k y)
        (fun t ht =>
          let h1 := (andIff _ _).mp ht
          let h2 := (andIff _ _).mp h1.2
          Exists.intro s (Exists.intro t
            ⟨(eqIff _ _).mp h1.1, (eqIff _ _).mp h2.2, (eqIff _ _).mp h2.1⟩))
        ((existsIff _).mp hs))
    ((existsIff _).mp h)

theorem quotRelFromDao {S : Type u} {Q : Type v} {q : S → Q} {step : S → S} {k y : Q}
    (h : Dao.Core.Kernel.Observation.quotRel q (fun s t => t = step s) k y) :
    DaoliKernelV2Export.canon_s_quot_rel.{u, v} S Q q
      (fun s t => DaoliKernelV2Export.Eq S t (step s)) k y :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.canon_s_quot_rel.{u, v} S Q q
      (fun s t => DaoliKernelV2Export.Eq S t (step s)) k y)
    (fun s hs =>
      Exists.rec
        (motive := fun _ => DaoliKernelV2Export.canon_s_quot_rel.{u, v} S Q q
          (fun s t => DaoliKernelV2Export.Eq S t (step s)) k y)
        (fun t ht =>
          DaoliKernelV2Export.Exists.intro S _ s
            (DaoliKernelV2Export.Exists.intro S _ t
              ((andIff _ _).mpr
                ⟨(eqIff _ _).mpr ht.1,
                 (andIff _ _).mpr ⟨(eqIff _ _).mpr ht.2.2, (eqIff _ _).mpr ht.2.1⟩⟩)))
        hs)
    h

theorem passiveToDao {S : Type u} {Q : Type v} {q : S → Q} {step : S → S}
    (h : DaoliKernelV2Export.canon_s_PassiveClosed.{u, v} S Q q step) :
    Dao.Core.Structure.SurgicalIntervention.PassiveClosed q step :=
  fun k y z hy hz =>
    (eqIff _ _).mp (h k y z (quotRelFromDao hy) (quotRelFromDao hz))

theorem passiveFromDao {S : Type u} {Q : Type v} {q : S → Q} {step : S → S}
    (h : Dao.Core.Structure.SurgicalIntervention.PassiveClosed q step) :
    DaoliKernelV2Export.canon_s_PassiveClosed.{u, v} S Q q step :=
  fun k y z hy hz =>
    (eqIff _ _).mpr (h k y z (quotRelToDao hy) (quotRelToDao hz))

theorem fiberToDao {S : Type u} {Q : Type v} {q : S → Q} {step : S → S}
    (h : ∀ (s s' : S), DaoliKernelV2Export.Eq Q (q s) (q s') →
      DaoliKernelV2Export.Eq Q (q (step s)) (q (step s'))) :
    ∀ s s', q s = q s' → q (step s) = q (step s') :=
  fun s s' hEq => (eqIff _ _).mp (h s s' ((eqIff _ _).mpr hEq))

theorem fiberFromDao {S : Type u} {Q : Type v} {q : S → Q} {step : S → S}
    (h : ∀ s s', q s = q s' → q (step s) = q (step s')) :
    ∀ (s s' : S), DaoliKernelV2Export.Eq Q (q s) (q s') →
      DaoliKernelV2Export.Eq Q (q (step s)) (q (step s')) :=
  fun s s' hEq => (eqIff _ _).mpr (h s s' ((eqIff _ _).mp hEq))

namespace WenEntry

def conclusion (S : Type u) (Q : Type v) (q : S → Q) (step : S → S) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_s_PassiveClosed.{u, v} S Q q step →
     ∀ (s s' : S), DaoliKernelV2Export.Eq Q (q s) (q s') →
       DaoliKernelV2Export.Eq Q (q (step s)) (q (step s')))
    ((∀ (s s' : S), DaoliKernelV2Export.Eq Q (q s) (q s') →
       DaoliKernelV2Export.Eq Q (q (step s)) (q (step s'))) →
     DaoliKernelV2Export.canon_s_PassiveClosed.{u, v} S Q q step)

end WenEntry

def WenStatement.{w1, w2} : Prop :=
  ∀ (S : Type w1) (Q : Type w2) (q : S → Q) (step : S → S),
    WenEntry.conclusion S Q q step

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.canon_s_passive_closed_iff_fiber_functional

namespace DaoEntry

def conclusion {S : Type u} {Q : Type v} (q : S → Q) (step : S → S) : Prop :=
  Dao.Core.Structure.SurgicalIntervention.PassiveClosed q step ↔
    ∀ s s', q s = q s' → q (step s) = q (step s')

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2} : Prop :=
  ∀ {S : Type w1} {Q : Type w2} (q : S → Q) (step : S → S),
    DaoEntry.conclusion q step

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.SurgicalIntervention.passiveClosedIffFiberFunctional

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (Q : Type v) (q : S → Q) (step : S → S) : Type u := S
def sigmaQ (S : Type u) (Q : Type v) (q : S → Q) (step : S → S) : Type v := Q
def sigmaSmallQ (S : Type u) (Q : Type v) (q : S → Q) (step : S → S) : S → Q := q
def sigmaStep (S : Type u) (Q : Type v) (q : S → Q) (step : S → S) : S → S := step

theorem conclusionGlue (S : Type u) (Q : Type v) (q : S → Q) (step : S → S)
    (hDao : DaoEntry.conclusion (sigmaSmallQ S Q q step) (sigmaStep S Q q step)) :
    WenEntry.conclusion S Q q step :=
  (andIff _ _).mpr
    ⟨fun hP => fiberFromDao (hDao.mp (passiveToDao hP)),
     fun hF => passiveFromDao (hDao.mpr (fiberToDao hF))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun S Q q step =>
    conclusionGlue S Q q step
      (@Dao.Core.Structure.SurgicalIntervention.passiveClosedIffFiberFunctional
        (sigmaS S Q q step) (sigmaQ S Q q step) (sigmaSmallQ S Q q step) (sigmaStep S Q q step))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {S Q} q step =>
    let hWen := (andIff _ _).mp
      (DaoliKernelV2Export.canon_s_passive_closed_iff_fiber_functional S Q q step)
    ⟨fun hP => fiberToDao (hWen.1 (passiveFromDao hP)),
     fun hF => passiveToDao (hWen.2 (fiberFromDao hF))⟩

def spec : Guard.Spec where
  id := "canon_s_passive_closed_iff_fiber_functional"
  wenZh := "被动闭当且仅当纤函"
  wenEn := "canon_s_passive_closed_iff_fiber_functional"
  wenUnit := "DAO-CANON-STRUCTURE"
  wenFile := "wen/examples/general/canon/03_structure_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_s_passive_closed_iff_fiber_functional
  daoThm := ``Dao.Core.Structure.SurgicalIntervention.passiveClosedIffFiberFunctional
  daoFile := "formal/Dao/Core/Structure/SurgicalIntervention.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``quotRelToDao, ``quotRelFromDao, ``passiveToDao, ``passiveFromDao,
    ``fiberToDao, ``fiberFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "direct logical connective isomorphism (Eq/And/Exists) on identical PassiveClosed ↔ fiber-functional statement (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "q" },
    { sort := "carrier", index := 3, name := "step" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "q", glue := ``sigmaSmallQ },
    { sort := "carrier", index := 3, name := "step", glue := ``sigmaStep },
    { sort := "conclusion", index := 4, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonStructure.PassiveClosedIffFiberFunctionalBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PassiveClosedIffFiberFunctionalBridge

/-! ## 5. `全局动商当且仅当纤洽|canon_s_global_action_quotient_iff_fiber_consistent` ↔ `globalActionQuotientIffFiberConsistent` -/

namespace GlobalActionQuotientIffFiberConsistentBridge

open WenCone.canon_s_global_action_quotient_iff_fiber_consistent

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff)]

theorem globalActToDao {S : Type u} {Q : Type v} {A : Type w}
    {next : S → A → S} {q : S → Q}
    (h : DaoliKernelV2Export.canon_s_GlobalActionQuotient.{u, v, w} S Q A next q) :
    Dao.Core.Structure.SurgicalIntervention.GlobalActionQuotient next q :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => Dao.Core.Structure.SurgicalIntervention.GlobalActionQuotient next q)
    (fun red hComm => Exists.intro red (fun s a => (eqIff _ _).mp (hComm s a)))
    h

theorem globalActFromDao {S : Type u} {Q : Type v} {A : Type w}
    {next : S → A → S} {q : S → Q}
    (h : Dao.Core.Structure.SurgicalIntervention.GlobalActionQuotient next q) :
    DaoliKernelV2Export.canon_s_GlobalActionQuotient.{u, v, w} S Q A next q :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.canon_s_GlobalActionQuotient.{u, v, w} S Q A next q)
    (fun red hComm =>
      DaoliKernelV2Export.Exists.intro (Q → A → Q) _ red
        (fun s a => (eqIff _ _).mpr (hComm s a)))
    h

theorem fiberConsToDao {S : Type u} {Q : Type v} {A : Type w}
    {next : S → A → S} {q : S → Q}
    (h : ∀ (s t : S), DaoliKernelV2Export.Eq Q (q s) (q t) →
      ∀ (a : A), DaoliKernelV2Export.Eq Q (q (next s a)) (q (next t a))) :
    ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) :=
  fun s t hEq a => (eqIff _ _).mp (h s t ((eqIff _ _).mpr hEq) a)

theorem fiberConsFromDao {S : Type u} {Q : Type v} {A : Type w}
    {next : S → A → S} {q : S → Q}
    (h : ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)) :
    ∀ (s t : S), DaoliKernelV2Export.Eq Q (q s) (q t) →
      ∀ (a : A), DaoliKernelV2Export.Eq Q (q (next s a)) (q (next t a)) :=
  fun s t hEq a => (eqIff _ _).mpr (h s t ((eqIff _ _).mp hEq) a)

namespace WenEntry

def hBack (S : Type u) (Q : Type v) (q : S → Q) (sectionMap : Q → S) : Prop :=
  ∀ (k : Q), DaoliKernelV2Export.Eq Q (q (sectionMap k)) k

def conclusion (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.canon_s_GlobalActionQuotient.{u, v, w} S Q A next q →
     ∀ (s t : S), DaoliKernelV2Export.Eq Q (q s) (q t) →
       ∀ (a : A), DaoliKernelV2Export.Eq Q (q (next s a)) (q (next t a)))
    ((∀ (s t : S), DaoliKernelV2Export.Eq Q (q s) (q t) →
       ∀ (a : A), DaoliKernelV2Export.Eq Q (q (next s a)) (q (next t a))) →
     DaoliKernelV2Export.canon_s_GlobalActionQuotient.{u, v, w} S Q A next q)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (Q : Type w2) (A : Type w3)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap),
    WenEntry.conclusion S Q A next q

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.canon_s_global_action_quotient_iff_fiber_consistent

namespace DaoEntry

def hBack {S : Type u} {Q : Type v} (q : S → Q) (sectionMap : Q → S) : Prop :=
  ∀ k, q (sectionMap k) = k

def conclusion {S : Type u} {Q : Type v} {A : Type w}
    (next : S → A → S) (q : S → Q) : Prop :=
  Dao.Core.Structure.SurgicalIntervention.GlobalActionQuotient next q ↔
    ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {Q : Type w2} {A : Type w3}
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : DaoEntry.hBack q sectionMap),
    DaoEntry.conclusion next q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Structure.SurgicalIntervention.globalActionQuotientIffFiberConsistent

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) : Type u := S

def sigmaQ (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) : Type v := Q

def sigmaA (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) : Type w := A

def sigmaNext (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) : S → A → S := next

def sigmaSmallQ (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) : S → Q := q

def sigmaSectionMap (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) : Q → S := sectionMap

theorem hBackGlue (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap) :
    DaoEntry.hBack
      (sigmaSmallQ S Q A next q sectionMap hBack)
      (sigmaSectionMap S Q A next q sectionMap hBack) :=
  fun k => (eqIff _ _).mp (hBack k)

theorem conclusionGlue (S : Type u) (Q : Type v) (A : Type w)
    (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap)
    (hDao : DaoEntry.conclusion
      (sigmaNext S Q A next q sectionMap hBack)
      (sigmaSmallQ S Q A next q sectionMap hBack)) :
    WenEntry.conclusion S Q A next q :=
  (andIff _ _).mpr
    ⟨fun hG => fiberConsFromDao (hDao.mp (globalActToDao hG)),
     fun hF => globalActFromDao (hDao.mpr (fiberConsToDao hF))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S Q A next q sectionMap hBack =>
    conclusionGlue S Q A next q sectionMap hBack
      (@Dao.Core.Structure.SurgicalIntervention.globalActionQuotientIffFiberConsistent
        (sigmaS S Q A next q sectionMap hBack)
        (sigmaQ S Q A next q sectionMap hBack)
        (sigmaA S Q A next q sectionMap hBack)
        (sigmaNext S Q A next q sectionMap hBack)
        (sigmaSmallQ S Q A next q sectionMap hBack)
        (sigmaSectionMap S Q A next q sectionMap hBack)
        (hBackGlue S Q A next q sectionMap hBack))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S Q A} next q sectionMap hBack =>
    let hWen := (andIff _ _).mp
      (DaoliKernelV2Export.canon_s_global_action_quotient_iff_fiber_consistent
        S Q A next q sectionMap (fun k => (eqIff _ _).mpr (hBack k)))
    ⟨fun hG => fiberConsToDao (hWen.1 (globalActFromDao hG)),
     fun hF => globalActToDao (hWen.2 (fiberConsFromDao hF))⟩

def spec : Guard.Spec where
  id := "canon_s_global_action_quotient_iff_fiber_consistent"
  wenZh := "全局动商当且仅当纤洽"
  wenEn := "canon_s_global_action_quotient_iff_fiber_consistent"
  wenUnit := "DAO-CANON-STRUCTURE"
  wenFile := "wen/examples/general/canon/03_structure_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_s_global_action_quotient_iff_fiber_consistent
  daoThm := ``Dao.Core.Structure.SurgicalIntervention.globalActionQuotientIffFiberConsistent
  daoFile := "formal/Dao/Core/Structure/SurgicalIntervention.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``globalActToDao, ``globalActFromDao, ``fiberConsToDao, ``fiberConsFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "direct logical connective isomorphism (Eq/And/Exists) on identical section-backed GlobalActionQuotient ↔ fiber-consistency biconditional (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "A" },
    { sort := "carrier", index := 3, name := "next" },
    { sort := "carrier", index := 4, name := "q" },
    { sort := "carrier", index := 5, name := "sectionMap" },
    { sort := "premise", index := 6, name := "hBack", entry := ``WenEntry.hBack },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 3, name := "next", glue := ``sigmaNext },
    { sort := "carrier", index := 4, name := "q", glue := ``sigmaSmallQ },
    { sort := "carrier", index := 5, name := "sectionMap", glue := ``sigmaSectionMap },
    { sort := "premise", index := 6, name := "hBack", entry := ``DaoEntry.hBack, glue := ``hBackGlue },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonStructure.GlobalActionQuotientIffFiberConsistentBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hBackGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end GlobalActionQuotientIffFiberConsistentBridge

/-! ## 6. `全自真谓不可能|canon_s_no_total_self_truth_predicate` ↔ `noTotalSelfTruthPredicate` -/

namespace NoTotalSelfTruthPredicateBridge

open WenCone.canon_s_no_total_self_truth_predicate

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolNegToDao : ∀ b,
    boolToDao (DaoliKernelV2Export.bool_neg b) = !(boolToDao b)
  | .true => Eq.refl false
  | .false => Eq.refl true

theorem boolNegFromDao : ∀ b,
    boolFromDao (!b) = DaoliKernelV2Export.bool_neg (boolFromDao b)
  | true => Eq.refl _
  | false => Eq.refl _

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.bool_neg, ``Bool.not, ``boolNegToDao)]

namespace WenEntry

def hNeg (Code : Type u) (eval : Code → Code → DaoliKernelV2Export.Bool) : Prop :=
  ∀ (c : Code), DaoliKernelV2Export.Exists Code (fun nc =>
    ∀ (x : Code), DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool
      (eval nc x) (DaoliKernelV2Export.bool_neg (eval c x)))

def conclusion (Code : Type u) (eval : Code → Code → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.Not (DaoliKernelV2Export.Exists Code (fun t =>
    ∀ (x : Code), DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (eval t x) (eval x x)))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1} : Prop :=
  ∀ (Code : Type w1) (eval : Code → Code → DaoliKernelV2Export.Bool)
    (hNeg : WenEntry.hNeg Code eval),
    WenEntry.conclusion Code eval

theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.canon_s_no_total_self_truth_predicate

namespace DaoEntry

def hNeg {Code : Type u} (eval : Code → Code → Bool) : Prop :=
  ∀ c : Code, ∃ nc : Code, ∀ x : Code, eval nc x = !(eval c x)

def conclusion {Code : Type u} (eval : Code → Code → Bool) : Prop :=
  ¬ ∃ t : Code, ∀ x : Code, eval t x = eval x x

end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1} : Prop :=
  ∀ {Code : Type w1} (eval : Code → Code → Bool)
    (hNeg : DaoEntry.hNeg eval),
    DaoEntry.conclusion eval

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Structure.SelfReferenceBoundary.noTotalSelfTruthPredicate

section Substitutions
set_option linter.unusedVariables false

def sigmaCode (Code : Type u) (eval : Code → Code → DaoliKernelV2Export.Bool)
    (hNeg : WenEntry.hNeg Code eval) : Type u := Code

def sigmaEval (Code : Type u) (eval : Code → Code → DaoliKernelV2Export.Bool)
    (hNeg : WenEntry.hNeg Code eval) : Code → Code → Bool :=
  fun a b => boolToDao (eval a b)

theorem hNegGlue (Code : Type u) (eval : Code → Code → DaoliKernelV2Export.Bool)
    (hNeg : WenEntry.hNeg Code eval) :
    DaoEntry.hNeg (sigmaEval Code eval hNeg) :=
  fun c =>
    DaoliKernelV2Export.Exists.rec
      (motive := fun _ => ∃ nc : Code, ∀ x : Code,
        boolToDao (eval nc x) = !(boolToDao (eval c x)))
      (fun nc hnc =>
        Exists.intro nc (fun x =>
          eqTrans (eqCongrArg boolToDao ((eqIff _ _).mp (hnc x)))
            (boolNegToDao (eval c x))))
      (hNeg c)

theorem conclusionGlue (Code : Type u) (eval : Code → Code → DaoliKernelV2Export.Bool)
    (hNeg : WenEntry.hNeg Code eval)
    (hDao : DaoEntry.conclusion (sigmaEval Code eval hNeg)) :
    WenEntry.conclusion Code eval :=
  (notIff _).mpr fun hEx =>
    hDao
      (DaoliKernelV2Export.Exists.rec
        (motive := fun _ => ∃ t : Code, ∀ x : Code,
          boolToDao (eval t x) = boolToDao (eval x x))
        (fun t ht =>
          Exists.intro t (fun x => eqCongrArg boolToDao ((eqIff _ _).mp (ht x))))
        hEx)

end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun Code eval hNeg =>
    conclusionGlue Code eval hNeg
      (@Dao.Core.Structure.SelfReferenceBoundary.noTotalSelfTruthPredicate
        (sigmaCode Code eval hNeg)
        (sigmaEval Code eval hNeg)
        (hNegGlue Code eval hNeg))

theorem daoFromWen : DaoStatement.{u} :=
  fun {Code} eval hNeg =>
    let wenEval : Code → Code → DaoliKernelV2Export.Bool := fun a b => boolFromDao (eval a b)
    let wenHNeg : WenEntry.hNeg Code wenEval :=
      fun c =>
        Exists.rec
          (motive := fun _ => DaoliKernelV2Export.Exists Code (fun nc =>
            ∀ x : Code, DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool
              (wenEval nc x) (DaoliKernelV2Export.bool_neg (wenEval c x))))
          (fun nc hnc =>
            DaoliKernelV2Export.Exists.intro Code _ nc
              (fun x => (eqIff _ _).mpr
                (eqTrans (eqCongrArg boolFromDao (hnc x)) (boolNegFromDao (eval c x)))))
          (hNeg c)
    let hWen := (notIff _).mp
      (DaoliKernelV2Export.canon_s_no_total_self_truth_predicate Code wenEval wenHNeg)
    fun hEx =>
      hWen
        (Exists.rec
          (motive := fun _ => DaoliKernelV2Export.Exists Code (fun t =>
            ∀ x : Code, DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool
              (wenEval t x) (wenEval x x)))
          (fun t ht =>
            DaoliKernelV2Export.Exists.intro Code _ t
              (fun x => (eqIff _ _).mpr (eqCongrArg boolFromDao (ht x))))
          hEx)

def spec : Guard.Spec where
  id := "canon_s_no_total_self_truth_predicate"
  wenZh := "全自真谓不可能"
  wenEn := "canon_s_no_total_self_truth_predicate"
  wenUnit := "DAO-CANON-STRUCTURE"
  wenFile := "wen/examples/general/canon/03_structure_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_s_no_total_self_truth_predicate
  daoThm := ``Dao.Core.Structure.SelfReferenceBoundary.noTotalSelfTruthPredicate
  daoFile := "formal/Dao/Core/Structure/SelfReferenceBoundary.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := dataBridges
  helpers := [``eqTrans, ``eqCongrArg, ``boolToDao, ``boolFromDao, ``boolNegToDao, ``boolNegFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "constructive Bool/bool_neg bijection transporting eval : Code → Code → Bool across identical diagonal obstruction (bidirectional)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Code" },
    { sort := "carrier", index := 1, name := "eval" },
    { sort := "premise", index := 2, name := "hNeg", entry := ``WenEntry.hNeg },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Code", glue := ``sigmaCode },
    { sort := "carrier", index := 1, name := "eval", glue := ``sigmaEval },
    { sort := "premise", index := 2, name := "hNeg", entry := ``DaoEntry.hNeg, glue := ``hNegGlue },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonStructure.NoTotalSelfTruthPredicateBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hNegGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end NoTotalSelfTruthPredicateBridge

end WenBridges.General.CanonStructure
