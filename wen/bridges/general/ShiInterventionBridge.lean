import WenBridges.General.Common
import Dao.Core.Structure.SurgicalIntervention

set_option genInjectivity false

/-!
# General Bridges: `shi_intervention.gwen` ↔ `Dao.Core.Structure.SurgicalIntervention`

Two strict zero-axiom (`#[]`), bidirectional bridges for the character 使 (`shi_do`), whose
meaning is `doStep`: replace one channel's mechanism, leave every other channel's as it was.

1. `承使当且仅当|shi_quotient_exists_iff` ↔ `surgicalQuotientExistsIff`
2. `自续未必承使|shi_passive_not_entails` ↔ `passiveClosedNotEntailsSurgicalQuotient`

The Wen rooster model is its own three-constructor / three-field datatype; the second bridge goes
through explicit bijections with `RoosterChan` and `Bool × Bool × Bool`. Mechanisms are functions,
so they are matched pointwise and no function extensionality is used.
-/

namespace WenBridges.General.ShiIntervention

universe u v w x z

/-! ## 1. `承使当且仅当|shi_quotient_exists_iff` ↔ `surgicalQuotientExistsIff` -/

namespace ShiQuotientExistsIffBridge

open WenCone.shi_quotient_exists_iff
open Dao.Core.Structure.SurgicalIntervention

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => ⟨andL h, andR h⟩, fun h => andIn h.1 h.2⟩
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop} (h : DaoliKernelV2Export.Exists α p)
    (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => exOut h fun x hx => ⟨x, hx⟩, fun ⟨x, hx⟩ => exIn x hx⟩
theorem notIn {p : Prop} (h : ¬ p) : DaoliKernelV2Export.Not p := fun hp => False.elim (h hp)
theorem notOut {p : Prop} (h : DaoliKernelV2Export.Not p) : ¬ p := fun hp =>
  DaoliKernelV2Export.False.rec (motive := fun _ => False) (h hp)
theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p := ⟨notOut, notIn⟩

def sysToDao {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : DaoliKernelV2Export.ShiSystem S Idx Val Mech) : ModularSystem S Idx Val Mech :=
  match M with
  | .mk _ _ _ _ c m s o oe on =>
    { channel := c, mech := m, stepOf := s, override := o,
      overrideEq := fun sys i m' => (eqIff _ _).mp (oe sys i m'),
      overrideNe := fun sys i m' j h => (eqIff _ _).mp
        (on sys i m' j (notIn fun e => h ((eqIff _ _).mp e))) }

def sysFromDao {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) : DaoliKernelV2Export.ShiSystem S Idx Val Mech :=
  .mk S Idx Val Mech M.channel M.mech M.stepOf M.override
    (fun sys i m => (eqIff _ _).mpr (M.overrideEq sys i m))
    (fun sys i m j h => (eqIff _ _).mpr
      (M.overrideNe sys i m j fun e => notOut h ((eqIff _ _).mpr e)))

theorem sysLeftInv {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : DaoliKernelV2Export.ShiSystem S Idx Val Mech) : sysFromDao (sysToDao M) = M :=
  match M with
  | .mk _ _ _ _ _ _ _ _ _ _ => Eq.refl _

theorem sysRightInv {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) : sysToDao (sysFromDao M) = M := Eq.refl _

/-- 使 is `doStep`, on the nose. -/
theorem shiIsDoStep {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (i : Idx) (m : Mech) (s : S) :
    DaoliKernelV2Export.shi_do S Idx Val Mech (sysFromDao M) sys i m s = doStep M sys i m s :=
  Eq.refl _

/-- 任 is `passiveStep`, on the nose. -/
theorem renIsPassiveStep {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (s : S) :
    DaoliKernelV2Export.shi_let S Idx Val Mech (sysFromDao M) sys s = passiveStep M sys s :=
  Eq.refl _

theorem isolatedIff {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    DaoliKernelV2Export.shi_isolated S Idx Val Mech (sysFromDao M) sys scope allow ↔
      ModularWriteIsolated M sys scope allow :=
  ⟨fun h => ⟨andL h, fun i m j s ha hn => (eqIff _ _).mp (andR h i m j s ha (notIn hn))⟩,
   fun h => andIn h.1 fun i m j s ha hn => (eqIff _ _).mpr (h.2 i m j s ha (notOut hn))⟩

theorem closedIff {S : Type u} {Q : Type v} {Idx : Type w} {Val : Idx → Type x} {Mech : Type z}
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) (allow : Idx → Mech → Prop) :
    DaoliKernelV2Export.shi_closed S Q Idx Val Mech q (sysFromDao M) sys allow ↔
      SurgicalFiberClosure q M sys allow :=
  ⟨fun h i m ha s t hq => (eqIff _ _).mp (h i m ha s t ((eqIff _ _).mpr hq)),
   fun h i m ha s t hq => (eqIff _ _).mpr (h i m ha s t ((eqIff _ _).mp hq))⟩

theorem quotientIff {S : Type u} {Q : Type v} {Idx : Type w} {Val : Idx → Type x} {Mech : Type z}
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    DaoliKernelV2Export.shi_quotient S Q Idx Val Mech q (sysFromDao M) sys scope allow ↔
      ModularSurgicalQuotient q M sys scope allow :=
  ⟨fun h => ⟨exOut (andL h) fun red hr => ⟨red, fun i m ha s => (eqIff _ _).mp (hr i m ha s)⟩,
     (isolatedIff M sys scope allow).mp (andR h)⟩,
   fun h => andIn
     (match h.1 with
      | ⟨red, hr⟩ => exIn red fun i m ha s => (eqIff _ _).mpr (hr i m ha s))
     ((isolatedIff M sys scope allow).mpr h.2)⟩

namespace WenEntry
def hBack.{u1, u2} {S : Type u1} {Q : Type u2} (win : S → Q) (sec : Q → S) : Prop :=
  ∀ k : Q, DaoliKernelV2Export.Eq.{u2 + 1} Q (win (sec k)) k
def conclusion.{u1, u2, u3, u4, u5} {S : Type u1} {Q : Type u2} {Idx : Type u3}
    {Val : Idx → Type u4} {Mech : Type u5} (win : S → Q)
    (M : DaoliKernelV2Export.ShiSystem.{u1, u3, u4, u5} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.shi_quotient S Q Idx Val Mech win M sys scope allow →
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.shi_closed S Q Idx Val Mech win M sys allow)
        (DaoliKernelV2Export.shi_isolated S Idx Val Mech M sys scope allow))
    (DaoliKernelV2Export.And
        (DaoliKernelV2Export.shi_closed S Q Idx Val Mech win M sys allow)
        (DaoliKernelV2Export.shi_isolated S Idx Val Mech M sys scope allow) →
      DaoliKernelV2Export.shi_quotient S Q Idx Val Mech win M sys scope allow)
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{u1, u2, u3, u4, u5} : Prop :=
  ∀ (S : Type u1) (Q : Type u2) (Idx : Type u3) (Val : Idx → Type u4) (Mech : Type u5)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u1, u3, u4, u5} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop),
    WenEntry.conclusion win M sys scope allow
theorem wenStatementIsExport : WenStatement.{u, v, w, x, z} :=
  @DaoliKernelV2Export.shi_quotient_exists_iff

namespace DaoEntry
def hBack {S : Type u} {Q : Type v} (q : S → Q) (sectionMap : Q → S) : Prop :=
  ∀ k, q (sectionMap k) = k
def conclusion {S : Type u} {Q : Type v} {Idx : Type w} {Val : Idx → Type x} {Mech : Type z}
    (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop) : Prop :=
  ModularSurgicalQuotient q M sys CausalScope I ↔
    SurgicalFiberClosure q M sys I ∧ ModularWriteIsolated M sys CausalScope I
end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Q : Type u2} {Idx : Type u3} {Val : Idx → Type u4} {Mech : Type u5}
    (q : S → Q) (sectionMap : Q → S) (hBack : DaoEntry.hBack q sectionMap)
    (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech)
    (CausalScope : Idx → Idx → Prop) (I : Idx → Mech → Prop),
    DaoEntry.conclusion q M sys CausalScope I
theorem daoStatementIsDao : DaoStatement.{u, v, w, x, z} :=
  @Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff

section Substitutions
set_option linter.unusedVariables false
def sigmaS (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Type u := S
def sigmaQ (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Type v := Q
def sigmaIdx (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Type w := Idx
def sigmaVal (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Idx → Type x := Val
def sigmaMech (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Type z := Mech
def sigmaq (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    S → Q := win
def sigmaSection (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Q → S := sec
def sigmaM (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    ModularSystem S Idx Val Mech := sysToDao M
def sigmaSys (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Idx → Mech := sys
def sigmaScope (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Idx → Idx → Prop := scope
def sigmaI (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    Idx → Mech → Prop := allow

theorem hBackGlue (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop) :
    DaoEntry.hBack (sigmaq S Q Idx Val Mech win sec hBack M sys scope allow)
      (sigmaSection S Q Idx Val Mech win sec hBack M sys scope allow) :=
  fun k => (eqIff _ _).mp (hBack k)

theorem conclusionGlue (S : Type u) (Q : Type v) (Idx : Type w) (Val : Idx → Type x) (Mech : Type z)
    (win : S → Q) (sec : Q → S) (hBack : WenEntry.hBack win sec)
    (M : DaoliKernelV2Export.ShiSystem.{u, w, x, z} S Idx Val Mech) (sys : Idx → Mech)
    (scope : Idx → Idx → Prop) (allow : Idx → Mech → Prop)
    (hDao : DaoEntry.conclusion (sigmaq S Q Idx Val Mech win sec hBack M sys scope allow)
      (sigmaM S Q Idx Val Mech win sec hBack M sys scope allow)
      (sigmaSys S Q Idx Val Mech win sec hBack M sys scope allow)
      (sigmaScope S Q Idx Val Mech win sec hBack M sys scope allow)
      (sigmaI S Q Idx Val Mech win sec hBack M sys scope allow)) :
    WenEntry.conclusion win M sys scope allow :=
  eqSubst (p := fun N => WenEntry.conclusion win N sys scope allow) (sysLeftInv M)
    (andIn
      (fun h =>
        let r := hDao.mp ((quotientIff win (sysToDao M) sys scope allow).mp h)
        andIn ((closedIff win (sysToDao M) sys allow).mpr r.1)
          ((isolatedIff (sysToDao M) sys scope allow).mpr r.2))
      (fun h => (quotientIff win (sysToDao M) sys scope allow).mpr
        (hDao.mpr ⟨(closedIff win (sysToDao M) sys allow).mp (andL h),
          (isolatedIff (sysToDao M) sys scope allow).mp (andR h)⟩)))
end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x, z} :=
  fun S Q Idx Val Mech win sec hBack M sys scope allow =>
    conclusionGlue S Q Idx Val Mech win sec hBack M sys scope allow
      (@Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff
        (sigmaS S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaQ S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaIdx S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaVal S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaMech S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaq S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaSection S Q Idx Val Mech win sec hBack M sys scope allow)
        (hBackGlue S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaM S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaSys S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaScope S Q Idx Val Mech win sec hBack M sys scope allow)
        (sigmaI S Q Idx Val Mech win sec hBack M sys scope allow))

theorem daoFromWen : DaoStatement.{u, v, w, x, z} :=
  fun {S Q Idx Val Mech} q sectionMap hBack M sys scope I =>
    let hW := DaoliKernelV2Export.shi_quotient_exists_iff S Q Idx Val Mech q sectionMap
      (fun k => (eqIff _ _).mpr (hBack k)) (sysFromDao M) sys scope I
    ⟨fun h =>
       let r := andL hW ((quotientIff q M sys scope I).mpr h)
       ⟨(closedIff q M sys I).mp (andL r), (isolatedIff M sys scope I).mp (andR r)⟩,
     fun h => (quotientIff q M sys scope I).mp
       (andR hW (andIn ((closedIff q M sys I).mpr h.1) ((isolatedIff M sys scope I).mpr h.2)))⟩

def spec : Guard.Spec where
  id := "shi_quotient_exists_iff"
  wenZh := "承使当且仅当"
  wenEn := "shi_quotient_exists_iff"
  wenUnit := "DAO-SHI-INTERVENTION"
  wenFile := "wen/examples/general/shi_intervention.gwen"
  wenThm := ``DaoliKernelV2Export.shi_quotient_exists_iff
  daoThm := ``Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff
  daoFile := "formal/Dao/Core/Structure/SurgicalIntervention.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.ShiSystem, ``ModularSystem, ``sysLeftInv),
    (``DaoliKernelV2Export.shi_do, ``doStep, ``shiIsDoStep),
    (``DaoliKernelV2Export.shi_let, ``passiveStep, ``renIsPassiveStep),
    (``DaoliKernelV2Export.shi_isolated, ``ModularWriteIsolated, ``isolatedIff),
    (``DaoliKernelV2Export.shi_closed, ``SurgicalFiberClosure, ``closedIff),
    (``DaoliKernelV2Export.shi_quotient, ``ModularSurgicalQuotient, ``quotientIff)]
  helpers := [``eqSubst, ``andIn, ``andL, ``andR, ``exOut, ``exIn, ``notIn, ``notOut,
    ``sysToDao, ``sysFromDao, ``sysRightInv]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "nothing: all five universes and every carrier are general on both sides; ShiSystem and ModularSystem are in bijection field by field"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "Idx" },
    { sort := "carrier", index := 3, name := "Val" },
    { sort := "carrier", index := 4, name := "Mech" },
    { sort := "carrier", index := 5, name := "win" },
    { sort := "carrier", index := 6, name := "sec" },
    { sort := "premise", index := 7, name := "hBack", entry := ``WenEntry.hBack },
    { sort := "carrier", index := 8, name := "M" },
    { sort := "carrier", index := 9, name := "sys" },
    { sort := "carrier", index := 10, name := "scope" },
    { sort := "carrier", index := 11, name := "allow" },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "Idx", glue := ``sigmaIdx },
    { sort := "carrier", index := 3, name := "Val", glue := ``sigmaVal },
    { sort := "carrier", index := 4, name := "Mech", glue := ``sigmaMech },
    { sort := "carrier", index := 5, name := "q", glue := ``sigmaq },
    { sort := "carrier", index := 6, name := "sectionMap", glue := ``sigmaSection },
    { sort := "premise", index := 7, name := "hBack", entry := ``DaoEntry.hBack, glue := ``hBackGlue },
    { sort := "carrier", index := 8, name := "M", glue := ``sigmaM },
    { sort := "carrier", index := 9, name := "sys", glue := ``sigmaSys },
    { sort := "carrier", index := 10, name := "CausalScope", glue := ``sigmaScope },
    { sort := "carrier", index := 11, name := "I", glue := ``sigmaI },
    { sort := "conclusion", index := 12, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShiIntervention.ShiQuotientExistsIffBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ShiQuotientExistsIffBridge

/-! ## 2. `自续未必承使|shi_passive_not_entails` ↔ `passiveClosedNotEntailsSurgicalQuotient` -/

namespace ShiPassiveNotEntailsBridge

open WenCone.shi_passive_not_entails
open Dao.Core.Kernel.Observation
open Dao.Core.Structure.SurgicalIntervention

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => ⟨andL h, andR h⟩, fun h => andIn h.1 h.2⟩
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop} (h : DaoliKernelV2Export.Exists α p)
    (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => exOut h fun x hx => ⟨x, hx⟩, fun ⟨x, hx⟩ => exIn x hx⟩
theorem notIn {p : Prop} (h : ¬ p) : DaoliKernelV2Export.Not p := fun hp => False.elim (h hp)
theorem notOut {p : Prop} (h : DaoliKernelV2Export.Not p) : ¬ p := fun hp =>
  DaoliKernelV2Export.False.rec (motive := fun _ => False) (h hp)
theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p := ⟨notOut, notIn⟩

/-! ### Two predicates bridged in general, before the rooster model -/

def sysFromDao {S : Type u} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z}
    (M : ModularSystem S Idx Val Mech) : DaoliKernelV2Export.ShiSystem S Idx Val Mech :=
  .mk S Idx Val Mech M.channel M.mech M.stepOf M.override
    (fun sys i m => (eqIff _ _).mpr (M.overrideEq sys i m))
    (fun sys i m j h => (eqIff _ _).mpr
      (M.overrideNe sys i m j fun e => notOut h ((eqIff _ _).mpr e)))

/-- 任后同窗 is `PassiveClosed` of the passive step, for every system and window. -/
theorem letClosedGeneralIff {S : Type u} {Q : Type v} {Idx : Type w} {Val : Idx → Type x}
    {Mech : Type z} (q : S → Q) (M : ModularSystem S Idx Val Mech) (sys : Idx → Mech) :
    DaoliKernelV2Export.shi_let_closed S Q Idx Val Mech q (sysFromDao M) sys ↔
      PassiveClosed q (passiveStep M sys) :=
  ⟨fun h _ _ _ hy hz =>
     match hy, hz with
     | ⟨s, _, hs, hs', hy'⟩, ⟨t, _, ht, ht', hz'⟩ =>
       eqTrans (eqSymm hy') (eqTrans (eqCongrArg q hs')
         (eqTrans ((eqIff _ _).mp (h s t ((eqIff _ _).mpr (eqTrans hs (eqSymm ht)))))
           (eqTrans (eqCongrArg q (eqSymm ht')) hz'))),
   fun h s t hq => (eqIff _ _).mpr
     (h (q s) _ _ ⟨s, passiveStep M sys s, Eq.refl _, Eq.refl _, Eq.refl _⟩
       ⟨t, passiveStep M sys t, eqSymm ((eqIff _ _).mp hq), Eq.refl _, Eq.refl _⟩)⟩

/-- 裂蕴, imported from the Wen library, is `FiberSplit`, for every window and property. -/
theorem splitGeneralIff {S : Type u} {Q : Type v} (q : S → Q) (P : S → Prop) :
    DaoliKernelV2Export.FiberSplit S Q q P ↔ FiberSplit q P :=
  ⟨fun h => exOut h fun a ha => exOut ha fun b hb =>
     ⟨a, b, (eqIff _ _).mp (andL hb), andL (andR hb), notOut (andR (andR hb))⟩,
   fun ⟨a, b, hq, ha, hb⟩ =>
     exIn a (exIn b (andIn ((eqIff _ _).mpr hq) (andIn ha (notIn hb))))⟩

abbrev WBool := DaoliKernelV2Export.Bool
abbrev WChan := DaoliKernelV2Export.ShiChan
abbrev WScene := DaoliKernelV2Export.ShiScene
abbrev DScene := Bool × Bool × Bool

/-! ### Bijections: truth values, channels, scenes -/

def bTo : WBool → Bool
  | .true => true
  | .false => false
def bFrom : Bool → WBool
  | true => .true
  | false => .false
theorem bLeftInv : ∀ b, bFrom (bTo b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _
theorem bRightInv : ∀ b, bTo (bFrom b) = b
  | true => Eq.refl _
  | false => Eq.refl _
theorem bToInj {a b : WBool} (h : bTo a = bTo b) : a = b :=
  eqTrans (eqSymm (bLeftInv a)) (eqTrans (eqCongrArg bFrom h) (bLeftInv b))
theorem bFromInj {a b : Bool} (h : bFrom a = bFrom b) : a = b :=
  eqTrans (eqSymm (bRightInv a)) (eqTrans (eqCongrArg bTo h) (bRightInv b))

def cTo : WChan → RoosterChan
  | .dawn => .Z
  | .rooster => .X
  | .day => .Y
def cFrom : RoosterChan → WChan
  | .Z => .dawn
  | .X => .rooster
  | .Y => .day
theorem cLeftInv : ∀ c, cFrom (cTo c) = c
  | .dawn => Eq.refl _
  | .rooster => Eq.refl _
  | .day => Eq.refl _
theorem cRightInv : ∀ c, cTo (cFrom c) = c
  | .Z => Eq.refl _
  | .X => Eq.refl _
  | .Y => Eq.refl _

def sTo : WScene → DScene
  | .mk z x y => (bTo z, bTo x, bTo y)
def sFrom : DScene → WScene
  | (z, x, y) => .mk (bFrom z) (bFrom x) (bFrom y)
theorem sLeftInv : ∀ s, sFrom (sTo s) = s
  | .mk z x y =>
    eqTrans (eqCongrArg (fun a => DaoliKernelV2Export.ShiScene.mk a (bFrom (bTo x)) (bFrom (bTo y))) (bLeftInv z))
      (eqCongr2 (DaoliKernelV2Export.ShiScene.mk z) (bLeftInv x) (bLeftInv y))
theorem sRightInv : ∀ s, sTo (sFrom s) = s
  | (z, x, y) =>
    eqTrans (eqCongrArg (fun a => (a, bTo (bFrom x), bTo (bFrom y))) (bRightInv z))
      (eqCongr2 (fun b c => (z, b, c)) (bRightInv x) (bRightInv y))

def mTo (m : WScene → WBool) : DScene → Bool := fun s => bTo (m (sFrom s))
def mFrom (m : DScene → Bool) : WScene → WBool := fun s => bFrom (m (sTo s))

/-! ### The two models step alike -/

noncomputable def wDo (i : WChan) (m : WScene → WBool) (s : WScene) : WScene :=
  DaoliKernelV2Export.shi_do WScene WChan (fun _ => WBool) (WScene → WBool)
    DaoliKernelV2Export.shi_dawn_system DaoliKernelV2Export.shi_follow_dawn i m s
noncomputable def wLet (s : WScene) : WScene :=
  DaoliKernelV2Export.shi_let WScene WChan (fun _ => WBool) (WScene → WBool)
    DaoliKernelV2Export.shi_dawn_system DaoliKernelV2Export.shi_follow_dawn s
def dDo (i : RoosterChan) (m : DScene → Bool) (s : DScene) : DScene :=
  doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech i m s
def dLet (s : DScene) : DScene :=
  passiveStep ConfoundedRoosterModel ConfoundedRoosterModel.mech s

theorem windowTo : ∀ s, bTo (DaoliKernelV2Export.shi_window s) = roosterWindow (sTo s)
  | .mk _ .true .true => Eq.refl _
  | .mk _ .true .false => Eq.refl _
  | .mk _ .false .true => Eq.refl _
  | .mk _ .false .false => Eq.refl _
theorem windowFrom (s : DScene) :
    DaoliKernelV2Export.shi_window (sFrom s) = bFrom (roosterWindow s) :=
  bToInj (eqTrans (windowTo (sFrom s))
    (eqTrans (eqCongrArg roosterWindow (sRightInv s)) (eqSymm (bRightInv _))))

theorem letTo : ∀ s, sTo (wLet s) = dLet (sTo s)
  | .mk _ _ _ => Eq.refl _
theorem letFrom : ∀ s, sFrom (dLet s) = wLet (sFrom s)
  | (_, _, _) => Eq.refl _

theorem doTo (i : WChan) (m : WScene → WBool) (s : WScene) :
    sTo (wDo i m s) = dDo (cTo i) (mTo m) (sTo s) :=
  have key : bTo (m s) = mTo m (sTo s) := eqCongrArg (fun t => bTo (m t)) (eqSymm (sLeftInv s))
  match i, s, key with
  | .dawn, .mk z _ _, k => eqCongrArg (fun b => (b, bTo z, bTo z)) k
  | .rooster, .mk z _ _, k => eqCongrArg (fun b => (bTo z, b, bTo z)) k
  | .day, .mk z _ _, k => eqCongrArg (fun b => (bTo z, bTo z, b)) k
theorem doFrom (i : RoosterChan) (m : DScene → Bool) (s : DScene) :
    sFrom (dDo i m s) = wDo (cFrom i) (mFrom m) (sFrom s) :=
  have key : bFrom (m s) = mFrom m (sFrom s) := eqCongrArg (fun t => bFrom (m t)) (eqSymm (sRightInv s))
  match i, s, key with
  | .Z, (z, _, _), k => eqCongrArg (fun b => DaoliKernelV2Export.ShiScene.mk b (bFrom z) (bFrom z)) k
  | .X, (z, _, _), k => eqCongrArg (fun b => DaoliKernelV2Export.ShiScene.mk (bFrom z) b (bFrom z)) k
  | .Y, (z, _, _), k => eqCongrArg (fun b => DaoliKernelV2Export.ShiScene.mk (bFrom z) (bFrom z) b) k

theorem readTo : ∀ (i : WChan) (s : WScene),
    bTo (DaoliKernelV2Export.shi_scene_read i s) = ConfoundedRoosterModel.channel (cTo i) (sTo s)
  | .dawn, .mk _ _ _ => Eq.refl _
  | .rooster, .mk _ _ _ => Eq.refl _
  | .day, .mk _ _ _ => Eq.refl _
theorem readFrom : ∀ (i : RoosterChan) (s : DScene),
    DaoliKernelV2Export.shi_scene_read (cFrom i) (sFrom s) = bFrom (ConfoundedRoosterModel.channel i s)
  | .Z, (_, _, _) => Eq.refl _
  | .X, (_, _, _) => Eq.refl _
  | .Y, (_, _, _) => Eq.refl _

theorem windowDoTo (i : WChan) (m : WScene → WBool) (s : WScene) :
    bTo (DaoliKernelV2Export.shi_window (wDo i m s)) = roosterWindow (dDo (cTo i) (mTo m) (sTo s)) :=
  eqTrans (windowTo _) (eqCongrArg roosterWindow (doTo i m s))
theorem windowDoFrom (i : RoosterChan) (m : DScene → Bool) (s : DScene) :
    DaoliKernelV2Export.shi_window (wDo (cFrom i) (mFrom m) (sFrom s)) = bFrom (roosterWindow (dDo i m s)) :=
  eqTrans (eqCongrArg DaoliKernelV2Export.shi_window (eqSymm (doFrom i m s))) (windowFrom _)

theorem allowTo {i : WChan} {m : WScene → WBool} (h : DaoliKernelV2Export.shi_allow_crow i m) :
    roosterDoCrow (cTo i) (mTo m) :=
  ⟨eqCongrArg cTo ((eqIff _ _).mp (andL h)),
   fun s => eqCongrArg bTo ((eqIff _ _).mp (andR h (sFrom s)))⟩
theorem allowFrom {i : RoosterChan} {m : DScene → Bool} (h : roosterDoCrow i m) :
    DaoliKernelV2Export.shi_allow_crow (cFrom i) (mFrom m) :=
  andIn ((eqIff _ _).mpr (eqCongrArg cFrom h.1))
    (fun s => (eqIff _ _).mpr (eqCongrArg bFrom (h.2 (sTo s))))

/-! ### The five conjuncts, one equivalence each -/

abbrev WLetClosed : Prop :=
  DaoliKernelV2Export.shi_let_closed WScene WBool WChan (fun _ => WBool) (WScene → WBool)
    DaoliKernelV2Export.shi_window DaoliKernelV2Export.shi_dawn_system DaoliKernelV2Export.shi_follow_dawn
abbrev WIsolated : Prop :=
  DaoliKernelV2Export.shi_isolated WScene WChan (fun _ => WBool) (WScene → WBool)
    DaoliKernelV2Export.shi_dawn_system DaoliKernelV2Export.shi_follow_dawn
    DaoliKernelV2Export.shi_self_scope DaoliKernelV2Export.shi_allow_crow
abbrev WSplit : Prop :=
  DaoliKernelV2Export.FiberSplit WScene WBool DaoliKernelV2Export.shi_window
    (fun s => DaoliKernelV2Export.Eq WBool
      (DaoliKernelV2Export.shi_window
        (DaoliKernelV2Export.shi_do WScene WChan (fun _ => WBool) (WScene → WBool)
          DaoliKernelV2Export.shi_dawn_system DaoliKernelV2Export.shi_follow_dawn
          .rooster DaoliKernelV2Export.shi_crow s)) .true)
abbrev WClosed : Prop :=
  DaoliKernelV2Export.shi_closed WScene WBool WChan (fun _ => WBool) (WScene → WBool)
    DaoliKernelV2Export.shi_window DaoliKernelV2Export.shi_dawn_system
    DaoliKernelV2Export.shi_follow_dawn DaoliKernelV2Export.shi_allow_crow
abbrev WQuotient : Prop :=
  DaoliKernelV2Export.shi_quotient WScene WBool WChan (fun _ => WBool) (WScene → WBool)
    DaoliKernelV2Export.shi_window DaoliKernelV2Export.shi_dawn_system
    DaoliKernelV2Export.shi_follow_dawn DaoliKernelV2Export.shi_self_scope
    DaoliKernelV2Export.shi_allow_crow

abbrev DLetClosed : Prop :=
  PassiveClosed roosterWindow (passiveStep ConfoundedRoosterModel ConfoundedRoosterModel.mech)
abbrev DIsolated : Prop :=
  ModularWriteIsolated ConfoundedRoosterModel ConfoundedRoosterModel.mech roosterScope roosterDoCrow
abbrev DSplit : Prop :=
  FiberSplit roosterWindow
    (fun s => roosterWindow (doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X
      (fun _ => true) s) = true)
abbrev DClosed : Prop :=
  SurgicalFiberClosure roosterWindow ConfoundedRoosterModel ConfoundedRoosterModel.mech roosterDoCrow
abbrev DQuotient : Prop :=
  ModularSurgicalQuotient roosterWindow ConfoundedRoosterModel ConfoundedRoosterModel.mech
    roosterScope roosterDoCrow

theorem windowEqTo {s t : WScene}
    (h : DaoliKernelV2Export.shi_window s = DaoliKernelV2Export.shi_window t) :
    roosterWindow (sTo s) = roosterWindow (sTo t) :=
  eqTrans (eqSymm (windowTo s)) (eqTrans (eqCongrArg bTo h) (windowTo t))
theorem windowEqFrom {s t : DScene} (h : roosterWindow s = roosterWindow t) :
    DaoliKernelV2Export.shi_window (sFrom s) = DaoliKernelV2Export.shi_window (sFrom t) :=
  eqTrans (windowFrom s) (eqTrans (eqCongrArg bFrom h) (eqSymm (windowFrom t)))

theorem letClosedIff : WLetClosed ↔ DLetClosed :=
  ⟨fun h _ _ _ hy hz =>
     match hy, hz with
     | ⟨s, _, hs, hs', hy'⟩, ⟨t, _, ht, ht', hz'⟩ =>
       have hw := (eqIff _ _).mp (h (sFrom s) (sFrom t)
         ((eqIff _ _).mpr (windowEqFrom (eqTrans hs (eqSymm ht)))))
       have hd : roosterWindow (dLet s) = roosterWindow (dLet t) :=
         bFromInj (eqTrans (eqSymm (windowFrom (dLet s)))
           (eqTrans (eqCongrArg DaoliKernelV2Export.shi_window (letFrom s))
             (eqTrans hw (eqTrans (eqCongrArg DaoliKernelV2Export.shi_window (eqSymm (letFrom t)))
               (windowFrom (dLet t))))))
       eqTrans (eqSymm hy') (eqTrans (eqCongrArg roosterWindow hs')
         (eqTrans hd (eqTrans (eqCongrArg roosterWindow (eqSymm ht')) hz'))),
   fun h s t hq =>
     have hd : roosterWindow (dLet (sTo s)) = roosterWindow (dLet (sTo t)) :=
       h (roosterWindow (sTo s)) _ _ ⟨sTo s, dLet (sTo s), Eq.refl _, Eq.refl _, Eq.refl _⟩
         ⟨sTo t, dLet (sTo t), eqSymm (windowEqTo ((eqIff _ _).mp hq)), Eq.refl _, Eq.refl _⟩
     (eqIff _ _).mpr (bToInj (eqTrans (windowTo (wLet s))
       (eqTrans (eqCongrArg roosterWindow (letTo s))
         (eqTrans hd (eqTrans (eqCongrArg roosterWindow (eqSymm (letTo t)))
           (eqSymm (windowTo (wLet t)))))))) ⟩

theorem isolatedIff : WIsolated ↔ DIsolated :=
  ⟨fun h => ⟨fun _ => Eq.refl _, fun i m j s ha hn =>
     have hw := (eqIff _ _).mp (andR h (cFrom i) (mFrom m) (cFrom j) (sFrom s) (allowFrom ha)
       (notIn fun e => hn (eqTrans (eqSymm (cRightInv i))
         (eqTrans (eqCongrArg cTo ((eqIff _ _).mp e)) (cRightInv j)))))
     bFromInj (eqTrans (eqSymm (readFrom j (dDo i m s)))
       (eqTrans (eqCongrArg (DaoliKernelV2Export.shi_scene_read (cFrom j)) (doFrom i m s))
         (eqTrans hw (eqTrans
           (eqCongrArg (DaoliKernelV2Export.shi_scene_read (cFrom j)) (eqSymm (letFrom s)))
           (readFrom j (dLet s))))))⟩,
   fun h => andIn (fun _ => (eqIff _ _).mpr (Eq.refl _)) fun i m j s ha hn =>
     have hd := h.2 (cTo i) (mTo m) (cTo j) (sTo s) (allowTo ha)
       (fun e => notOut hn ((eqIff _ _).mpr (eqTrans (eqSymm (cLeftInv i))
         (eqTrans (eqCongrArg cFrom e) (cLeftInv j)))))
     (eqIff _ _).mpr (bToInj (eqTrans (readTo j (wDo i m s))
       (eqTrans (eqCongrArg (ConfoundedRoosterModel.channel (cTo j)) (doTo i m s))
         (eqTrans hd (eqTrans
           (eqCongrArg (ConfoundedRoosterModel.channel (cTo j)) (eqSymm (letTo s)))
           (eqSymm (readTo j (wLet s))))))))⟩

theorem crowIff (s : WScene) :
    DaoliKernelV2Export.shi_window (wDo .rooster DaoliKernelV2Export.shi_crow s) = .true ↔
      roosterWindow (dDo .X (fun _ => true) (sTo s)) = true :=
  ⟨fun h => eqTrans (eqSymm (windowDoTo .rooster DaoliKernelV2Export.shi_crow s)) (eqCongrArg bTo h),
   fun h => bToInj (eqTrans (windowDoTo .rooster DaoliKernelV2Export.shi_crow s) h)⟩

theorem splitIff : WSplit ↔ DSplit :=
  ⟨fun h => exOut h fun a ha => exOut ha fun b hb =>
     ⟨sTo a, sTo b, windowEqTo ((eqIff _ _).mp (andL hb)),
      (crowIff a).mp ((eqIff _ _).mp (andL (andR hb))),
      fun hd => notOut (andR (andR hb)) ((eqIff _ _).mpr ((crowIff b).mpr hd))⟩,
   fun ⟨a, b, hq, ha, hb⟩ =>
     exIn (sFrom a) (exIn (sFrom b) (andIn ((eqIff _ _).mpr (windowEqFrom hq)) (andIn
       ((eqIff _ _).mpr ((crowIff (sFrom a)).mpr
         (eqSubst (p := fun t => roosterWindow (dDo .X (fun _ => true) t) = true)
           (eqSymm (sRightInv a)) ha)))
       (notIn fun hw => hb
         (eqSubst (p := fun t => roosterWindow (dDo .X (fun _ => true) t) = true)
           (sRightInv b) ((crowIff (sFrom b)).mp ((eqIff _ _).mp hw)))))))⟩

theorem closedIff : WClosed ↔ DClosed :=
  ⟨fun h i m ha s t hq =>
     have hw := (eqIff _ _).mp (h (cFrom i) (mFrom m) (allowFrom ha) (sFrom s) (sFrom t)
       ((eqIff _ _).mpr (windowEqFrom hq)))
     bFromInj (eqTrans (eqSymm (windowDoFrom i m s)) (eqTrans hw (windowDoFrom i m t))),
   fun h i m ha s t hq =>
     have hd := h (cTo i) (mTo m) (allowTo ha) (sTo s) (sTo t) (windowEqTo ((eqIff _ _).mp hq))
     (eqIff _ _).mpr (bToInj (eqTrans (windowDoTo i m s) (eqTrans hd (eqSymm (windowDoTo i m t)))))⟩

theorem quotientIff : WQuotient ↔ DQuotient :=
  ⟨fun h => ⟨exOut (andL h) fun red hr =>
       ⟨fun k i m => bTo (red (bFrom k) (cFrom i) (mFrom m)), fun i m ha s =>
         eqTrans (eqSymm (bRightInv _)) (eqCongrArg bTo
           (eqTrans (eqSymm (windowDoFrom i m s))
             (eqTrans ((eqIff _ _).mp (hr (cFrom i) (mFrom m) (allowFrom ha) (sFrom s)))
               (eqCongrArg (fun k => red k (cFrom i) (mFrom m)) (windowFrom s)))))⟩,
     isolatedIff.mp (andR h)⟩,
   fun ⟨⟨red, hr⟩, hIso⟩ => andIn
     (exIn (fun k i m => bFrom (red (bTo k) (cTo i) (mTo m))) fun i m ha s =>
       (eqIff _ _).mpr (eqTrans (eqSymm (bLeftInv _)) (eqCongrArg bFrom
         (eqTrans (windowDoTo i m s) (eqTrans (hr (cTo i) (mTo m) (allowTo ha) (sTo s))
           (eqCongrArg (fun k => red k (cTo i) (mTo m)) (eqSymm (windowTo s))))))))
     (isolatedIff.mpr hIso)⟩

namespace WenEntry
def conclusion : Prop :=
  DaoliKernelV2Export.And WLetClosed (DaoliKernelV2Export.And WIsolated
    (DaoliKernelV2Export.And WSplit (DaoliKernelV2Export.And
      (DaoliKernelV2Export.Not WClosed) (DaoliKernelV2Export.Not WQuotient))))
end WenEntry
def WenStatement : Prop := WenEntry.conclusion
theorem wenStatementIsExport : WenStatement := @DaoliKernelV2Export.shi_passive_not_entails

namespace DaoEntry
def conclusion : Prop := DLetClosed ∧ DIsolated ∧ DSplit ∧ ¬ DClosed ∧ ¬ DQuotient
end DaoEntry
def DaoStatement : Prop := DaoEntry.conclusion
theorem daoStatementIsDao : DaoStatement :=
  @Dao.Core.Structure.SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient

theorem conclusionGlue (hDao : DaoEntry.conclusion) : WenEntry.conclusion :=
  andIn (letClosedIff.mpr hDao.1) (andIn (isolatedIff.mpr hDao.2.1)
    (andIn (splitIff.mpr hDao.2.2.1) (andIn
      (notIn fun h => hDao.2.2.2.1 (closedIff.mp h))
      (notIn fun h => hDao.2.2.2.2 (quotientIff.mp h)))))

theorem wenFromDao : WenStatement :=
  conclusionGlue Dao.Core.Structure.SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient

theorem daoFromWen : DaoStatement :=
  let hW := DaoliKernelV2Export.shi_passive_not_entails
  ⟨letClosedIff.mp (andL hW), isolatedIff.mp (andL (andR hW)),
   splitIff.mp (andL (andR (andR hW))),
   fun h => notOut (andL (andR (andR (andR hW)))) (closedIff.mpr h),
   fun h => notOut (andR (andR (andR (andR hW)))) (quotientIff.mpr h)⟩

def spec : Guard.Spec where
  id := "shi_passive_not_entails"
  wenZh := "自续未必承使"
  wenEn := "shi_passive_not_entails"
  wenUnit := "DAO-SHI-INTERVENTION"
  wenFile := "wen/examples/general/shi_intervention.gwen"
  wenThm := ``DaoliKernelV2Export.shi_passive_not_entails
  daoThm := ``Dao.Core.Structure.SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient
  daoFile := "formal/Dao/Core/Structure/SurgicalIntervention.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Bool, ``Bool, ``bLeftInv),
    (``DaoliKernelV2Export.ShiChan, ``RoosterChan, ``cLeftInv),
    (``DaoliKernelV2Export.ShiScene, ``Prod, ``sLeftInv),
    (``DaoliKernelV2Export.shi_window, ``roosterWindow, ``windowTo),
    (``DaoliKernelV2Export.shi_do, ``doStep, ``doTo),
    (``DaoliKernelV2Export.shi_let, ``passiveStep, ``letTo),
    (``DaoliKernelV2Export.shi_let_closed, ``PassiveClosed, ``letClosedGeneralIff),
    (``DaoliKernelV2Export.shi_isolated, ``ModularWriteIsolated, ``isolatedIff),
    (``DaoliKernelV2Export.FiberSplit, ``FiberSplit, ``splitGeneralIff),
    (``DaoliKernelV2Export.shi_closed, ``SurgicalFiberClosure, ``closedIff),
    (``DaoliKernelV2Export.shi_quotient, ``ModularSurgicalQuotient, ``quotientIff)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst, ``andIn, ``andL, ``andR,
    ``exOut, ``exIn, ``notIn, ``notOut, ``bRightInv, ``bToInj, ``bFromInj, ``cRightInv, ``sRightInv,
    ``windowFrom, ``letFrom, ``doFrom, ``readTo, ``readFrom, ``windowDoTo, ``windowDoFrom,
    ``allowTo, ``allowFrom, ``windowEqTo, ``windowEqFrom, ``crowIff, ``letClosedIff, ``splitIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "nothing: a closed statement about the same three-channel rooster model; scenes and channels go through explicit bijections, mechanisms are matched pointwise. shi_let_closed states PassiveClosed as equal windows stepping to equal windows; letClosedGeneralIff proves the two equivalent for every system and window. At this model only (general in the shi_quotient_exists_iff bridge): shi_do, shi_let, shi_isolated, shi_closed, shi_quotient"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShiIntervention.ShiPassiveNotEntailsBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end ShiPassiveNotEntailsBridge

end WenBridges.General.ShiIntervention
