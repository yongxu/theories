import WenBridges.Common
import Dao.Core.Kernel.Boundaries

/-!
参无关蕴判 and `Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal`. Parameter independence and the
holding witness have identical proof types after unfolding.
-/

namespace WenBridges.ParamIndepEntailsIffUniversal

open WenBridges
open Dao.Core.Kernel.Boundaries

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.param_indep_entails_iff_universal.DaoliKernelV2Export renaming
  And → WAnd, ParamIndep → WParamIndep

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

theorem biIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd (a → b) (b → a) ↔ (c ↔ d) :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ↔ d)
    (fun f g => ⟨fun x => bd.mp (f (ac.mpr x)), fun y => ac.mp (g (bd.mpr y))⟩) h,
   fun h => WAnd.intro _ _ (fun x => bd.mpr (h.mp (ac.mp x))) (fun y => ac.mpr (h.mpr (bd.mp y)))⟩

namespace WenEntry

def ind (D : Type u) (V : Type v) (law : D → V → Prop) : Prop :=
  WParamIndep D V law

def holds (D : Type u) (V : Type v) (law : D → V → Prop) (d : D) (v1 : V) : Prop :=
  law d v1

def conclusion (D : Type u) (V : Type v) (law : D → V → Prop) (Target : V → Prop) : Prop :=
  (∀ x y, law x y → Target y) ⇔ᵂ
    (∀ y, Target y)

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (D : Type i) (V : Type j) (law : D → V → Prop) (ind : WenEntry.ind D V law) (Target : V → Prop)
    (d : D) (v1 : V) (holds : WenEntry.holds D V law d v1),
    WenEntry.conclusion D V law Target

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.param_indep_entails_iff_universal.DaoliKernelV2Export.param_indep_entails_iff_universal

namespace DaoEntry

def ind (D : Type u) (V : Type v) (law : D → V → Prop) : Prop :=
  ParamIndep law

def holds (D : Type u) (V : Type v) (law : D → V → Prop) (d : D) (v : V) : Prop :=
  law d v

def conclusion (D : Type u) (V : Type v) (law : D → V → Prop) (Target : V → Prop) : Prop :=
  (∀ x y, law x y → Target y) ↔ ∀ y, Target y

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (D : Type i) (V : Type j) (law : D → V → Prop) (ind : DaoEntry.ind D V law) (Target : V → Prop)
    (d : D) (v : V) (holds : DaoEntry.holds D V law d v),
    DaoEntry.conclusion D V law Target

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal

theorem indIff (D : Type u) (V : Type v) (law : D → V → Prop) :
    WenEntry.ind D V law ↔ DaoEntry.ind D V law :=
  iffRefl _

theorem holdsIff (D : Type u) (V : Type v) (law : D → V → Prop) (d : D) (v1 : V) :
    WenEntry.holds D V law d v1 ↔ DaoEntry.holds D V law d v1 :=
  iffRefl _

theorem conclusionIff (D : Type u) (V : Type v) (law : D → V → Prop) (Target : V → Prop) :
    WenEntry.conclusion D V law Target ↔ DaoEntry.conclusion D V law Target :=
  biIff (iffRefl _) (iffRefl _)

theorem daoFromWen : DaoStatement.{u, v} :=
  fun D V law ind Target d v1 holds => (conclusionIff D V law Target).mp
    (@WenCone.param_indep_entails_iff_universal.DaoliKernelV2Export.param_indep_entails_iff_universal D V law ((indIff D V law).mpr ind) Target d v1 ((holdsIff D V law d v1).mpr holds))

theorem wenFromDao : WenStatement.{u, v} :=
  fun D V law ind Target d v1 holds => (conclusionIff D V law Target).mpr
    (@Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal D V law ((indIff D V law).mp ind) Target d v1 ((holdsIff D V law d v1).mp holds))

open WenBridges.Guard in
def spec : Spec where
  id := "param_indep_entails_iff_universal"
  wenZh := "参无关蕴判"
  wenEn := "param_indep_entails_iff_universal"
  wenUnit := "C2-FIREWALL"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenThm := ``WenCone.param_indep_entails_iff_universal.DaoliKernelV2Export.param_indep_entails_iff_universal
  daoThm := ``Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "D", daoIndex := 0, daoName := "D" },
    { sort := "carrier", wenIndex := 1, wenName := "V", daoIndex := 1, daoName := "V" },
    { sort := "carrier", wenIndex := 2, wenName := "law", daoIndex := 2, daoName := "law" },
    { sort := "premise", wenIndex := 3, wenName := "ind", daoIndex := 3, daoName := "ind",
      wenEntry := ``WenEntry.ind, daoEntry := ``DaoEntry.ind, equiv := ``indIff },
    { sort := "carrier", wenIndex := 4, wenName := "Target", daoIndex := 4, daoName := "Target" },
    { sort := "carrier", wenIndex := 5, wenName := "d", daoIndex := 5, daoName := "d" },
    { sort := "carrier", wenIndex := 6, wenName := "v1", daoIndex := 6, daoName := "v" },
    { sort := "premise", wenIndex := 7, wenName := "holds", daoIndex := 7, daoName := "holds",
      wenEntry := ``WenEntry.holds, daoEntry := ``DaoEntry.holds, equiv := ``holdsIff },
    { sort := "conclusion", wenIndex := 8, wenName := "conclusion", daoIndex := 8, daoName := "conclusion",
      wenEntry := ``WenEntry.conclusion, daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WAnd, ``Iff, ``biIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ParamIndepEntailsIffUniversal

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end

end WenBridges.ParamIndepEntailsIffUniversal
