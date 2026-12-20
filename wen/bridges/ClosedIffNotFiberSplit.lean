import WenBridges.Common
import Dao.Core.Kernel.Observation

/-!
闭即不裂 and `Dao.Core.Kernel.Observation.closedIffNotFiberSplit`. The Dao decision procedure is obtained
by eliminating each Wen decision, including its negative witness.
-/

namespace WenBridges.ClosedIffNotFiberSplit

open WenBridges Dao.Core.Kernel.Observation

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.closed_iff_not_fiber_split.DaoliKernelV2Export renaming
  And → WAnd, Closed → WClosed, Decidable → WDecidable,
  Eq → WEq, Exists → WExists, False → WFalse,
  FiberSplit → WFiberSplit, Not → WNot, and_left → WAndLeft,
  and_right → WAndRight

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

theorem falseIff : WFalse ↔ False :=
  ⟨fun h => WFalse.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => WFalse) h⟩

private theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

private theorem pairIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd a b ↔ c ∧ d :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ∧ d) (fun x y => ⟨ac.mp x, bd.mp y⟩) h,
   fun h => WAnd.intro _ _ (ac.mpr h.1) (bd.mpr h.2)⟩

private def decision {p : Prop} (d : WDecidable p) : Decidable p :=
  WDecidable.rec (motive := fun _ => Decidable p)
    (fun no => isFalse (fun hp => falseIff.mp (no hp))) (fun yes => isTrue yes) d

namespace WenEntry

def conclusion (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop) : Prop :=
  (WClosed S1 (fun x y => WEq S2 (proj x) (proj y)) P) ⇔ᵂ
    (WNot (WFiberSplit S1 S2 proj P))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (S1 : Type i) (S2 : Type j) (proj : S1 → S2) (P : S1 → Prop) (decP : ∀ s, WDecidable (P s)),
    WenEntry.conclusion S1 S2 proj P

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.closed_iff_not_fiber_split.DaoliKernelV2Export.closed_iff_not_fiber_split

namespace DaoEntry

def conclusion (S₁ : Type u) (S₂ : Type v) (proj : S₁ → S₂) (P : S₁ → Prop) : Prop :=
  Closed (fun x y => proj x = proj y) P ↔ ¬ FiberSplit proj P

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (S₁ : Type i) (S₂ : Type j) (proj : S₁ → S₂) (P : S₁ → Prop) (decP : ∀ s, Decidable (P s)),
    DaoEntry.conclusion S₁ S₂ proj P

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Observation.closedIffNotFiberSplit

/-! The substitutions and glue take the full Wen telescope. -/

def σS₁ (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop) (decP : ∀ s, WDecidable (P s)) : Type u := S1

def σS₂ (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop) (decP : ∀ s, WDecidable (P s)) : Type v := S2

def σproj (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop)
    (decP : ∀ s, WDecidable (P s)) : S1 → S2 := proj

def σP (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop) (decP : ∀ s, WDecidable (P s)) : S1 → Prop := P

def σdecP (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop)
    (decP : ∀ s, WDecidable (P s)) : ∀ s, Decidable (P s) := fun s => decision (decP s)

theorem conclusionGlue (S1 : Type u) (S2 : Type v) (proj : S1 → S2) (P : S1 → Prop) (decP : ∀ s, WDecidable (P s))
    (h : DaoEntry.conclusion S1 S2 proj P) :
    WenEntry.conclusion S1 S2 proj P := by
  have cl : WClosed S1 (fun x y => WEq S2 (proj x) (proj y)) P ↔ Closed (fun x y => proj x = proj y) P :=
    forallCongr fun x => impCongr (iffRefl (P x)) (forallCongr fun y => impCongr (eqIff _ _) (iffRefl (P y)))
  have split : WFiberSplit S1 S2 proj P ↔ FiberSplit proj P :=
    existsIff fun x => existsIff fun y => pairIff (eqIff _ _) (pairIff (iffRefl (P x))
      (negBridge falseIff (iffRefl (P y))))
  let no := negBridge falseIff split
  exact WAnd.intro _ _ (fun c => no.mpr (h.mp (cl.mp c))) (fun n => cl.mpr (h.mpr (no.mp n)))

theorem wenFromDao : WenStatement.{u, v} :=
  fun S1 S2 proj P decP => conclusionGlue S1 S2 proj P decP
    (@Dao.Core.Kernel.Observation.closedIffNotFiberSplit (σS₁ S1 S2 proj P decP) (σS₂ S1 S2 proj P decP) (σproj S1 S2 proj P decP) (σP S1 S2 proj P decP)
    (σdecP S1 S2 proj P decP))

open WenBridges.Guard in
def spec : Spec where
  id := "closed_iff_not_fiber_split"
  wenZh := "闭即不裂"
  wenEn := "closed_iff_not_fiber_split"
  wenUnit := "C2-HORIZON"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenThm := ``WenCone.closed_iff_not_fiber_split.DaoliKernelV2Export.closed_iff_not_fiber_split
  daoThm := ``Dao.Core.Kernel.Observation.closedIffNotFiberSplit
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``WAndLeft
  wenAndRight := ``WAndRight
  grade := "c"
  relation := "instance"
  specialised := "The Dao decision procedure is obtained by eliminating each Wen decision, including its negative witness."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S1" },
    { sort := "carrier", index := 1, name := "S2" },
    { sort := "carrier", index := 2, name := "proj" },
    { sort := "carrier", index := 3, name := "P" },
    { sort := "carrier", index := 4, name := "decP" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S₁", glue := ``σS₁ },
    { sort := "carrier", index := 1, name := "S₂", glue := ``σS₂ },
    { sort := "carrier", index := 2, name := "proj", glue := ``σproj },
    { sort := "carrier", index := 3, name := "P", glue := ``σP },
    { sort := "carrier", index := 4, name := "decP", glue := ``σdecP },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WFalse, ``False, ``falseIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ClosedIffNotFiberSplit

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.ClosedIffNotFiberSplit
