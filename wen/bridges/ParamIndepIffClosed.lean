import WenBridges.Common
import Dao.Core.Kernel.Boundaries

/-!
参无关即闭 and `Dao.Core.Kernel.Boundaries.paramIndepIffClosed`. Pair construction and projections identify
the two fibre-closure predicates.
-/

namespace WenBridges.ParamIndepIffClosed

open WenBridges Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.param_indep_iff_closed.DaoliKernelV2Export renaming
  And → WAnd, Closed → WClosed, Eq → WEq,
  ParamIndep → WParamIndep, Prod → WProd, prod_fst → WProdFst,
  prod_snd → WProdSnd

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

private theorem biIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd (a → b) (b → a) ↔ (c ↔ d) :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ↔ d)
    (fun f g => ⟨fun x => bd.mp (f (ac.mpr x)), fun y => ac.mp (g (bd.mpr y))⟩) h,
   fun h => WAnd.intro _ _ (fun x => bd.mpr (h.mp (ac.mp x))) (fun y => ac.mpr (h.mpr (bd.mp y)))⟩

theorem pairsClosed {D : Type u} {V : Type v} (law : D → V → Prop) :
    WClosed.{max u v} (WProd D V) (fun p q => WEq D (WProdFst D V p) (WProdFst D V q)) (fun p => law (WProdFst D V p) (WProdSnd D V p)) ↔ Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2) := by
  constructor
  · exact fun h p hp q e => h (WProd.mk D V p.1 p.2) hp (WProd.mk D V q.1 q.2) ((eqIff _ _).mpr e)
  · exact fun h p hp q e => h (WProdFst D V p, WProdSnd D V p) hp
      (WProdFst D V q, WProdSnd D V q) ((eqIff _ _).mp e)

namespace WenEntry

def conclusion (D : Type u) (V : Type v) (law : D → V → Prop) : Prop :=
  (WParamIndep D V law) ⇔ᵂ
    (WClosed.{max u v} (WProd D V) (fun p q => WEq D (WProdFst D V p) (WProdFst D V q)) (fun p => law (WProdFst D V p) (WProdSnd D V p)))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (D : Type i) (V : Type j) (law : D → V → Prop),
    WenEntry.conclusion D V law

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.param_indep_iff_closed.DaoliKernelV2Export.param_indep_iff_closed

namespace DaoEntry

def conclusion (D : Type u) (V : Type v) (law : D → V → Prop) : Prop :=
  ParamIndep law ↔ Closed (fun (p q : D × V) => p.1 = q.1) (fun p => law p.1 p.2)

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (D : Type i) (V : Type j) (law : D → V → Prop),
    DaoEntry.conclusion D V law

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.paramIndepIffClosed

theorem conclusionIff (D : Type u) (V : Type v) (law : D → V → Prop) :
    WenEntry.conclusion D V law ↔ DaoEntry.conclusion D V law :=
  biIff (iffRefl _) (pairsClosed law)

theorem daoFromWen : DaoStatement.{u, v} :=
  fun D V law => (conclusionIff D V law).mp
    (@WenCone.param_indep_iff_closed.DaoliKernelV2Export.param_indep_iff_closed D V law)

theorem wenFromDao : WenStatement.{u, v} :=
  fun D V law => (conclusionIff D V law).mpr
    (@Dao.Core.Kernel.Boundaries.paramIndepIffClosed D V law)

open WenBridges.Guard in
def spec : Spec where
  id := "param_indep_iff_closed"
  wenZh := "参无关即闭"
  wenEn := "param_indep_iff_closed"
  wenUnit := "C2-FIREWALL"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenThm := ``WenCone.param_indep_iff_closed.DaoliKernelV2Export.param_indep_iff_closed
  daoThm := ``Dao.Core.Kernel.Boundaries.paramIndepIffClosed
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
    { sort := "conclusion", wenIndex := 3, wenName := "conclusion", daoIndex := 3, daoName := "conclusion",
      wenEntry := ``WenEntry.conclusion, daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WClosed, ``Closed, ``pairsClosed)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ParamIndepIffClosed

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end

end WenBridges.ParamIndepIffClosed
