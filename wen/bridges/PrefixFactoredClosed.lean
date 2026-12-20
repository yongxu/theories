import WenBridges.Common
import Dao.Core.Kernel.Boundaries

/-!
前缀闭 and `Dao.Core.Kernel.Boundaries.prefixFactoredClosed`. Translate the time and precompose the prefix
function with the inverse natural-number conversion.
-/

namespace WenBridges.PrefixFactoredClosed

open WenBridges Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.prefix_factored_closed.DaoliKernelV2Export renaming
  Closed → WClosed, Eq → WEq, Nat → WNat

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

private def toNat (n : WNat) : Nat :=
  WNat.rec (motive := fun _ => Nat) 0 (fun _ acc => Nat.succ acc) n

private def fromNat (n : Nat) : WNat :=
  Nat.rec (motive := fun _ => WNat) WNat.zero (fun _ acc => WNat.succ acc) n

theorem timeBack (n : WNat) : fromNat (toNat n) = n :=
  WNat.rec (motive := fun n => fromNat (toNat n) = n) rfl
    (fun n ih => Eq.rec (motive := fun x _ => WNat.succ (fromNat (toNat n)) = WNat.succ x) rfl ih) n

namespace WenEntry

def conclusion (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop) : Prop :=
  WClosed Tr (fun a b => WEq Q (prefixOf T a) (prefixOf T b)) (fun t => clf (prefixOf T t))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop),
    WenEntry.conclusion Tr Q prefixOf T clf

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.prefix_factored_closed.DaoliKernelV2Export.prefix_factored_closed

namespace DaoEntry

def conclusion (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop) : Prop :=
  Closed (fun a b => prefixOf T a = prefixOf T b) (fun t => clf (prefixOf T t))

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : Nat → Tr → Q) (T : Nat) (clf : Q → Prop),
    DaoEntry.conclusion Tr Q prefixOf T clf

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.prefixFactoredClosed

/-! The substitutions and glue take the full Wen telescope. -/

def σTr (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop) : Type u := Tr

def σQ (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop) : Type v := Q

def σprefixOf (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat)
    (clf : Q → Prop) : Nat → Tr → Q := fun n => prefixOf (fromNat n)

def σT (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop) : Nat := toNat T

def σclf (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop) : Q → Prop := clf

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (clf : Q → Prop)
    (h : DaoEntry.conclusion Tr Q (fun n => prefixOf (fromNat n)) (toNat T) clf) :
    WenEntry.conclusion Tr Q prefixOf T clf := by
  have read : Closed (fun a b => prefixOf T a = prefixOf T b) (fun t => clf (prefixOf T t)) :=
    Eq.rec (motive := fun n _ => Closed (fun a b => prefixOf n a = prefixOf n b)
      (fun t => clf (prefixOf n t))) h (timeBack T)
  exact fun a ha b e => read a ha b ((eqIff _ _).mp e)

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf T clf => conclusionGlue Tr Q prefixOf T clf
    (@Dao.Core.Kernel.Boundaries.prefixFactoredClosed (σTr Tr Q prefixOf T clf) (σQ Tr Q prefixOf T clf) (σprefixOf Tr Q prefixOf T clf)
    (σT Tr Q prefixOf T clf) (σclf Tr Q prefixOf T clf))

open WenBridges.Guard in
def spec : Spec where
  id := "prefix_factored_closed"
  wenZh := "前缀闭"
  wenEn := "prefix_factored_closed"
  wenUnit := "C2-FIREWALL"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenThm := ``WenCone.prefix_factored_closed.DaoliKernelV2Export.prefix_factored_closed
  daoThm := ``Dao.Core.Kernel.Boundaries.prefixFactoredClosed
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``And
  wenAndIntro := ``And.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  grade := "c"
  relation := "instance"
  specialised := "Translate the time and precompose the prefix function with the inverse natural-number conversion."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "T" },
    { sort := "carrier", index := 4, name := "clf" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``σTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``σQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``σprefixOf },
    { sort := "carrier", index := 3, name := "T", glue := ``σT },
    { sort := "carrier", index := 4, name := "clf", glue := ``σclf },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WNat, ``Nat, ``timeBack)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.PrefixFactoredClosed

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.PrefixFactoredClosed
