import WenBridges.Common
import Dao.Core.Structure.OrderAndCycles

/-!
全安即嵌 and `Dao.Core.Structure.OrderAndCycles.totalSafeIffNested`. The order witness is rebuilt with the same
relation, reflexivity and transitivity. Totality and nestedness use the disjunction bridge.
-/

namespace WenBridges.TotalSafeIffNested

open WenBridges
open Dao.Core.Structure.OrderAndCycles

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.total_safe_iff_nested.DaoliKernelV2Export renaming
  And → WAnd, Exists → WExists, NestedProfiles → WNestedProfiles,
  Or → WOr, SafeOrder → WSafeOrder, TotalPreorder → WTotalPreorder,
  total_preorder_le → WTotalPreorderLe

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

theorem orIff {a b : Prop} : WOr a b ↔ (a ∨ b) :=
  ⟨fun h => WOr.rec (motive := fun _ => a ∨ b) Or.inl Or.inr h,
   fun h => Or.rec (motive := fun _ => WOr a b) (WOr.inl a b) (WOr.inr a b) h⟩

theorem biIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd (a → b) (b → a) ↔ (c ↔ d) :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ↔ d)
    (fun f g => ⟨fun x => bd.mp (f (ac.mpr x)), fun y => ac.mp (g (bd.mpr y))⟩) h,
   fun h => WAnd.intro _ _ (fun x => bd.mpr (h.mp (ac.mp x))) (fun y => ac.mpr (h.mpr (bd.mp y)))⟩

theorem orderIff {C : Type u} {S : Type v} (live : C → S → Prop) :
    WExists (WTotalPreorder S) (fun p => WSafeOrder C S live (WTotalPreorderLe S p)) ↔ ∃ p : TotalPreorder S, SafeOrder live p.le := by
  constructor
  · intro h
    refine WExists.rec (motive := fun _ => ∃ p : TotalPreorder S, SafeOrder live p.le) ?_ h
    intro p
    refine WTotalPreorder.rec (motive := fun p => WSafeOrder C S live (WTotalPreorderLe S p) →
      ∃ d : TotalPreorder S, SafeOrder live d.le) ?_ p
    intro le refl trans total safe
    exact ⟨⟨le, refl, fun {a b c} => trans a b c, fun a b => orIff.mp (total a b)⟩, safe⟩
  · rintro ⟨p, hp⟩
    let w := WTotalPreorder.mk S p.le p.refl (fun _ _ _ => p.trans) (fun a b => orIff.mpr (p.total a b))
    exact WExists.intro _ _ w hp

namespace WenEntry

def conclusion (C : Type u) (S : Type v) (live : C → S → Prop) : Prop :=
  (WExists (WTotalPreorder S) (fun p => WSafeOrder C S live (WTotalPreorderLe S p))) ⇔ᵂ
    (WNestedProfiles C S live)

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (C : Type i) (S : Type j) (live : C → S → Prop),
    WenEntry.conclusion C S live

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.total_safe_iff_nested.DaoliKernelV2Export.total_safe_iff_nested

namespace DaoEntry

def conclusion (C : Type u) (S : Type v) (live : C → S → Prop) : Prop :=
  (∃ P : TotalPreorder S, SafeOrder live P.le) ↔ NestedProfiles live

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (C : Type i) (S : Type j) (live : C → S → Prop),
    DaoEntry.conclusion C S live

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.OrderAndCycles.totalSafeIffNested

theorem conclusionIff (C : Type u) (S : Type v) (live : C → S → Prop) :
    WenEntry.conclusion C S live ↔ DaoEntry.conclusion C S live :=
  biIff (orderIff live) (forallCongr fun _ => forallCongr fun _ => orIff)

theorem daoFromWen : DaoStatement.{u, v} :=
  fun C S live => (conclusionIff C S live).mp
    (@WenCone.total_safe_iff_nested.DaoliKernelV2Export.total_safe_iff_nested C S live)

theorem wenFromDao : WenStatement.{u, v} :=
  fun C S live => (conclusionIff C S live).mpr
    (@Dao.Core.Structure.OrderAndCycles.totalSafeIffNested C S live)

open WenBridges.Guard in
def spec : Spec where
  id := "total_safe_iff_nested"
  wenZh := "全安即嵌"
  wenEn := "total_safe_iff_nested"
  wenUnit := "C5-ATTN-COMP"
  wenFile := "wen/wen-native/03_c3_compression_and_iso.wenz"
  wenCoreFile := "wen/wen-core/03_c3_compression_and_iso.wenc"
  daoFile := "formal/Dao/Core/Structure/OrderAndCycles.lean"
  wenThm := ``WenCone.total_safe_iff_nested.DaoliKernelV2Export.total_safe_iff_nested
  daoThm := ``Dao.Core.Structure.OrderAndCycles.totalSafeIffNested
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "C", daoIndex := 0, daoName := "C" },
    { sort := "carrier", wenIndex := 1, wenName := "S", daoIndex := 1, daoName := "S" },
    { sort := "carrier", wenIndex := 2, wenName := "live", daoIndex := 2, daoName := "live" },
    { sort := "conclusion", wenIndex := 3, wenName := "conclusion", daoIndex := 3, daoName := "conclusion",
      wenEntry := ``WenEntry.conclusion, daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WTotalPreorder, ``TotalPreorder, ``orderIff),
    (``WOr, ``Or, ``orIff),
    (``WAnd, ``Iff, ``biIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.TotalSafeIffNested

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end

end WenBridges.TotalSafeIffNested
