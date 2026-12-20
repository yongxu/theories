import WenBridges.Common
import Dao.Core.Kernel.Observation

/-!
精摘判 and `Dao.Core.Kernel.Observation.exactSummaryIffFibers`. Both sides quantify over all contexts and
the same decoding function.
-/

namespace WenBridges.ExactSummaryIffFibers

open WenBridges Dao.Core.Kernel.Observation

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.exact_summary_iff_fibers.DaoliKernelV2Export renaming
  And → WAnd, ContextEq → WContextEq, Eq → WEq,
  ExactSummary → WExactSummary, Exists → WExists, and_left → WAndLeft,
  and_right → WAndRight

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

theorem biIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd (a → b) (b → a) ↔ (c ↔ d) :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ↔ d)
    (fun f g => ⟨fun x => bd.mp (f (ac.mpr x)), fun y => ac.mp (g (bd.mpr y))⟩) h,
   fun h => WAnd.intro _ _ (fun x => bd.mpr (h.mp (ac.mp x))) (fun y => ac.mpr (h.mpr (bd.mp y)))⟩

namespace WenEntry

def conclusion (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q) : Prop :=
  (WExactSummary C S Q live q) ⇔ᵂ
    (∀ s t, WEq Q (q s) (q t) → WContextEq C S live s t)

end WenEntry

def WenStatement.{i, j, k} : Prop :=
  ∀ (C : Type i) (S : Type j) (Q : Type k) (live : C → S → Prop) (q : S → Q),
    WenEntry.conclusion C S Q live q

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers

namespace DaoEntry

def conclusion (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q) : Prop :=
  ExactSummary live q ↔ ∀ s t, q s = q t → ContextEq live s t

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (C : Type i) (S : Type j) (Q : Type k) (live : C → S → Prop) (q : S → Q),
    DaoEntry.conclusion C S Q live q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.Observation.exactSummaryIffFibers

theorem conclusionIff (C : Type u) (S : Type v) (Q : Type w) (live : C → S → Prop) (q : S → Q) :
    WenEntry.conclusion C S Q live q ↔ DaoEntry.conclusion C S Q live q :=
  biIff (existsIff fun d => forallCongr fun c => forallCongr fun s =>
    biIff (iffRefl (d c (q s))) (iffRefl (live c s)))
    (forallCongr fun s => forallCongr fun t => impCongr (eqIff _ _)
      (forallCongr fun c => biIff (iffRefl (live c s)) (iffRefl (live c t))))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun C S Q live q => (conclusionIff C S Q live q).mp
    (@WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers C S Q live q)

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun C S Q live q => (conclusionIff C S Q live q).mpr
    (@Dao.Core.Kernel.Observation.exactSummaryIffFibers C S Q live q)

open WenBridges.Guard in
def spec : Spec where
  id := "exact_summary_iff_fibers"
  wenZh := "精摘判"
  wenEn := "exact_summary_iff_fibers"
  wenUnit := "C2-HORIZON"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenThm := ``WenCone.exact_summary_iff_fibers.DaoliKernelV2Export.exact_summary_iff_fibers
  daoThm := ``Dao.Core.Kernel.Observation.exactSummaryIffFibers
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``WAndLeft
  wenAndRight := ``WAndRight
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "C", daoIndex := 0, daoName := "C" },
    { sort := "carrier", wenIndex := 1, wenName := "S", daoIndex := 1, daoName := "S" },
    { sort := "carrier", wenIndex := 2, wenName := "Q", daoIndex := 2, daoName := "Q" },
    { sort := "carrier", wenIndex := 3, wenName := "live", daoIndex := 3, daoName := "live" },
    { sort := "carrier", wenIndex := 4, wenName := "q", daoIndex := 4, daoName := "q" },
    { sort := "conclusion", wenIndex := 5, wenName := "conclusion", daoIndex := 5, daoName := "conclusion",
      wenEntry := ``WenEntry.conclusion, daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WExists, ``Exists, ``existsIff),
    (``WAnd, ``Iff, ``biIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ExactSummaryIffFibers

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end

end WenBridges.ExactSummaryIffFibers
