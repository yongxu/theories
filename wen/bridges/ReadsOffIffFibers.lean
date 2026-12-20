import WenBridges.Common
import Dao.Core.Kernel.Observation

/-!
读出判 and `Dao.Core.Kernel.Observation.readsOffIffFibers`. The decoder and the fibre test use the same
carriers in both transports.
-/

namespace WenBridges.ReadsOffIffFibers

open WenBridges

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.reads_off_iff_fibers.DaoliKernelV2Export renaming
  And → WAnd, Eq → WEq, Exists → WExists,
  and_left → WAndLeft, and_right → WAndRight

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

def conclusion (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop) : Prop :=
  (WExists (Q → Prop) (fun d => ∀ s, ((P s) ⇔ᵂ (d (q s))))) ⇔ᵂ
    (∀ s t, WEq Q (q s) (q t) → ((P s) ⇔ᵂ (P t)))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (S : Type i) (Q : Type j) (q : S → Q) (P : S → Prop),
    WenEntry.conclusion S Q q P

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers

namespace DaoEntry

def conclusion (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop) : Prop :=
  (∃ d : Q → Prop, ∀ s, P s ↔ d (q s)) ↔ ∀ s t, q s = q t → (P s ↔ P t)

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (S : Type i) (Q : Type j) (q : S → Q) (P : S → Prop),
    DaoEntry.conclusion S Q q P

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Observation.readsOffIffFibers

theorem conclusionIff (S : Type u) (Q : Type v) (q : S → Q) (P : S → Prop) :
    WenEntry.conclusion S Q q P ↔ DaoEntry.conclusion S Q q P :=
  biIff
    (existsIff fun d => forallCongr fun s => biIff (iffRefl (P s)) (iffRefl (d (q s))))
    (forallCongr fun s => forallCongr fun t => impCongr (eqIff _ _) (biIff (iffRefl (P s)) (iffRefl (P t))))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun S Q q P => (conclusionIff S Q q P).mp
    (@WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers S Q q P)

theorem wenFromDao : WenStatement.{u, v} :=
  fun S Q q P => (conclusionIff S Q q P).mpr
    (@Dao.Core.Kernel.Observation.readsOffIffFibers S Q q P)

open WenBridges.Guard in
def spec : Spec where
  id := "reads_off_iff_fibers"
  wenZh := "读出判"
  wenEn := "reads_off_iff_fibers"
  wenUnit := "C2-HORIZON"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenThm := ``WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers
  daoThm := ``Dao.Core.Kernel.Observation.readsOffIffFibers
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``WAndLeft
  wenAndRight := ``WAndRight
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "S", daoIndex := 0, daoName := "S" },
    { sort := "carrier", wenIndex := 1, wenName := "Q", daoIndex := 1, daoName := "Q" },
    { sort := "carrier", wenIndex := 2, wenName := "q", daoIndex := 2, daoName := "q" },
    { sort := "carrier", wenIndex := 3, wenName := "P", daoIndex := 3, daoName := "P" },
    { sort := "conclusion", wenIndex := 4, wenName := "conclusion", daoIndex := 4, daoName := "conclusion",
      wenEntry := ``WenEntry.conclusion, daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WExists, ``Exists, ``existsIff),
    (``WAnd, ``Iff, ``biIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ReadsOffIffFibers

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end

end WenBridges.ReadsOffIffFibers
