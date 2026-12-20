import WenBridges.Common
import Dao.Core.Kernel.Observation

/-!
实商判 and `Dao.Core.Kernel.Observation.realizedQuotientExistsIff`. The section law is transported before
applying the quotient theorem in either direction.
-/

namespace WenBridges.RealizedQuotientExistsIff

open WenBridges

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.realized_quotient_exists_iff.DaoliKernelV2Export renaming
  And → WAnd, Eq → WEq, Exists → WExists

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

def hBack (S : Type u) (Q : Type v) (q : S → Q) (sectionMap : Q → S) : Prop :=
  ∀ k, WEq Q (q (sectionMap k)) k

def conclusion (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q) : Prop :=
  (WExists.{(max v w) + 1} (Q → A → Q) (fun reduced => ∀ s a, WEq Q (q (next s a)) (reduced (q s) a))) ⇔ᵂ
    (∀ s t, WEq Q (q s) (q t) → ∀ a, WEq Q (q (next s a)) (q (next t a)))

end WenEntry

def WenStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (Q : Type j) (A : Type k) (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : WenEntry.hBack S Q q sectionMap),
    WenEntry.conclusion S Q A next q

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @WenCone.realized_quotient_exists_iff.DaoliKernelV2Export.realized_quotient_exists_iff

namespace DaoEntry

def hBack (S : Type u) (Q : Type v) (q : S → Q) (sectionMap : Q → S) : Prop :=
  ∀ k, q (sectionMap k) = k

def conclusion (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q) : Prop :=
  (∃ reduced : Q → A → Q, ∀ s a, q (next s a) = reduced (q s) a) ↔
    ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a)

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (Q : Type j) (A : Type k) (next : S → A → S) (q : S → Q) (sectionMap : Q → S)
    (hBack : DaoEntry.hBack S Q q sectionMap),
    DaoEntry.conclusion S Q A next q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.Observation.realizedQuotientExistsIff

theorem hBackIff (S : Type u) (Q : Type v) (q : S → Q) (sectionMap : Q → S) :
    WenEntry.hBack S Q q sectionMap ↔ DaoEntry.hBack S Q q sectionMap :=
  forallCongr fun k => eqIff (q (sectionMap k)) k

theorem conclusionIff (S : Type u) (Q : Type v) (A : Type w) (next : S → A → S) (q : S → Q) :
    WenEntry.conclusion S Q A next q ↔ DaoEntry.conclusion S Q A next q :=
  biIff (existsIff fun reduced => forallCongr fun s => forallCongr fun a => eqIff _ _)
    (forallCongr fun s => forallCongr fun t => impCongr (eqIff _ _) (forallCongr fun a => eqIff _ _))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun S Q A next q sectionMap hBack => (conclusionIff S Q A next q).mp
    (@WenCone.realized_quotient_exists_iff.DaoliKernelV2Export.realized_quotient_exists_iff S Q A next q sectionMap ((hBackIff S Q q sectionMap).mpr hBack))

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S Q A next q sectionMap hBack => (conclusionIff S Q A next q).mpr
    (@Dao.Core.Kernel.Observation.realizedQuotientExistsIff S Q A next q sectionMap ((hBackIff S Q q sectionMap).mp hBack))

open WenBridges.Guard in
def spec : Spec where
  id := "realized_quotient_exists_iff"
  wenZh := "实商判"
  wenEn := "realized_quotient_exists_iff"
  wenUnit := "C2-HORIZON"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Observation.lean"
  wenThm := ``WenCone.realized_quotient_exists_iff.DaoliKernelV2Export.realized_quotient_exists_iff
  daoThm := ``Dao.Core.Kernel.Observation.realizedQuotientExistsIff
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "S", daoIndex := 0, daoName := "S" },
    { sort := "carrier", wenIndex := 1, wenName := "Q", daoIndex := 1, daoName := "Q" },
    { sort := "carrier", wenIndex := 2, wenName := "A", daoIndex := 2, daoName := "A" },
    { sort := "carrier", wenIndex := 3, wenName := "next", daoIndex := 3, daoName := "next" },
    { sort := "carrier", wenIndex := 4, wenName := "q", daoIndex := 4, daoName := "q" },
    { sort := "carrier", wenIndex := 5, wenName := "sectionMap", daoIndex := 5, daoName := "sectionMap" },
    { sort := "premise", wenIndex := 6, wenName := "hBack", daoIndex := 6, daoName := "hBack",
      wenEntry := ``WenEntry.hBack, daoEntry := ``DaoEntry.hBack, equiv := ``hBackIff },
    { sort := "conclusion", wenIndex := 7, wenName := "conclusion", daoIndex := 7, daoName := "conclusion",
      wenEntry := ``WenEntry.conclusion, daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WExists, ``Exists, ``existsIff),
    (``WAnd, ``Iff, ``biIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.RealizedQuotientExistsIff

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end

end WenBridges.RealizedQuotientExistsIff
