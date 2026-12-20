import WenBridges.Common

/-!
# Bridge: 全序破交 `total_refutes_crossed_relations` ↔ `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations`

Grade (b), entry-wise equivalent sentence (as `AgreeRefutesClosedCert`, see `wen/bridges/README.md`).

Wen side: `wen/wen-native/01_c1_four_laws.wenz`, unit `C2-COVER` (same law in
`wen/wen-core/01_c1_four_laws.wenc`), exported into
`WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.total_refutes_crossed_relations`.
Dao side: `formal/Dao/Core/Structure/OrderAndCycles.lean`.

Telescope (both sides, same order): `C S live le hTotal c d a b hCA hCnB hDB hDnA`; conclusion: no
relation `le` preserves liveness in every context. Wen's own `Or`, `Not`, `False` are bridged by
`WenBridges.TotalRefutes.{orIff, notIff, falseIff}`.
-/

namespace WenBridges.TotalRefutesCrossedRelations

open WenBridges WenBridges.TotalRefutes

universe u v

set_option linter.unusedVariables false

/-! ## 2. The Wen statement, entry by entry -/

namespace WenEntry

def hTotal (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ∀ x y : S, WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Or (le x y) (le y x)

def hCA (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  live c a

def hCnB (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Not (live c b)

def hDB (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  live d b

def hDnA (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Not (live d a)

def conclusion (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.Not
    (∀ x y : S, le x y → ∀ ctx : C, live ctx x → live ctx y)

end WenEntry

/-- Binder names are the Wen source's. -/
def WenStatement.{w₁, w₂} : Prop :=
  ∀ (C : Type w₁) (S : Type w₂) (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : WenEntry.hTotal C S live le)
    (c d : C) (a b : S)
    (hCA : WenEntry.hCA C S live le c d a b)
    (hCnB : WenEntry.hCnB C S live le c d a b)
    (hDB : WenEntry.hDB C S live le c d a b)
    (hDnA : WenEntry.hDnA C S live le c d a b),
    WenEntry.conclusion C S live le

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.total_refutes_crossed_relations

/-! ## 3. The Dao statement, entry by entry -/

namespace DaoEntry

def hTotal (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ∀ x y : S, le x y ∨ le y x

def hCA (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  live c a

def hCnB (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  ¬ live c b

def hDB (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  live d b

def hDnA (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S) :
    Prop :=
  ¬ live d a

def conclusion (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ¬ (∀ x y : S, le x y → ∀ ctx : C, live ctx x → live ctx y)

end DaoEntry

def DaoStatement.{w₁, w₂} : Prop :=
  ∀ (C : Type w₁) (S : Type w₂) (live : C → S → Prop) (le : S → S → Prop),
    DaoEntry.hTotal C S live le →
    ∀ (c d : C) (a b : S),
    DaoEntry.hCA C S live le c d a b →
    DaoEntry.hCnB C S live le c d a b →
    DaoEntry.hDB C S live le c d a b →
    DaoEntry.hDnA C S live le c d a b →
    DaoEntry.conclusion C S live le

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations

/-! ## 4. Entry-wise equivalence (uses neither theorem; checked by the guard below) -/

section
variable (C : Type u) (S : Type v) (live : C → S → Prop) (le : S → S → Prop) (c d : C) (a b : S)

theorem hTotalIff : WenEntry.hTotal C S live le ↔ DaoEntry.hTotal C S live le :=
  forallCongr fun x => forallCongr fun y => orIff (le x y) (le y x)

theorem hCAIff : WenEntry.hCA C S live le c d a b ↔ DaoEntry.hCA C S live le c d a b :=
  iffRefl (live c a)

theorem hCnBIff : WenEntry.hCnB C S live le c d a b ↔ DaoEntry.hCnB C S live le c d a b :=
  notIff (live c b)

theorem hDBIff : WenEntry.hDB C S live le c d a b ↔ DaoEntry.hDB C S live le c d a b :=
  iffRefl (live d b)

theorem hDnAIff : WenEntry.hDnA C S live le c d a b ↔ DaoEntry.hDnA C S live le c d a b :=
  notIff (live d a)

theorem conclusionIff : WenEntry.conclusion C S live le ↔ DaoEntry.conclusion C S live le :=
  notIff (∀ x y : S, le x y → ∀ ctx : C, live ctx x → live ctx y)

end

/-! ## 5. Transport in both directions -/

theorem daoFromWen : DaoStatement.{u, v} :=
  fun C S live le hTotal c d a b hCA hCnB hDB hDnA =>
    (conclusionIff C S live le).mp
      (WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.total_refutes_crossed_relations
        C S live le ((hTotalIff C S live le).mpr hTotal) c d a b
        ((hCAIff C S live le c d a b).mpr hCA) ((hCnBIff C S live le c d a b).mpr hCnB)
        ((hDBIff C S live le c d a b).mpr hDB) ((hDnAIff C S live le c d a b).mpr hDnA))

theorem wenFromDao : WenStatement.{u, v} :=
  fun C S live le hTotal c d a b hCA hCnB hDB hDnA =>
    (conclusionIff C S live le).mpr
      (Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations live le ((hTotalIff C S live le).mp hTotal)
        ((hCAIff C S live le c d a b).mp hCA) ((hCnBIff C S live le c d a b).mp hCnB)
        ((hDBIff C S live le c d a b).mp hDB) ((hDnAIff C S live le c d a b).mp hDnA))

/-! ## 7. The entry correspondence, as data -/

open WenBridges.Guard in
def spec : Spec where
  id := "total_refutes_crossed_relations"
  wenZh := "全序破交"
  wenEn := "total_refutes_crossed_relations"
  wenUnit := "C2-COVER"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  wenThm := ``WenCone.total_refutes_crossed_relations.DaoliKernelV2Export.total_refutes_crossed_relations
  daoThm := ``Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations
  daoFile := "formal/Dao/Core/Structure/OrderAndCycles.lean"
  -- the cone has no `And`; the conclusion is one leaf, so these names are never matched
  wenAnd := ``And
  wenAndIntro := ``And.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "C", daoIndex := 0, daoName := "C" },
    { sort := "carrier", wenIndex := 1, wenName := "S", daoIndex := 1, daoName := "S" },
    { sort := "carrier", wenIndex := 2, wenName := "live", daoIndex := 2, daoName := "live" },
    { sort := "carrier", wenIndex := 3, wenName := "le", daoIndex := 3, daoName := "le" },
    { sort := "premise", wenIndex := 4, wenName := "hTotal", daoIndex := 4, daoName := "hTotal",
      wenEntry := ``WenEntry.hTotal, daoEntry := ``DaoEntry.hTotal, equiv := ``hTotalIff },
    { sort := "carrier", wenIndex := 5, wenName := "c", daoIndex := 5, daoName := "c" },
    { sort := "carrier", wenIndex := 6, wenName := "d", daoIndex := 6, daoName := "d" },
    { sort := "carrier", wenIndex := 7, wenName := "a", daoIndex := 7, daoName := "a" },
    { sort := "carrier", wenIndex := 8, wenName := "b", daoIndex := 8, daoName := "b" },
    { sort := "premise", wenIndex := 9, wenName := "hCA", daoIndex := 9, daoName := "hCA",
      wenEntry := ``WenEntry.hCA, daoEntry := ``DaoEntry.hCA, equiv := ``hCAIff },
    { sort := "premise", wenIndex := 10, wenName := "hCnB", daoIndex := 10, daoName := "hCnB",
      wenEntry := ``WenEntry.hCnB, daoEntry := ``DaoEntry.hCnB, equiv := ``hCnBIff },
    { sort := "premise", wenIndex := 11, wenName := "hDB", daoIndex := 11, daoName := "hDB",
      wenEntry := ``WenEntry.hDB, daoEntry := ``DaoEntry.hDB, equiv := ``hDBIff },
    { sort := "premise", wenIndex := 12, wenName := "hDnA", daoIndex := 12, daoName := "hDnA",
      wenEntry := ``WenEntry.hDnA, daoEntry := ``DaoEntry.hDnA, equiv := ``hDnAIff },
    { sort := "conclusion", wenIndex := 13, wenName := "conclusion", daoIndex := 13,
      daoName := "conclusion", wenEntry := ``WenEntry.conclusion,
      daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  dataBridges := TotalRefutes.dataBridges
  helpers := sharedHelpers
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao

/-! ## 6. Guard and axioms -/

#eval WenBridges.Guard.run spec `WenBridges.TotalRefutesCrossedRelations

#print axioms TotalRefutes.falseIff
#print axioms TotalRefutes.notIff
#print axioms TotalRefutes.orIff
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hTotalIff
#print axioms hCAIff
#print axioms hCnBIff
#print axioms hDBIff
#print axioms hDnAIff
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end WenBridges.TotalRefutesCrossedRelations
