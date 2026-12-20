import WenBridges.Common

/-!
# Bridge: 展隙 `lawvere_gap_unsaid` ↔ `Dao.Core.Kernel.Openness.gapUnsaid`

Grade (b), entry-wise equivalent sentence (see `wen/bridges/README.md`).

Wen side: `wen/wen-native/01_c1_four_laws.wenz`, unit `C2-OPEN` (same law in
`wen/wen-core/01_c1_four_laws.wenc`), exported into
`WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.lawvere_gap_unsaid`.
Dao side: `formal/Dao/Core/Kernel/Openness.lean`.

Telescope (both sides, same order): `A B same f hMoves psi` (Dao: `A B same f moves ψ`). The Wen
law writes out what Dao names: its premise is `∀ b, ¬ same b (f b)` (Dao `Moves same f`), its
conclusion `¬ ∃ a, ∀ x, same (psi a x) (diag_gap A B f psi x)` (Dao `¬ Says same ψ (gap f ψ)`);
`diag_gap` and `gap` have the same body (`LawvereGap.diagGapEq`, by `Eq.refl`).
-/

namespace WenBridges.LawvereGapUnsaid

open WenBridges WenBridges.LawvereGap

universe u v

set_option linter.unusedVariables false

/-! ## 2. The Wen statement, entry by entry -/

namespace WenEntry

def hMoves (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) : Prop :=
  ∀ b : B, WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Not (same b (f b))

def conclusion (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) (psi : A → A → B) :
    Prop :=
  WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Not
    (WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.Exists A
      (fun a => ∀ x : A, same (psi a x) (WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.diag_gap A B f psi x)))

end WenEntry

/-- Binder names are the Wen source's. -/
def WenStatement.{w₁, w₂} : Prop :=
  ∀ (A : Type w₁) (B : Type w₂) (same : B → B → Prop) (f : B → B)
    (hMoves : WenEntry.hMoves A B same f) (psi : A → A → B),
    WenEntry.conclusion A B same f psi

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.lawvere_gap_unsaid

/-! ## 3. The Dao statement, entry by entry -/

namespace DaoEntry

def moves (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) : Prop :=
  Dao.Core.Kernel.Openness.Moves same f

def conclusion (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) (ψ : A → A → B) :
    Prop :=
  ¬ Dao.Core.Kernel.Openness.Says same ψ (Dao.Core.Kernel.Openness.gap f ψ)

end DaoEntry

def DaoStatement.{w₁, w₂} : Prop :=
  ∀ (A : Type w₁) (B : Type w₂) (same : B → B → Prop) (f : B → B),
    DaoEntry.moves A B same f → ∀ (ψ : A → A → B), DaoEntry.conclusion A B same f ψ

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Openness.gapUnsaid

/-! ## 4. Entry-wise equivalence (uses neither theorem; checked by the guard below) -/

section
variable (A : Type u) (B : Type v) (same : B → B → Prop) (f : B → B) (psi : A → A → B)

/-- `Moves same f` unfolds to `∀ b, ¬ same b (f b)`: the Wen premise, with Wen's `Not`. -/
theorem hMovesIff : WenEntry.hMoves A B same f ↔ DaoEntry.moves A B same f :=
  forallCongr fun b => notIff (same b (f b))

/-- `Says same ψ g` unfolds to `∃ a, ∀ x, same (ψ a x) (g x)`; the Wen side's `diag_gap` is
rewritten to `gap` pointwise along `diagGapEq`. -/
theorem conclusionIff : WenEntry.conclusion A B same f psi ↔ DaoEntry.conclusion A B same f psi :=
  negBridge falseIff
    (existsBridge existsIff fun a =>
      forallCongr fun x => relRightCongr same (psi a x) (diagGapEq f psi x))

end

/-! ## 5. Transport in both directions -/

theorem daoFromWen : DaoStatement.{u, v} :=
  fun A B same f moves ψ =>
    (conclusionIff A B same f ψ).mp
      (WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.lawvere_gap_unsaid A B same f
        ((hMovesIff A B same f).mpr moves) ψ)

theorem wenFromDao : WenStatement.{u, v} :=
  fun A B same f hMoves psi =>
    (conclusionIff A B same f psi).mpr
      (Dao.Core.Kernel.Openness.gapUnsaid ((hMovesIff A B same f).mp hMoves) psi)

/-! ## 7. The entry correspondence, as data -/

open WenBridges.Guard in
def spec : Spec where
  id := "lawvere_gap_unsaid"
  wenZh := "展隙"
  wenEn := "lawvere_gap_unsaid"
  wenUnit := "C2-OPEN"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  wenThm := ``WenCone.lawvere_gap_unsaid.DaoliKernelV2Export.lawvere_gap_unsaid
  daoThm := ``Dao.Core.Kernel.Openness.gapUnsaid
  daoFile := "formal/Dao/Core/Kernel/Openness.lean"
  -- the cone has no `And`; the conclusion is one leaf
  wenAnd := ``And
  wenAndIntro := ``And.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  entries := [
    { sort := "carrier", wenIndex := 0, wenName := "A", daoIndex := 0, daoName := "A" },
    { sort := "carrier", wenIndex := 1, wenName := "B", daoIndex := 1, daoName := "B" },
    { sort := "carrier", wenIndex := 2, wenName := "same", daoIndex := 2, daoName := "same" },
    { sort := "carrier", wenIndex := 3, wenName := "f", daoIndex := 3, daoName := "f" },
    { sort := "premise", wenIndex := 4, wenName := "hMoves", daoIndex := 4, daoName := "moves",
      wenEntry := ``WenEntry.hMoves, daoEntry := ``DaoEntry.moves, equiv := ``hMovesIff },
    { sort := "carrier", wenIndex := 5, wenName := "psi", daoIndex := 5, daoName := "ψ" },
    { sort := "conclusion", wenIndex := 6, wenName := "conclusion", daoIndex := 6,
      daoName := "conclusion", wenEntry := ``WenEntry.conclusion,
      daoEntry := ``DaoEntry.conclusion, equiv := ``conclusionIff }]
  dataBridges := LawvereGap.dataBridges
  helpers := [``LawvereGap.relRightCongr] ++ sharedHelpers
  daoFromWen := ``daoFromWen
  wenFromDao := ``wenFromDao

/-! ## 6. Guard and axioms -/

#eval WenBridges.Guard.run spec `WenBridges.LawvereGapUnsaid

#print axioms LawvereGap.falseIff
#print axioms LawvereGap.notIff
#print axioms LawvereGap.existsIff
#print axioms LawvereGap.diagGapEq
#print axioms LawvereGap.relRightCongr
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hMovesIff
#print axioms conclusionIff
#print axioms daoFromWen
#print axioms wenFromDao

end WenBridges.LawvereGapUnsaid
