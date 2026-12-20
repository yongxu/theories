import WenBridges.Common

/-!
# Bridges: 大极展 `gfp_unfold`, 大极敛 `gfp_fold` → `Dao.Core.Kernel.Fixpoint.gfpFixed`

Grade (c), **weakening** (see "Grades of correspondence" in `wen/bridges/README.md`). The Dao
theorem is the fixed-point equation as one `Iff`:

  `gfpFixed : MonotoneOp F → ∀ x, Gfp F x ↔ F (Gfp F) x`;

the native corpus states its two directions as two laws, each with the left side of its direction
taken as a premise:

  `gfp_unfold : MonotoneOp S F → ∀ x, Gfp S F x → F (Gfp S F) x`   (the `→` direction),
  `gfp_fold   : MonotoneOp S F → ∀ x, F (Gfp S F) x → Gfp S F x`   (the `←` direction).

Each is a weakening of the Dao theorem, so each bridge has one transport, the Wen law from the Dao
theorem, with the identity substitution `S, F, x ↦ S, F, x`. Neither alone gives the Dao theorem
back; `daoFromWenPair` below derives it from the two Wen laws together (checked by the guard's
transport check; not a grade of its own).

Wen side: `wen/wen-native/01_c1_four_laws.wenz`, unit `C2-PERSIST` (same laws in
`wen/wen-core/01_c1_four_laws.wenc`), exported into `WenCone.gfp_unfold` and `WenCone.gfp_fold`,
each with its own `MonotoneOp`, `Gfp`, `And`, `Exists` (data bridges `GfpUnfold.*`, `GfpFold.*`).
Dao side: `formal/Dao/Core/Kernel/Fixpoint.lean`.
-/

namespace WenBridges.GfpFixed

open WenBridges

universe u

set_option linter.unusedVariables false

/-! ## 3. The Dao statement, entry by entry (shared by both bridges) -/

namespace DaoEntry

def hMono (S : Type u) (F : (S → Prop) → S → Prop) : Prop :=
  Dao.Core.Kernel.Fixpoint.MonotoneOp F

def conclusion (S : Type u) (F : (S → Prop) → S → Prop) (x : S) : Prop :=
  Dao.Core.Kernel.Fixpoint.Gfp F x ↔ F (Dao.Core.Kernel.Fixpoint.Gfp F) x

end DaoEntry

def DaoStatement.{w} : Prop :=
  ∀ (S : Type w) (F : (S → Prop) → S → Prop), DaoEntry.hMono S F → ∀ (x : S), DaoEntry.conclusion S F x

theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Kernel.Fixpoint.gfpFixed

/-! ## 大极展 `gfp_unfold`: the `→` direction -/

namespace Unfold

open WenBridges.GfpUnfold

namespace WenEntry

def hMono (S : Type u) (F : (S → Prop) → S → Prop) : Prop :=
  WenCone.gfp_unfold.DaoliKernelV2Export.MonotoneOp S F

def hx (S : Type u) (F : (S → Prop) → S → Prop) (x : S) : Prop :=
  WenCone.gfp_unfold.DaoliKernelV2Export.Gfp S F x

def conclusion (S : Type u) (F : (S → Prop) → S → Prop) (x : S) : Prop :=
  F (WenCone.gfp_unfold.DaoliKernelV2Export.Gfp S F) x

end WenEntry

/-- Binder names are the Wen source's. -/
def WenStatement.{w} : Prop :=
  ∀ (S : Type w) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hx : WenEntry.hx S F x), WenEntry.conclusion S F x

theorem wenStatementIsExport : WenStatement.{u} :=
  @WenCone.gfp_unfold.DaoliKernelV2Export.gfp_unfold

/-! ### 4. The substitution (identity) and the glue (use neither theorem) -/

def σS (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hx : WenEntry.hx S F x) : Type u := S
def σF (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hx : WenEntry.hx S F x) : (S → Prop) → S → Prop := F
def σx (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hx : WenEntry.hx S F x) : S := x

/-- The Dao premise instance from the Wen premise (`MonotoneOp` has the same body on both sides). -/
theorem hMonoGlue (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hx : WenEntry.hx S F x) :
    DaoEntry.hMono S F := (monoIff F).mp hMono

/-- The Wen conclusion from the Dao conclusion instance: its `→` half, at `hx` carried over to Dao's
`Gfp`, then pushed back to Wen's `Gfp` by the Wen monotonicity premise. -/
theorem conclusionGlue (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hx : WenEntry.hx S F x)
    (h : DaoEntry.conclusion S F x) :
    WenEntry.conclusion S F x :=
  hMono (Dao.Core.Kernel.Fixpoint.Gfp F) (WenCone.gfp_unfold.DaoliKernelV2Export.Gfp S F)
    (fun y hy => (gfpIff F y).mpr hy) x (h.mp ((gfpIff F x).mp hx))


/-! ### 5. One transport: the Wen law from the Dao theorem at the substitution -/

theorem wenFromDao : WenStatement.{u} :=
  fun S F hMono x hx =>
    conclusionGlue S F hMono x hx
      (@Dao.Core.Kernel.Fixpoint.gfpFixed (σS S F hMono x hx) (σF S F hMono x hx)
        (hMonoGlue S F hMono x hx) (σx S F hMono x hx))

open WenBridges.Guard in
def spec : Spec where
  id := "gfp_unfold"
  wenZh := "大极展"
  wenEn := "gfp_unfold"
  wenUnit := "C2-PERSIST"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  wenThm := ``WenCone.gfp_unfold.DaoliKernelV2Export.gfp_unfold
  daoThm := ``Dao.Core.Kernel.Fixpoint.gfpFixed
  daoFile := "formal/Dao/Core/Kernel/Fixpoint.lean"
  wenAnd := ``WenCone.gfp_unfold.DaoliKernelV2Export.And
  wenAndIntro := ``WenCone.gfp_unfold.DaoliKernelV2Export.And.intro
  wenAndLeft := ``WenCone.gfp_unfold.DaoliKernelV2Export.and_left
  wenAndRight := ``WenCone.gfp_unfold.DaoliKernelV2Export.and_right
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  entries := []
  grade := "c"
  relation := "weakening"
  specialised := "the Dao Iff is weakened to its → direction, whose left side Gfp F x becomes the premise hx; substitution S, F, x ↦ S, F, x"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "F" },
    { sort := "premise", index := 2, name := "hMono", entry := ``WenEntry.hMono },
    { sort := "carrier", index := 3, name := "x" },
    { sort := "premise", index := 4, name := "hx", entry := ``WenEntry.hx },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "F", glue := ``σF },
    { sort := "premise", index := 2, name := "hMono", entry := ``DaoEntry.hMono, glue := ``hMonoGlue },
    { sort := "carrier", index := 3, name := "x", glue := ``σx },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  dataBridges := GfpUnfold.dataBridges
  helpers := sharedHelpers
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao

#eval WenBridges.Guard.run spec `WenBridges.GfpFixed

end Unfold

/-! ## 大极敛 `gfp_fold`: the `←` direction -/

namespace Fold

open WenBridges.GfpFold

namespace WenEntry

def hMono (S : Type u) (F : (S → Prop) → S → Prop) : Prop :=
  WenCone.gfp_fold.DaoliKernelV2Export.MonotoneOp S F

def hfx (S : Type u) (F : (S → Prop) → S → Prop) (x : S) : Prop :=
  F (WenCone.gfp_fold.DaoliKernelV2Export.Gfp S F) x

def conclusion (S : Type u) (F : (S → Prop) → S → Prop) (x : S) : Prop :=
  WenCone.gfp_fold.DaoliKernelV2Export.Gfp S F x

end WenEntry

/-- Binder names are the Wen source's. -/
def WenStatement.{w} : Prop :=
  ∀ (S : Type w) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hfx : WenEntry.hfx S F x), WenEntry.conclusion S F x

theorem wenStatementIsExport : WenStatement.{u} :=
  @WenCone.gfp_fold.DaoliKernelV2Export.gfp_fold

def σS (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hfx : WenEntry.hfx S F x) : Type u := S
def σF (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hfx : WenEntry.hfx S F x) : (S → Prop) → S → Prop := F
def σx (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hfx : WenEntry.hfx S F x) : S := x

theorem hMonoGlue (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hfx : WenEntry.hfx S F x) :
    DaoEntry.hMono S F := (monoIff F).mp hMono

/-- The Wen conclusion from the Dao conclusion instance: `hfx` pushed to Dao's `Gfp` by the Wen
monotonicity premise, then the Dao `←` half, then back to Wen's `Gfp`. -/
theorem conclusionGlue (S : Type u) (F : (S → Prop) → S → Prop) (hMono : WenEntry.hMono S F) (x : S)
    (hfx : WenEntry.hfx S F x)
    (h : DaoEntry.conclusion S F x) :
    WenEntry.conclusion S F x :=
  (gfpIff F x).mpr
    (h.mpr (hMono (WenCone.gfp_fold.DaoliKernelV2Export.Gfp S F) (Dao.Core.Kernel.Fixpoint.Gfp F)
      (fun y hy => (gfpIff F y).mp hy) x hfx))


theorem wenFromDao : WenStatement.{u} :=
  fun S F hMono x hfx =>
    conclusionGlue S F hMono x hfx
      (@Dao.Core.Kernel.Fixpoint.gfpFixed (σS S F hMono x hfx) (σF S F hMono x hfx)
        (hMonoGlue S F hMono x hfx) (σx S F hMono x hfx))

open WenBridges.Guard in
def spec : Spec where
  id := "gfp_fold"
  wenZh := "大极敛"
  wenEn := "gfp_fold"
  wenUnit := "C2-PERSIST"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  wenThm := ``WenCone.gfp_fold.DaoliKernelV2Export.gfp_fold
  daoThm := ``Dao.Core.Kernel.Fixpoint.gfpFixed
  daoFile := "formal/Dao/Core/Kernel/Fixpoint.lean"
  wenAnd := ``WenCone.gfp_fold.DaoliKernelV2Export.And
  wenAndIntro := ``WenCone.gfp_fold.DaoliKernelV2Export.And.intro
  wenAndLeft := ``WenCone.gfp_fold.DaoliKernelV2Export.and_left
  wenAndRight := ``WenCone.gfp_fold.DaoliKernelV2Export.and_right
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  entries := []
  grade := "c"
  relation := "weakening"
  specialised := "the Dao Iff is weakened to its ← direction, whose left side F (Gfp F) x becomes the premise hfx; substitution S, F, x ↦ S, F, x"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "F" },
    { sort := "premise", index := 2, name := "hMono", entry := ``WenEntry.hMono },
    { sort := "carrier", index := 3, name := "x" },
    { sort := "premise", index := 4, name := "hfx", entry := ``WenEntry.hfx },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "F", glue := ``σF },
    { sort := "premise", index := 2, name := "hMono", entry := ``DaoEntry.hMono, glue := ``hMonoGlue },
    { sort := "carrier", index := 3, name := "x", glue := ``σx },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  dataBridges := GfpFold.dataBridges
  helpers := sharedHelpers
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao

#eval WenBridges.Guard.run spec `WenBridges.GfpFixed

end Fold

/-! ## The two Wen laws together give the Dao theorem back

Not a grade: a check that the pair loses nothing. `daoFromWenPair` states the Dao statement, uses
both Wen laws (each from its own cone) and not the Dao theorem. -/

theorem daoFromWenPair : DaoStatement.{u} :=
  fun S F hMono x =>
    ⟨fun hx =>
      hMono (WenCone.gfp_unfold.DaoliKernelV2Export.Gfp S F) (Dao.Core.Kernel.Fixpoint.Gfp F)
        (fun y hy => (GfpUnfold.gfpIff F y).mp hy) x
        (WenCone.gfp_unfold.DaoliKernelV2Export.gfp_unfold S F ((GfpUnfold.monoIff F).mpr hMono) x
          ((GfpUnfold.gfpIff F x).mpr hx)),
     fun hfx =>
      (GfpFold.gfpIff F x).mp
        (WenCone.gfp_fold.DaoliKernelV2Export.gfp_fold S F ((GfpFold.monoIff F).mpr hMono) x
          (hMono (Dao.Core.Kernel.Fixpoint.Gfp F) (WenCone.gfp_fold.DaoliKernelV2Export.Gfp S F)
            (fun y hy => (GfpFold.gfpIff F y).mpr hy) x hfx))⟩

#eval WenBridges.Guard.checkTransport ``daoFromWenPair ``DaoStatement ``Dao.Core.Kernel.Fixpoint.gfpFixed
  [``WenCone.gfp_unfold.DaoliKernelV2Export.gfp_unfold, ``WenCone.gfp_fold.DaoliKernelV2Export.gfp_fold]

#print axioms GfpUnfold.andIff
#print axioms GfpUnfold.existsIff
#print axioms GfpUnfold.monoIff
#print axioms GfpUnfold.gfpIff
#print axioms GfpFold.andIff
#print axioms GfpFold.existsIff
#print axioms GfpFold.monoIff
#print axioms GfpFold.gfpIff
#print axioms daoStatementIsDao
#print axioms Unfold.wenStatementIsExport
#print axioms Unfold.hMonoGlue
#print axioms Unfold.conclusionGlue
#print axioms Unfold.wenFromDao
#print axioms Fold.wenStatementIsExport
#print axioms Fold.hMonoGlue
#print axioms Fold.conclusionGlue
#print axioms Fold.wenFromDao
#print axioms daoFromWenPair

end WenBridges.GfpFixed
