import WenBridges.Common
import Dao.Core.Kernel.JointKernel

/-!
四层 and `Dao.Core.Kernel.JointKernel.fourLevels`. The Dao process has one action with step R. The three
implications are transported separately.
-/

namespace WenBridges.FourLevels

open WenBridges Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.JointKernel

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.four_levels.DaoliKernelV2Export renaming
  And → WAnd, Eq → WEq, JointKernel → WJointKernel,
  KnowsAlways → WKnowsAlways, Or → WOr, Trace → WTrace,
  ViabilityKernel → WViabilityKernel, with_jumps → WWithJumps

private theorem pathRules {S : Type u} (R : S → S → Prop) :
    PathReading.Rules R (WTrace S R) where
  nil x := WTrace.nil S R x
  snoc h e := WTrace.step S R _ _ _ h e
  carry := by
    intro x y h K hx step
    induction h with
    | nil => exact hx
    | step _ _ _ e ih => exact step _ _ ih e

private theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

theorem reachIff {S : Type u} (R : S → S → Prop) (s t : S) :
    WTrace S R s t ↔ Reach (PathReading.oneAction R) s t :=
  PathReading.reachIff (pathRules R) (PathReading.oneStep R) s t

theorem kernelIff {S : Type u} (R : S → S → Prop) {G H : S → Prop}
    (g : ∀ x, G x ↔ H x) (s : S) :
    WViabilityKernel S R G s ↔ ViabilityKernel (PathReading.oneAction R) H s :=
  PathReading.kernelIff (reachIff R) g s

private theorem orReading {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) : WOr a b ↔ (c ∨ d) :=
  ⟨fun h => WOr.rec (motive := fun _ => c ∨ d) (fun x => Or.inl (ac.mp x)) (fun y => Or.inr (bd.mp y)) h,
   fun h => Or.rec (motive := fun _ => WOr a b)
      (fun x => WOr.inl _ _ (ac.mpr x)) (fun y => WOr.inr _ _ (bd.mpr y)) h⟩

theorem jointIff {S : Type u} {O : Type w} {A : Type v}
    (R : S → S → Prop) (P : Process S A) (q : S → O)
    (edges : ∀ x y, R x y ↔ ∃ a, P.step x a y) {G H : S → Prop}
    (guards : ∀ x, G x ↔ H x) (s : S) : WJointKernel S O R q G s ↔
      Dao.Core.Kernel.JointKernel.JointKernel P q H s := by
  apply PathReading.kernelIff (PathReading.reachIff (pathRules (WWithJumps S O R q)) _) guards
  intro x y
  exact iffTrans (orReading (edges x y) (eqIff (q x) (q y))) (PathReading.jumpStep P q x y)

theorem knowsIff {S : Type u} {O : Type w} (R : S → S → Prop) (q : S → O)
    (G : S → Prop) (s : S) : WKnowsAlways S O R q G s ↔
      Dao.Core.Kernel.JointKernel.KnowsAlways (PathReading.oneAction R) q G s :=
  forallCongr fun t => impCongr (eqIff (q s) (q t)) (kernelIff R (fun x => iffRefl (G x)) t)

namespace WenEntry

def conclusion (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  WAnd (WJointKernel S O R q G s → WViabilityKernel S R (WKnowsAlways S O R q G) s) (WAnd (WViabilityKernel S R (WKnowsAlways S O R q G) s → WKnowsAlways S O R q G s) (WKnowsAlways S O R q G s → WViabilityKernel S R G s))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (S : Type i) (O : Type j) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S),
    WenEntry.conclusion S O R q G s

theorem wenStatementIsExport : WenStatement.{u, w} :=
  @WenCone.four_levels.DaoliKernelV2Export.four_levels

namespace DaoEntry

def conclusion (S : Type u) (A : Type v) (O : Type w) (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  (JointKernel P q G s → ViabilityKernel P (KnowsAlways P q G) s) ∧
    (ViabilityKernel P (KnowsAlways P q G) s → KnowsAlways P q G s) ∧ (KnowsAlways P q G s → ViabilityKernel P G s)

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (P : Process S A) (q : S → O) (G : S → Prop) (s : S),
    DaoEntry.conclusion S A O P q G s

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.JointKernel.fourLevels

/-! The substitutions and glue take the full Wen telescope. -/

def σS (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : Type u := S

def σA (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : Type := Unit

def σO (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : Type w := O

def σP (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop)
    (s : S) : Process S Unit := PathReading.oneAction R

def σq (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : S → O := q

def σG (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : S → Prop := G

def σs (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : S := s

theorem conclusionGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S)
    (h : DaoEntry.conclusion S Unit O (PathReading.oneAction R) q G s) :
    WenEntry.conclusion S O R q G s := by
  let j := jointIff R (PathReading.oneAction R) q (PathReading.oneStep R) (fun x => iffRefl (G x)) s
  let k := kernelIff R (knowsIff R q G) s
  let n := knowsIff R q G s
  exact WAnd.intro _ _ (fun a => k.mpr (h.1 (j.mp a)))
    (WAnd.intro _ _ (fun a => n.mpr (h.2.1 (k.mp a)))
      (fun a => (kernelIff R (fun x => iffRefl (G x)) s).mpr (h.2.2 (n.mp a))))

theorem wenFromDao : WenStatement.{u, w} :=
  fun S O R q G s => conclusionGlue S O R q G s
    (@Dao.Core.Kernel.JointKernel.fourLevels (σS S O R q G s) (σA S O R q G s) (σO S O R q G s) (σP S O R q G s) (σq S O R q G s) (σG S O R q G s)
    (σs S O R q G s))

open WenBridges.Guard in
def spec : Spec where
  id := "four_levels"
  wenZh := "四层"
  wenEn := "four_levels"
  wenUnit := "C2-JOINT"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/JointKernel.lean"
  wenThm := ``WenCone.four_levels.DaoliKernelV2Export.four_levels
  daoThm := ``Dao.Core.Kernel.JointKernel.fourLevels
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``And.left
  wenAndRight := ``And.right
  grade := "c"
  relation := "instance"
  specialised := "The Dao process has one action with step R. The three implications are transported separately."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "O" },
    { sort := "carrier", index := 2, name := "R" },
    { sort := "carrier", index := 3, name := "q" },
    { sort := "carrier", index := 4, name := "G" },
    { sort := "carrier", index := 5, name := "s" },
    { sort := "conclusion", index := 6, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "A", glue := ``σA },
    { sort := "carrier", index := 2, name := "O", glue := ``σO },
    { sort := "carrier", index := 3, name := "P", glue := ``σP },
    { sort := "carrier", index := 4, name := "q", glue := ``σq },
    { sort := "carrier", index := 5, name := "G", glue := ``σG },
    { sort := "carrier", index := 6, name := "s", glue := ``σs },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WTrace, ``Reach, ``reachIff),
    (``WJointKernel, ``JointKernel, ``jointIff),
    (``WKnowsAlways, ``KnowsAlways, ``knowsIff),
    (``WViabilityKernel, ``ViabilityKernel, ``kernelIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.FourLevels

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.FourLevels
