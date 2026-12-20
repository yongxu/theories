import WenBridges.Common
import Dao.Core.Kernel.JointKernel

/-!
忆升判 and `Dao.Core.Kernel.JointKernel.knowsAlwaysIsJointIff`. Recall and joint reach are read on the
one-action process at R, for every guard and state.
-/

namespace WenBridges.KnowsAlwaysIsJointIff

open WenBridges Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.JointKernel

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.knows_always_is_joint_iff.DaoliKernelV2Export renaming
  And → WAnd, Eq → WEq, Exists → WExists,
  JointKernel → WJointKernel, KnowsAlways → WKnowsAlways, Or → WOr,
  RecallLift → WRecallLift, Trace → WTrace, ViabilityKernel → WViabilityKernel,
  and_left → WAndLeft, and_right → WAndRight, with_jumps → WWithJumps

/-- Wen encodes the two implications as a pair. -/
local notation:25 a:26 " ⇔ᵂ " b:26 => WAnd (a → b) (b → a)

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

private theorem kernelIff {S : Type u} (R : S → S → Prop) {G H : S → Prop}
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

private theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

private theorem pairIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd a b ↔ c ∧ d :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ∧ d) (fun x y => ⟨ac.mp x, bd.mp y⟩) h,
   fun h => WAnd.intro _ _ (ac.mpr h.1) (bd.mpr h.2)⟩

theorem recallIff {S : Type u} {O : Type w} (R : S → S → Prop) (q : S → O) :
    WRecallLift S O R q ↔ RecallLift (PathReading.oneAction R) q :=
  forallCongr fun s => forallCongr fun x => forallCongr fun y =>
    impCongr (reachIff R s x) (impCongr (eqIff _ _)
      (existsIff fun t => pairIff (eqIff _ _) (reachIff R t y)))

namespace WenEntry

def conclusion (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Prop :=
  (WRecallLift S O R q) ⇔ᵂ
    (∀ (G : S → Prop) (s : S), WKnowsAlways S O R q G s → WJointKernel S O R q G s)

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (S : Type i) (O : Type j) (R : S → S → Prop) (q : S → O),
    WenEntry.conclusion S O R q

theorem wenStatementIsExport : WenStatement.{u, w} :=
  @WenCone.knows_always_is_joint_iff.DaoliKernelV2Export.knows_always_is_joint_iff

namespace DaoEntry

def conclusion (S : Type u) (A : Type v) (O : Type w) (P : Process S A) (q : S → O) : Prop :=
  RecallLift P q ↔ ∀ (G : S → Prop) (s : S), KnowsAlways P q G s → JointKernel P q G s

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (P : Process S A) (q : S → O),
    DaoEntry.conclusion S A O P q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.JointKernel.knowsAlwaysIsJointIff

/-! The substitutions and glue take the full Wen telescope. -/

def σS (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Type u := S

def σA (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Type := Unit

def σO (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Type w := O

def σP (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Process S Unit := PathReading.oneAction R

def σq (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : S → O := q

theorem conclusionGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O)
    (h : DaoEntry.conclusion S Unit O (PathReading.oneAction R) q) :
    WenEntry.conclusion S O R q := by
  have incl (G : S → Prop) (s : S) :=
    impCongr (knowsIff R q G s)
      (jointIff R (PathReading.oneAction R) q (PathReading.oneStep R) (fun x => iffRefl (G x)) s)
  exact WAnd.intro _ _ (fun l G s => (incl G s).mpr (h.mp ((recallIff R q).mp l) G s))
    (fun c => (recallIff R q).mpr (h.mpr (fun G s => (incl G s).mp (c G s))))

theorem wenFromDao : WenStatement.{u, w} :=
  fun S O R q => conclusionGlue S O R q
    (@Dao.Core.Kernel.JointKernel.knowsAlwaysIsJointIff (σS S O R q) (σA S O R q) (σO S O R q) (σP S O R q) (σq S O R q))

open WenBridges.Guard in
def spec : Spec where
  id := "knows_always_is_joint_iff"
  wenZh := "忆升判"
  wenEn := "knows_always_is_joint_iff"
  wenUnit := "C2-JOINT"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/JointKernel.lean"
  wenThm := ``WenCone.knows_always_is_joint_iff.DaoliKernelV2Export.knows_always_is_joint_iff
  daoThm := ``Dao.Core.Kernel.JointKernel.knowsAlwaysIsJointIff
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  wenAnd := ``WAnd
  wenAndIntro := ``WAnd.intro
  wenAndLeft := ``WAndLeft
  wenAndRight := ``WAndRight
  grade := "c"
  relation := "instance"
  specialised := "Recall and joint reach are read on the one-action process at R, for every guard and state."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "O" },
    { sort := "carrier", index := 2, name := "R" },
    { sort := "carrier", index := 3, name := "q" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "A", glue := ``σA },
    { sort := "carrier", index := 2, name := "O", glue := ``σO },
    { sort := "carrier", index := 3, name := "P", glue := ``σP },
    { sort := "carrier", index := 4, name := "q", glue := ``σq },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WTrace, ``Reach, ``reachIff),
    (``WRecallLift, ``RecallLift, ``recallIff),
    (``WJointKernel, ``JointKernel, ``jointIff),
    (``WKnowsAlways, ``KnowsAlways, ``knowsIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.KnowsAlwaysIsJointIff

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.KnowsAlwaysIsJointIff
