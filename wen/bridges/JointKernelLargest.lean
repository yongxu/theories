import WenBridges.Common
import Dao.Core.Kernel.JointKernel

/-!
合核极 and `Dao.Core.Kernel.JointKernel.jointKernelLargest`. The unlabelled relation R is the step of the
single-action process. The Dao certificate packages containment and closure.
-/

namespace WenBridges.JointKernelLargest

open WenBridges Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Observation Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.JointKernel

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.joint_kernel_largest.DaoliKernelV2Export renaming
  Closed → WClosed, Eq → WEq, JointKernel → WJointKernel,
  KerRel → WKerRel, Or → WOr, Trace → WTrace,
  with_jumps → WWithJumps

private theorem pathRules {S : Type u} (R : S → S → Prop) :
    PathReading.Rules R (WTrace S R) where
  nil x := WTrace.nil S R x
  snoc h e := WTrace.step S R _ _ _ h e
  carry := by
    intro x y h K hx step
    induction h with
    | nil => exact hx
    | step _ _ _ e ih => exact step _ _ ih e

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

theorem orReading {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) : WOr a b ↔ (c ∨ d) :=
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

namespace WenEntry

def hW (S : Type u) (G : S → Prop) (C : S → Prop) : Prop :=
  ∀ x, C x → G x

def hCl (S : Type u) (R : S → S → Prop) (C : S → Prop) : Prop :=
  WClosed S R C

def hF (S : Type u) (O : Type w) (q : S → O) (C : S → Prop) : Prop :=
  WClosed S (WKerRel S O q) C

def hs (S : Type u) (C : S → Prop) (s : S) : Prop :=
  C s

def conclusion (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  WJointKernel S O R q G s

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (S : Type i) (O : Type j) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s),
    WenEntry.conclusion S O R q G s

theorem wenStatementIsExport : WenStatement.{u, w} :=
  @WenCone.joint_kernel_largest.DaoliKernelV2Export.joint_kernel_largest

namespace DaoEntry

def cert (S : Type u) (A : Type v) (P : Process S A) (G : S → Prop) (K : S → Prop) : Prop :=
  ViabilityCert P G K

def hCl (S : Type u) (O : Type w) (q : S → O) (K : S → Prop) : Prop :=
  Closed (fun a b => q a = q b) K

def hs (S : Type u) (K : S → Prop) (s : S) : Prop :=
  K s

def conclusion (S : Type u) (A : Type v) (O : Type w) (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  JointKernel P q G s

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (P : Process S A) (q : S → O) (G : S → Prop) (K : S → Prop)
    (cert : DaoEntry.cert S A P G K) (hCl : DaoEntry.hCl S O q K) (s : S) (hs : DaoEntry.hs S K s),
    DaoEntry.conclusion S A O P q G s

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.JointKernel.jointKernelLargest

/-! The substitutions and glue take the full Wen telescope. -/

def σS (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : Type u := S

def σA (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : Type := Unit

def σO (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : Type w := O

def σP (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : Process S Unit := PathReading.oneAction R

def σq (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : S → O := q

def σG (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : S → Prop := G

def σK (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : S → Prop := C

def σs (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : S := s

theorem certGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : DaoEntry.cert S Unit (PathReading.oneAction R) G C :=
  ⟨hW, fun x _ y e hx => hCl x hx y e⟩

theorem hClGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : DaoEntry.hCl S O q C :=
  fun x hx y e => hF x hx y ((eqIff _ _).mpr e)

theorem hsGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s) : DaoEntry.hs S C s :=
  hs

theorem conclusionGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) (G : S → Prop) (C : S → Prop)
    (hW : WenEntry.hW S G C) (hCl : WenEntry.hCl S R C) (hF : WenEntry.hF S O q C) (s : S)
    (hs : WenEntry.hs S C s)
    (h : DaoEntry.conclusion S Unit O (PathReading.oneAction R) q G s) :
    WenEntry.conclusion S O R q G s := (jointIff R (PathReading.oneAction R) q (PathReading.oneStep R) (fun x => iffRefl (G x)) s).mpr h

theorem wenFromDao : WenStatement.{u, w} :=
  fun S O R q G C hW hCl hF s hs => conclusionGlue S O R q G C hW hCl hF s hs
    (@Dao.Core.Kernel.JointKernel.jointKernelLargest (σS S O R q G C hW hCl hF s hs) (σA S O R q G C hW hCl hF s hs) (σO S O R q G C hW hCl hF s hs)
    (σP S O R q G C hW hCl hF s hs) (σq S O R q G C hW hCl hF s hs) (σG S O R q G C hW hCl hF s hs)
    (σK S O R q G C hW hCl hF s hs) (certGlue S O R q G C hW hCl hF s hs)
    (hClGlue S O R q G C hW hCl hF s hs) (σs S O R q G C hW hCl hF s hs)
    (hsGlue S O R q G C hW hCl hF s hs))

open WenBridges.Guard in
def spec : Spec where
  id := "joint_kernel_largest"
  wenZh := "合核极"
  wenEn := "joint_kernel_largest"
  wenUnit := "C2-JOINT"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/JointKernel.lean"
  wenThm := ``WenCone.joint_kernel_largest.DaoliKernelV2Export.joint_kernel_largest
  daoThm := ``Dao.Core.Kernel.JointKernel.jointKernelLargest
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
  specialised := "The unlabelled relation R is the step of the single-action process. The Dao certificate packages containment and closure."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "O" },
    { sort := "carrier", index := 2, name := "R" },
    { sort := "carrier", index := 3, name := "q" },
    { sort := "carrier", index := 4, name := "G" },
    { sort := "carrier", index := 5, name := "C" },
    { sort := "premise", index := 6, name := "hW", entry := ``WenEntry.hW },
    { sort := "premise", index := 7, name := "hCl", entry := ``WenEntry.hCl },
    { sort := "premise", index := 8, name := "hF", entry := ``WenEntry.hF },
    { sort := "carrier", index := 9, name := "s" },
    { sort := "premise", index := 10, name := "hs", entry := ``WenEntry.hs },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "A", glue := ``σA },
    { sort := "carrier", index := 2, name := "O", glue := ``σO },
    { sort := "carrier", index := 3, name := "P", glue := ``σP },
    { sort := "carrier", index := 4, name := "q", glue := ``σq },
    { sort := "carrier", index := 5, name := "G", glue := ``σG },
    { sort := "carrier", index := 6, name := "K", glue := ``σK },
    { sort := "premise", index := 7, name := "cert", entry := ``DaoEntry.cert, glue := ``certGlue },
    { sort := "premise", index := 8, name := "hCl", entry := ``DaoEntry.hCl, glue := ``hClGlue },
    { sort := "carrier", index := 9, name := "s", glue := ``σs },
    { sort := "premise", index := 10, name := "a._@._internal._hyg.0", entry := ``DaoEntry.hs, glue := ``hsGlue },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WOr, ``Or, ``orReading),
    (``WEq, ``Eq, ``eqIff),
    (``WJointKernel, ``JointKernel, ``jointIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.JointKernelLargest

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.JointKernelLargest
