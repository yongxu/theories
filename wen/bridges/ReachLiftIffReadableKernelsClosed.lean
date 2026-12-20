import WenBridges.Common
import Dao.Core.Kernel.JointKernel

/-!
达升判 and `Dao.Core.Kernel.JointKernel.reachLiftIffReadableKernelsClosed`. The only process action
witnesses the binary edge R. Both implications preserve the same observable predicate.
-/

namespace WenBridges.ReachLiftIffReadableKernelsClosed

open WenBridges Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Observation Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.JointKernel

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.reach_lift_iff_readable_kernels_closed.DaoliKernelV2Export renaming
  And → WAnd, Closed → WClosed, Eq → WEq,
  Exists → WExists, KerRel → WKerRel, ReachLift → WReachLift,
  Trace → WTrace, ViabilityKernel → WViabilityKernel, and_left → WAndLeft,
  and_right → WAndRight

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

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

theorem reachIff {S : Type u} (R : S → S → Prop) (s t : S) :
    WTrace S R s t ↔ Reach (PathReading.oneAction R) s t :=
  PathReading.reachIff (pathRules R) (PathReading.oneStep R) s t

private theorem kernelIff {S : Type u} (R : S → S → Prop) {G H : S → Prop}
    (g : ∀ x, G x ↔ H x) (s : S) :
    WViabilityKernel S R G s ↔ ViabilityKernel (PathReading.oneAction R) H s :=
  PathReading.kernelIff (reachIff R) g s

private theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

private theorem pairIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd a b ↔ c ∧ d :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ∧ d) (fun x y => ⟨ac.mp x, bd.mp y⟩) h,
   fun h => WAnd.intro _ _ (ac.mpr h.1) (bd.mpr h.2)⟩

theorem liftIff {S : Type u} {O : Type w} (R : S → S → Prop) (q : S → O) :
    WReachLift S O R q ↔ ReachLift (PathReading.oneAction R) q :=
  forallCongr fun s => forallCongr fun t => impCongr (eqIff _ _)
    (forallCongr fun y => impCongr (reachIff R t y)
      (existsIff fun x => pairIff (reachIff R s x) (eqIff _ _)))

namespace WenEntry

def conclusion (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Prop :=
  (WReachLift S O R q) ⇔ᵂ
    (∀ g : O → Prop, WClosed S (WKerRel S O q) (WViabilityKernel S R (fun a => g (q a))))

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (S : Type i) (O : Type j) (R : S → S → Prop) (q : S → O),
    WenEntry.conclusion S O R q

theorem wenStatementIsExport : WenStatement.{u, w} :=
  @WenCone.reach_lift_iff_readable_kernels_closed.DaoliKernelV2Export.reach_lift_iff_readable_kernels_closed

namespace DaoEntry

def conclusion (S : Type u) (A : Type v) (O : Type w) (P : Process S A) (q : S → O) : Prop :=
  ReachLift P q ↔ ∀ g : O → Prop, Closed (fun a b => q a = q b) (ViabilityKernel P (fun s => g (q s)))

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (P : Process S A) (q : S → O),
    DaoEntry.conclusion S A O P q

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.JointKernel.reachLiftIffReadableKernelsClosed

/-! The substitutions and glue take the full Wen telescope. -/

def σS (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Type u := S

def σA (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Type := Unit

def σO (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Type w := O

def σP (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : Process S Unit := PathReading.oneAction R

def σq (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O) : S → O := q

theorem conclusionGlue (S : Type u) (O : Type w) (R : S → S → Prop) (q : S → O)
    (h : DaoEntry.conclusion S Unit O (PathReading.oneAction R) q) :
    WenEntry.conclusion S O R q := by
  have closed (g : O → Prop) :
      WClosed S (WKerRel S O q) (WViabilityKernel S R (fun x => g (q x))) ↔
      Closed (fun a b => q a = q b) (ViabilityKernel (PathReading.oneAction R) (fun x => g (q x))) :=
    forallCongr fun x => impCongr (kernelIff R (fun y => iffRefl (g (q y))) x)
      (forallCongr fun y => impCongr (eqIff _ _) (kernelIff R (fun z => iffRefl (g (q z))) y))
  exact WAnd.intro _ _ (fun l g => (closed g).mpr (h.mp ((liftIff R q).mp l) g))
    (fun c => (liftIff R q).mpr (h.mpr (fun g => (closed g).mp (c g))))

theorem wenFromDao : WenStatement.{u, w} :=
  fun S O R q => conclusionGlue S O R q
    (@Dao.Core.Kernel.JointKernel.reachLiftIffReadableKernelsClosed (σS S O R q) (σA S O R q) (σO S O R q) (σP S O R q) (σq S O R q))

open WenBridges.Guard in
def spec : Spec where
  id := "reach_lift_iff_readable_kernels_closed"
  wenZh := "达升判"
  wenEn := "reach_lift_iff_readable_kernels_closed"
  wenUnit := "C2-JOINT"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/JointKernel.lean"
  wenThm := ``WenCone.reach_lift_iff_readable_kernels_closed.DaoliKernelV2Export.reach_lift_iff_readable_kernels_closed
  daoThm := ``Dao.Core.Kernel.JointKernel.reachLiftIffReadableKernelsClosed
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
  specialised := "The only process action witnesses the binary edge R. Both implications preserve the same observable predicate."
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
    (``WEq, ``Eq, ``eqIff),
    (``WReachLift, ``ReachLift, ``liftIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.ReachLiftIffReadableKernelsClosed

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.ReachLiftIffReadableKernelsClosed
