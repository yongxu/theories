import WenBridges.Common
import Dao.Core.Kernel.Fixpoint

/-!
存核即证 and `Dao.Core.Kernel.Fixpoint.kernelIffCert`. The binary relation R is the step of a process
with one action. Each direction uses the corresponding Dao implication.
-/

namespace WenBridges.KernelIffCert

open WenBridges Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Unfolding

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.kernel_iff_cert.DaoliKernelV2Export renaming
  And → WAnd, Exists → WExists, Trace → WTrace,
  ViabilityCert → WViabilityCert, ViabilityKernel → WViabilityKernel, and_left → WAndLeft,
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

theorem reachIff {S : Type u} (R : S → S → Prop) (s t : S) :
    WTrace S R s t ↔ Reach (PathReading.oneAction R) s t :=
  PathReading.reachIff (pathRules R) (PathReading.oneStep R) s t

theorem kernelIff {S : Type u} (R : S → S → Prop) {G H : S → Prop}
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

theorem certIff {S : Type u} (R : S → S → Prop) (G K : S → Prop) :
    WViabilityCert S R G K ↔ ViabilityCert (PathReading.oneAction R) G K := by
  constructor
  · exact fun h => WAnd.rec (motive := fun _ => ViabilityCert (PathReading.oneAction R) G K)
      (fun within closed => ⟨within, fun x _ y step hx => closed x hx y step⟩) h
  · exact fun c => WAnd.intro _ _ c.within (fun x hx y edge => c.closed x () y edge hx)

private theorem witnessIff {S : Type u} (R : S → S → Prop) (G : S → Prop) (s : S) :
    WExists (S → Prop) (fun K => WAnd (K s) (WViabilityCert S R G K)) ↔
      ∃ K : S → Prop, K s ∧ ViabilityCert (PathReading.oneAction R) G K :=
  existsIff fun K => pairIff (iffRefl (K s)) (certIff R G K)

namespace WenEntry

def conclusion (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S) : Prop :=
  (WViabilityKernel S R G s) ⇔ᵂ
    (WExists (S → Prop) (fun K => WAnd (K s) (WViabilityCert S R G K)))

end WenEntry

def WenStatement.{i} : Prop :=
  ∀ (S : Type i) (R : S → S → Prop) (G : S → Prop) (s : S),
    WenEntry.conclusion S R G s

theorem wenStatementIsExport : WenStatement.{u} :=
  @WenCone.kernel_iff_cert.DaoliKernelV2Export.kernel_iff_cert

namespace DaoEntry

def conclusion (S : Type u) (A : Type v) (P : Process S A) (guard : S → Prop) (s : S) : Prop :=
  ViabilityKernel P guard s ↔ ∃ K : S → Prop, K s ∧ ViabilityCert P guard K

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (S : Type i) (A : Type j) (P : Process S A) (guard : S → Prop) (s : S),
    DaoEntry.conclusion S A P guard s

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Fixpoint.kernelIffCert

/-! The substitutions and glue take the full Wen telescope. -/

def σS (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S) : Type u := S

def σA (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S) : Type := Unit

def σP (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S) : Process S Unit := PathReading.oneAction R

def σguard (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S) : S → Prop := G

def σs (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S) : S := s

theorem conclusionGlue (S : Type u) (R : S → S → Prop) (G : S → Prop) (s : S)
    (h : DaoEntry.conclusion S Unit (PathReading.oneAction R) G s) :
    WenEntry.conclusion S R G s := by
  let left := kernelIff R (fun x => iffRefl (G x)) s
  let right := witnessIff R G s
  exact WAnd.intro _ _ (fun k => right.mpr (h.mp (left.mp k)))
    (fun w => left.mpr (h.mpr (right.mp w)))

theorem wenFromDao : WenStatement.{u} :=
  fun S R G s => conclusionGlue S R G s
    (@Dao.Core.Kernel.Fixpoint.kernelIffCert (σS S R G s) (σA S R G s) (σP S R G s) (σguard S R G s) (σs S R G s))

open WenBridges.Guard in
def spec : Spec where
  id := "kernel_iff_cert"
  wenZh := "存核即证"
  wenEn := "kernel_iff_cert"
  wenUnit := "C2-PERSIST"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Fixpoint.lean"
  wenThm := ``WenCone.kernel_iff_cert.DaoliKernelV2Export.kernel_iff_cert
  daoThm := ``Dao.Core.Kernel.Fixpoint.kernelIffCert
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
  specialised := "The binary relation R is the step of a process with one action. Each direction uses the corresponding Dao implication."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "R" },
    { sort := "carrier", index := 2, name := "G" },
    { sort := "carrier", index := 3, name := "s" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "A", glue := ``σA },
    { sort := "carrier", index := 2, name := "P", glue := ``σP },
    { sort := "carrier", index := 3, name := "guard", glue := ``σguard },
    { sort := "carrier", index := 4, name := "s", glue := ``σs },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WTrace, ``Reach, ``reachIff),
    (``WViabilityKernel, ``ViabilityKernel, ``kernelIff),
    (``WViabilityCert, ``ViabilityCert, ``certIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.KernelIffCert

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.KernelIffCert
