import WenBridges.Common
import Dao.Core.Kernel.Unit

/-!
身极 and `Dao.Core.Kernel.Unit.Triple.bodyLargest`. Build the Dao triple from the three Wen projections.
Containment and step closure form its viability certificate.
-/

namespace WenBridges.TripleBodyLargest

open WenBridges Dao.Core.Kernel.Fixpoint Dao.Core.Kernel.Observation Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Unit

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.triple_body_largest.DaoliKernelV2Export renaming
  And → WAnd, Closed → WClosed, Eq → WEq,
  Exists → WExists, JointKernel → WJointKernel, KerRel → WKerRel,
  Or → WOr, Trace → WTrace, Triple → WTriple,
  step_rel → WStepRel, triple_body → WTripleBody, triple_guard → WTripleGuard,
  triple_live_guard → WTripleLiveGuard, triple_proc → WTripleProc, triple_window → WTripleWindow,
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

private theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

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

private theorem existsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WExists α p ↔ ∃ x, q x :=
  ⟨fun h => WExists.rec (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ => WExists.intro α p x ((e x).mpr hx)⟩

private theorem pairIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WAnd a b ↔ c ∧ d :=
  ⟨fun h => WAnd.rec (motive := fun _ => c ∧ d) (fun x y => ⟨ac.mp x, bd.mp y⟩) h,
   fun h => WAnd.intro _ _ (ac.mpr h.1) (bd.mpr h.2)⟩

private def tripleOf {S : Type u} {A : Type v} {O : Type w} (T : WTriple S A O) :
    Dao.Core.Kernel.Unit.Triple S A O :=
  ⟨⟨WTripleProc S A O T⟩, WTripleWindow S A O T, WTripleGuard S A O T⟩

theorem liveIff {S : Type u} {A : Type v} {O : Type w} (T : WTriple S A O) (x : S) :
    WTripleLiveGuard S A O T x ↔ (tripleOf T).liveGuard x := by
  apply pairIff (iffRefl _)
  constructor
  · exact fun h => WExists.rec (motive := fun _ => Dao.Core.Kernel.JointKernel.CanStep (tripleOf T).proc x)
      (fun y ha => WExists.rec (motive := fun _ => Dao.Core.Kernel.JointKernel.CanStep (tripleOf T).proc x)
        (fun a e => ⟨a, y, e⟩) ha) h
  · exact fun ⟨a, y, he⟩ => WExists.intro _ _ y (WExists.intro _ _ a he)

namespace WenEntry

def hW (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop) : Prop :=
  ∀ x, C x → WTripleLiveGuard S A O T x

def hCl (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop) : Prop :=
  WClosed S (WStepRel S A (WTripleProc S A O T)) C

def hF (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop) : Prop :=
  WClosed S (WKerRel S O (WTripleWindow S A O T)) C

def hs (S : Type u) (C : S → Prop) (s : S) : Prop :=
  C s

def conclusion (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (s : S) : Prop :=
  WTripleBody S A O T s

end WenEntry

def WenStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s),
    WenEntry.conclusion S A O T s

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @WenCone.triple_body_largest.DaoliKernelV2Export.triple_body_largest

namespace DaoEntry

def cert (S : Type u) (A : Type v) (O : Type w) (T : Triple S A O) (K : S → Prop) : Prop :=
  ViabilityCert T.proc T.liveGuard K

def hCl (S : Type u) (A : Type v) (O : Type w) (T : Triple S A O) (K : S → Prop) : Prop :=
  Closed (fun a b => T.window a = T.window b) K

def hs (S : Type u) (K : S → Prop) (s : S) : Prop :=
  K s

def conclusion (S : Type u) (A : Type v) (O : Type w) (T : Triple S A O) (s : S) : Prop :=
  T.body s

end DaoEntry

def DaoStatement.{i, j, k} : Prop :=
  ∀ (S : Type i) (A : Type j) (O : Type k) (T : Triple S A O) (K : S → Prop)
    (cert : DaoEntry.cert S A O T K) (hCl : DaoEntry.hCl S A O T K) (s : S) (hs : DaoEntry.hs S K s),
    DaoEntry.conclusion S A O T s

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.Unit.Triple.bodyLargest

/-! The substitutions and glue take the full Wen telescope. -/

def σS (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : Type u := S

def σA (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : Type v := A

def σO (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : Type w := O

def σT (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : Triple S A O := tripleOf T

def σK (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : S → Prop := C

def σs (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : S := s

theorem certGlue (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : DaoEntry.cert S A O (tripleOf T) C :=
  ⟨fun x hx => (liveIff T x).mp (hW x hx),
   fun x a y e hx => hCl x hx y (WExists.intro _ _ a e)⟩

theorem hClGlue (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : DaoEntry.hCl S A O (tripleOf T) C :=
  fun x hx y e => hF x hx y ((eqIff _ _).mpr e)

theorem hsGlue (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s) : DaoEntry.hs S C s :=
  hs

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w) (T : WTriple S A O) (C : S → Prop)
    (hW : WenEntry.hW S A O T C) (hCl : WenEntry.hCl S A O T C) (hF : WenEntry.hF S A O T C) (s : S)
    (hs : WenEntry.hs S C s)
    (h : DaoEntry.conclusion S A O (tripleOf T) s) :
    WenEntry.conclusion S A O T s := (jointIff _ (tripleOf T).proc (tripleOf T).window
    (fun _ _ => existsIff (fun _ => iffRefl _)) (liveIff T) s).mpr h

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O T C hW hCl hF s hs => conclusionGlue S A O T C hW hCl hF s hs
    (@Dao.Core.Kernel.Unit.Triple.bodyLargest (σS S A O T C hW hCl hF s hs) (σA S A O T C hW hCl hF s hs) (σO S A O T C hW hCl hF s hs)
    (σT S A O T C hW hCl hF s hs) (σK S A O T C hW hCl hF s hs) (certGlue S A O T C hW hCl hF s hs)
    (hClGlue S A O T C hW hCl hF s hs) (σs S A O T C hW hCl hF s hs) (hsGlue S A O T C hW hCl hF s hs))

open WenBridges.Guard in
def spec : Spec where
  id := "triple_body_largest"
  wenZh := "身极"
  wenEn := "triple_body_largest"
  wenUnit := "C3-UNIT"
  wenFile := "wen/wen-native/02_c2_emergence_and_genesis.wenz"
  wenCoreFile := "wen/wen-core/02_c2_emergence_and_genesis.wenc"
  daoFile := "formal/Dao/Core/Kernel/Unit.lean"
  wenThm := ``WenCone.triple_body_largest.DaoliKernelV2Export.triple_body_largest
  daoThm := ``Dao.Core.Kernel.Unit.Triple.bodyLargest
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
  specialised := "Build the Dao triple from the three Wen projections. Containment and step closure form its viability certificate."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "T" },
    { sort := "carrier", index := 4, name := "C" },
    { sort := "premise", index := 5, name := "hW", entry := ``WenEntry.hW },
    { sort := "premise", index := 6, name := "hCl", entry := ``WenEntry.hCl },
    { sort := "premise", index := 7, name := "hF", entry := ``WenEntry.hF },
    { sort := "carrier", index := 8, name := "s" },
    { sort := "premise", index := 9, name := "hs", entry := ``WenEntry.hs },
    { sort := "conclusion", index := 10, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``σS },
    { sort := "carrier", index := 1, name := "A", glue := ``σA },
    { sort := "carrier", index := 2, name := "O", glue := ``σO },
    { sort := "carrier", index := 3, name := "T", glue := ``σT },
    { sort := "carrier", index := 4, name := "K", glue := ``σK },
    { sort := "premise", index := 5, name := "cert", entry := ``DaoEntry.cert, glue := ``certGlue },
    { sort := "premise", index := 6, name := "hCl", entry := ``DaoEntry.hCl, glue := ``hClGlue },
    { sort := "carrier", index := 7, name := "s", glue := ``σs },
    { sort := "premise", index := 8, name := "a._@._internal._hyg.0", entry := ``DaoEntry.hs, glue := ``hsGlue },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WTripleLiveGuard, ``Dao.Core.Kernel.Unit.Triple.liveGuard, ``liveIff),
    (``WJointKernel, ``Dao.Core.Kernel.JointKernel.JointKernel, ``jointIff)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.TripleBodyLargest

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.TripleBodyLargest
