import WenBridges.General.Common
import Dao.Core.Kernel.BeliefFilter

set_option genInjectivity false

/-!
# General Bridges: `canon_05_shengsheng_boundary.gwen` ↔ `Dao.Core.Kernel.BeliefFilter`

Three strict zero-axiom (`#[]`), bidirectionally verified (`direction: both`, grade `c`)
bridges connecting pure-`理` belief-filtering laws to `Dao.Core.Kernel.BeliefFilter`:

1. `信前推含即前件|bf_post_sub_iff_pre` ↔
   `Dao.Core.Kernel.BeliefFilter.beliefForwardPostSubIffPre`
2. `无损史充要|bf_history_lossless_iff` ↔
   `Dao.Core.Kernel.BeliefFilter.historyLosslessIff`
3. `最粗探针分分裂|bf_coarsest_probe_separates_split` ↔
   `Dao.Core.Kernel.BeliefFilter.coarsestProbeSeparatesSplit`

Zero `propext`, `funext`, `Classical.choice`, `Quot.sound`, `simp`, or `sorry`.
-/

namespace WenBridges.General.BeliefFilter

open WenBridges.General

universe u v w z

/-! ## 1. `信前推含即前件|bf_post_sub_iff_pre` ↔ `BeliefFilter.beliefForwardPostSubIffPre` -/

namespace PostSubIffPreBridge

open WenCone.bf_post_sub_iff_pre
open Dao.Core.Kernel.BeliefFilter

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def obsStepToDao {S : Type u} {A : Type v} {O : Type w}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) : ObsStep S A O :=
  match G with
  | .mk _ _ _ st ob => ⟨st, ob⟩

def obsStepFromDao {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) : DaoliKernelV2Export.sb_ObsStep S A O :=
  .mk S A O G.step G.obs

theorem beliefNextIff {S : Type u} {A : Type v} {O : Type w}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (B : S → Prop) (a : A) (o : O) (s1 : S) :
    DaoliKernelV2Export.sb_belief_next S A O G B a o s1 ↔
      postBelief (obsStepToDao G) a o B s1 :=
  match G with
  | .mk _ _ _ st _ob =>
    ⟨fun h =>
      let p := (andIff _ _).mp h
      ⟨(eqIff _ _).mp p.1,
       Exists.rec (motive := fun _ => ∃ s, B s ∧ st s a s1)
         (fun s hs =>
           let q := (andIff _ _).mp hs
           ⟨s, q.1, q.2⟩)
         ((existsIff _).mp p.2)⟩,
     fun ⟨hObs, s, hBs, hSt⟩ =>
       (andIff _ _).mpr
         ⟨(eqIff _ _).mpr hObs,
          (existsIff _).mpr ⟨s, (andIff _ _).mpr ⟨hBs, hSt⟩⟩⟩⟩

theorem preObsIff {S : Type u} {A : Type v} {O : Type w}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (X : S → Prop) (s : S) :
    DaoliKernelV2Export.sb_pre_obs S A O G a o X s ↔
      preObs (obsStepToDao G) a o X s :=
  match G with
  | .mk _ _ _ _ _ =>
    ⟨fun h s1 hSt hObs => h s1 hSt ((eqIff _ _).mpr hObs),
     fun h s1 hSt hObs => h s1 hSt ((eqIff _ _).mp hObs)⟩

namespace WenEntry
def conclusion.{u1, u2, u3} {S : Type u1} {A : Type u2} {O : Type u3}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O)
    (B X : S → Prop) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.sb_SubBelief S (DaoliKernelV2Export.sb_belief_next S A O G B a o) X →
     DaoliKernelV2Export.sb_SubBelief S B (DaoliKernelV2Export.sb_pre_obs S A O G a o X))
    (DaoliKernelV2Export.sb_SubBelief S B (DaoliKernelV2Export.sb_pre_obs S A O G a o X) →
     DaoliKernelV2Export.sb_SubBelief S (DaoliKernelV2Export.sb_belief_next S A O G B a o) X)
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (A : Type u2) (O : Type u3)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O)
    (B : S → Prop) (X : S → Prop),
    WenEntry.conclusion G a o B X

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.bf_post_sub_iff_pre

namespace DaoEntry
def conclusion {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) (o : O) (B X : BeliefSet S) : Prop :=
  SubBelief (postBelief G a o B) X ↔ SubBelief B (preObs G a o X)
end DaoEntry

def DaoStatement.{u1, u2, u3} : Prop :=
  ∀ {S : Type u1} {A : Type u2} {O : Type u3}
    (G : ObsStep S A O) (a : A) (o : O) (B X : BeliefSet S),
    DaoEntry.conclusion G a o B X

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.BeliefFilter.beliefForwardPostSubIffPre

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : Type u := S
def sigmaA (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : Type v := A
def sigmaO (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : Type w := O
def sigmaG (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : ObsStep S A O :=
  obsStepToDao G
def sigmaLowerA (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : A := a
def sigmaLowerO (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : O := o
def sigmaB (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : BeliefSet S := B
def sigmaX (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop) : BeliefSet S := X

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o : O) (B X : S → Prop)
    (hDao : DaoEntry.conclusion
      (sigmaG S A O G a o B X) (sigmaLowerA S A O G a o B X) (sigmaLowerO S A O G a o B X)
      (sigmaB S A O G a o B X) (sigmaX S A O G a o B X)) :
    WenEntry.conclusion G a o B X :=
  (andIff _ _).mpr
    ⟨fun hPost s hBs =>
      (preObsIff G a o X s).mpr
        (hDao.mp (fun s1 hD => hPost s1 ((beliefNextIff G B a o s1).mpr hD)) s hBs),
     fun hPre s1 hW =>
      hDao.mpr (fun s hBs => (preObsIff G a o X s).mp (hPre s hBs))
        s1 ((beliefNextIff G B a o s1).mp hW)⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O G a o B X =>
    conclusionGlue S A O G a o B X
      (@Dao.Core.Kernel.BeliefFilter.beliefForwardPostSubIffPre
        (sigmaS S A O G a o B X) (sigmaA S A O G a o B X) (sigmaO S A O G a o B X)
        (sigmaG S A O G a o B X) (sigmaLowerA S A O G a o B X) (sigmaLowerO S A O G a o B X)
        (sigmaB S A O G a o B X) (sigmaX S A O G a o B X))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S A O} G a o B X =>
    let G' := obsStepFromDao G
    let hWen := (andIff _ _).mp (DaoliKernelV2Export.bf_post_sub_iff_pre S A O G' a o B X)
    ⟨fun hPost s hBs =>
      (preObsIff G' a o X s).mp
        (hWen.1 (fun s1 hW => hPost s1 ((beliefNextIff G' B a o s1).mp hW)) s hBs),
     fun hPre s1 hD =>
      hWen.2 (fun s hBs => (preObsIff G' a o X s).mpr (hPre s hBs))
        s1 ((beliefNextIff G' B a o s1).mpr hD)⟩

def spec : Guard.Spec where
  id := "bf_post_sub_iff_pre"
  wenZh := "信前推含即前件"
  wenEn := "bf_post_sub_iff_pre"
  wenUnit := "DAO-CANON-05-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon_05_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.bf_post_sub_iff_pre
  daoThm := ``Dao.Core.Kernel.BeliefFilter.beliefForwardPostSubIffPre
  daoFile := "formal/Dao/Core/Kernel/BeliefFilter.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_ObsStep, ``ObsStep, ``obsStepToDao)]
  helpers := [``obsStepFromDao, ``beliefNextIff, ``preObsIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional Galois adjunction equivalence over Eq/And/Exists/ObsStep bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "G" },
    { sort := "carrier", index := 4, name := "a" },
    { sort := "carrier", index := 5, name := "o" },
    { sort := "carrier", index := 6, name := "B" },
    { sort := "carrier", index := 7, name := "X" },
    { sort := "conclusion", index := 8, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 2, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 3, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 4, name := "a", glue := ``sigmaLowerA },
    { sort := "carrier", index := 5, name := "o", glue := ``sigmaLowerO },
    { sort := "carrier", index := 6, name := "B", glue := ``sigmaB },
    { sort := "carrier", index := 7, name := "X", glue := ``sigmaX },
    { sort := "conclusion", index := 8, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.BeliefFilter.PostSubIffPreBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PostSubIffPreBridge

/-! ## 2. `无损史充要|bf_history_lossless_iff` ↔ `BeliefFilter.historyLosslessIff` -/

namespace HistoryLosslessIffBridge

open WenCone.bf_history_lossless_iff
open Dao.Core.Kernel.BeliefFilter

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def obsStepToDao {S : Type u} {A : Type v} {O : Type w}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) : ObsStep S A O :=
  match G with
  | .mk _ _ _ st ob => ⟨st, ob⟩

def obsStepFromDao {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) : DaoliKernelV2Export.sb_ObsStep S A O :=
  .mk S A O G.step G.obs

theorem fiberNextIff {S : Type u} {A : Type v} {O : Type w}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) (o o1 : O) (s1 : S) :
    DaoliKernelV2Export.sb_belief_next S A O G
      (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o) a o1 s1 ↔
    beliefNext (obsStepToDao G) (obsFiber (obsStepToDao G).obs o) a o1 s1 :=
  match G with
  | .mk _ _ _ st ob =>
    ⟨fun h =>
      let p := (andIff _ _).mp h
      ⟨(eqIff _ _).mp p.1,
       Exists.rec (motive := fun _ => ∃ s, obsFiber ob o s ∧ st s a s1)
         (fun s hs =>
           let q := (andIff _ _).mp hs
           ⟨s, (eqIff _ _).mp q.1, q.2⟩)
         ((existsIff _).mp p.2)⟩,
     fun ⟨hObs, s, hFo, hSt⟩ =>
       (andIff _ _).mpr
         ⟨(eqIff _ _).mpr hObs,
          (existsIff _).mpr ⟨s, (andIff _ _).mpr ⟨(eqIff _ _).mpr hFo, hSt⟩⟩⟩⟩

theorem revFiberIff {S : Type u} {A : Type v} {O : Type w}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) :
    DaoliKernelV2Export.sb_RevFiberComm S O
      (fun s t => DaoliKernelV2Export.sb_os_step S A O G s a t)
      (DaoliKernelV2Export.sb_os_obs S A O G) ↔
    RevFiberComm (fun s t => (obsStepToDao G).step s a t) (obsStepToDao G).obs :=
  match G with
  | .mk _ _ _ st ob =>
    ⟨fun h s1 t1 t2 hSt hEq =>
      Exists.rec (motive := fun _ => ∃ s2, ob s1 = ob s2 ∧ st s2 a t2)
        (fun s2 hs2 =>
          let p := (andIff _ _).mp hs2
          ⟨s2, (eqIff _ _).mp p.1, p.2⟩)
        ((existsIff _).mp (h s1 t1 t2 hSt ((eqIff _ _).mpr hEq))),
     fun h s1 t1 t2 hSt hEq =>
      Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S _)
        (fun s2 ⟨hOs, hSt2⟩ =>
          (existsIff _).mpr ⟨s2, (andIff _ _).mpr ⟨(eqIff _ _).mpr hOs, hSt2⟩⟩)
        (h s1 t1 t2 hSt ((eqIff _ _).mp hEq))⟩

namespace WenEntry
def conclusion.{u1, u2, u3} {S : Type u1} {A : Type u2} {O : Type u3}
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) : Prop :=
  DaoliKernelV2Export.And
    ((∀ (o : O) (o1 : O),
        DaoliKernelV2Export.sb_NonemptyBelief S
          (DaoliKernelV2Export.sb_belief_next S A O G
            (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o) a o1) →
        DaoliKernelV2Export.sb_SubBelief S
          (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o1)
          (DaoliKernelV2Export.sb_belief_next S A O G
            (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o) a o1)) →
      DaoliKernelV2Export.sb_RevFiberComm S O
        (fun s t => DaoliKernelV2Export.sb_os_step S A O G s a t)
        (DaoliKernelV2Export.sb_os_obs S A O G))
    (DaoliKernelV2Export.sb_RevFiberComm S O
        (fun s t => DaoliKernelV2Export.sb_os_step S A O G s a t)
        (DaoliKernelV2Export.sb_os_obs S A O G) →
      ∀ (o : O) (o1 : O),
        DaoliKernelV2Export.sb_NonemptyBelief S
          (DaoliKernelV2Export.sb_belief_next S A O G
            (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o) a o1) →
        DaoliKernelV2Export.sb_SubBelief S
          (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o1)
          (DaoliKernelV2Export.sb_belief_next S A O G
            (DaoliKernelV2Export.sb_obs_fiber S O (DaoliKernelV2Export.sb_os_obs S A O G) o) a o1))
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (A : Type u2) (O : Type u3)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A),
    WenEntry.conclusion G a

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.bf_history_lossless_iff

namespace DaoEntry
def conclusion {S : Type u} {A : Type v} {O : Type w}
    (G : ObsStep S A O) (a : A) : Prop :=
  (∀ o o',
    NonemptyBelief (beliefNext G (obsFiber G.obs o) a o') →
    SubBelief (obsFiber G.obs o') (beliefNext G (obsFiber G.obs o) a o')) ↔
  RevFiberComm (fun s t => G.step s a t) G.obs
end DaoEntry

def DaoStatement.{u1, u2, u3} : Prop :=
  ∀ {S : Type u1} {A : Type u2} {O : Type u3} (G : ObsStep S A O) (a : A),
    DaoEntry.conclusion G a

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Core.Kernel.BeliefFilter.historyLosslessIff

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) : Type u := S
def sigmaA (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) : Type v := A
def sigmaO (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) : Type w := O
def sigmaG (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) : ObsStep S A O := obsStepToDao G
def sigmaLowerA (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A) : A := a

theorem conclusionGlue (S : Type u) (A : Type v) (O : Type w)
    (G : DaoliKernelV2Export.sb_ObsStep S A O) (a : A)
    (hDao : DaoEntry.conclusion (sigmaG S A O G a) (sigmaLowerA S A O G a)) :
    WenEntry.conclusion G a :=
  match G, hDao with
  | .mk _ _ _ st ob, hD =>
    let liftL :
        (∀ o o1, DaoliKernelV2Export.sb_NonemptyBelief S
            (DaoliKernelV2Export.sb_belief_next S A O (.mk S A O st ob)
              (DaoliKernelV2Export.sb_obs_fiber S O ob o) a o1) →
          DaoliKernelV2Export.sb_SubBelief S
            (DaoliKernelV2Export.sb_obs_fiber S O ob o1)
            (DaoliKernelV2Export.sb_belief_next S A O (.mk S A O st ob)
              (DaoliKernelV2Export.sb_obs_fiber S O ob o) a o1)) →
        (∀ o o', NonemptyBelief (beliefNext ⟨st, ob⟩ (obsFiber ob o) a o') →
          SubBelief (obsFiber ob o') (beliefNext ⟨st, ob⟩ (obsFiber ob o) a o')) :=
      fun hF o o' ⟨x, hx⟩ y hy =>
        (fiberNextIff (.mk S A O st ob) a o o' y).mp
          (hF o o' ((existsIff _).mpr ⟨x, (fiberNextIff (.mk S A O st ob) a o o' x).mpr hx⟩)
            y ((eqIff _ _).mpr hy))
    let dropL :
        (∀ o o', NonemptyBelief (beliefNext ⟨st, ob⟩ (obsFiber ob o) a o') →
          SubBelief (obsFiber ob o') (beliefNext ⟨st, ob⟩ (obsFiber ob o) a o')) →
        (∀ o o1, DaoliKernelV2Export.sb_NonemptyBelief S
            (DaoliKernelV2Export.sb_belief_next S A O (.mk S A O st ob)
              (DaoliKernelV2Export.sb_obs_fiber S O ob o) a o1) →
          DaoliKernelV2Export.sb_SubBelief S
            (DaoliKernelV2Export.sb_obs_fiber S O ob o1)
            (DaoliKernelV2Export.sb_belief_next S A O (.mk S A O st ob)
              (DaoliKernelV2Export.sb_obs_fiber S O ob o) a o1)) :=
      fun hF o o1 hNe y hy =>
        let ⟨x, hx⟩ := (existsIff _).mp hNe
        (fiberNextIff (.mk S A O st ob) a o o1 y).mpr
          (hF o o1 ⟨x, (fiberNextIff (.mk S A O st ob) a o o1 x).mp hx⟩ y ((eqIff _ _).mp hy))
    (andIff _ _).mpr
      ⟨fun hF => (revFiberIff (.mk S A O st ob) a).mpr (hD.mp (liftL hF)),
       fun hR => dropL (hD.mpr ((revFiberIff (.mk S A O st ob) a).mp hR))⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun S A O G a =>
    conclusionGlue S A O G a
      (@Dao.Core.Kernel.BeliefFilter.historyLosslessIff
        (sigmaS S A O G a) (sigmaA S A O G a) (sigmaO S A O G a)
        (sigmaG S A O G a) (sigmaLowerA S A O G a))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {S A O} G a =>
    let G' := obsStepFromDao G
    let hW := (andIff _ _).mp (DaoliKernelV2Export.bf_history_lossless_iff S A O G' a)
    ⟨fun hF =>
      (revFiberIff G' a).mp
        (hW.1 (fun o o1 hNe y hy =>
          let ⟨x, hx⟩ := (existsIff _).mp hNe
          (fiberNextIff G' a o o1 y).mpr
            (hF o o1 ⟨x, (fiberNextIff G' a o o1 x).mp hx⟩ y
              ((eqIff _ _).mp (show DaoliKernelV2Export.Eq O _ _ from hy))))),
     fun hR o o' ⟨x, hx⟩ y hy =>
      (fiberNextIff G' a o o' y).mp
        (hW.2 ((revFiberIff G' a).mpr hR) o o'
          ((existsIff _).mpr ⟨x, (fiberNextIff G' a o o' x).mpr hx⟩) y
          (show DaoliKernelV2Export.sb_obs_fiber S O _ o' y from (eqIff _ _).mpr hy))⟩

def spec : Guard.Spec where
  id := "bf_history_lossless_iff"
  wenZh := "无损史充要"
  wenEn := "bf_history_lossless_iff"
  wenUnit := "DAO-CANON-05-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon_05_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.bf_history_lossless_iff
  daoThm := ``Dao.Core.Kernel.BeliefFilter.historyLosslessIff
  daoFile := "formal/Dao/Core/Kernel/BeliefFilter.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_ObsStep, ``ObsStep, ``obsStepToDao)]
  helpers := [``obsStepFromDao, ``fiberNextIff, ``revFiberIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional history-lossless criterion equivalence over Eq/And/Exists/ObsStep bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "A" },
    { sort := "carrier", index := 2, name := "O" },
    { sort := "carrier", index := 3, name := "G" },
    { sort := "carrier", index := 4, name := "a" },
    { sort := "conclusion", index := 5, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 2, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 3, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 4, name := "a", glue := ``sigmaLowerA },
    { sort := "conclusion", index := 5, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.BeliefFilter.HistoryLosslessIffBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end HistoryLosslessIffBridge

/-! ## 3. `最粗探针分分裂|bf_coarsest_probe_separates_split` ↔ `BeliefFilter.coarsestProbeSeparatesSplit` -/

namespace CoarsestProbeSeparatesSplitBridge

open WenCone.bf_coarsest_probe_separates_split
open Dao.Core.Kernel.BeliefFilter
open Dao.Core.Kernel.Observation

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp),
   fun h hp => falseIff.mpr (h hp)⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

def boolToDao : DaoliKernelV2Export.Bool → Bool
  | .true => true
  | .false => false

def boolFromDao : Bool → DaoliKernelV2Export.Bool
  | true => .true
  | false => .false

theorem boolLeftInv : ∀ b, boolFromDao (boolToDao b) = b
  | .true => Eq.refl _
  | .false => Eq.refl _

theorem boolRightInv : ∀ b, boolToDao (boolFromDao b) = b
  | true => Eq.refl true
  | false => Eq.refl false

def pairToDao {α : Type u} {β : Type v} (p : DaoliKernelV2Export.sb_Pair α β) : α × β :=
  match p with
  | .mk _ _ a b => (a, b)

def pairFromDao {α : Type u} {β : Type v} (p : α × β) : DaoliKernelV2Export.sb_Pair α β :=
  .mk α β p.1 p.2

theorem pairLeftInv {α : Type u} {β : Type v} : ∀ p : DaoliKernelV2Export.sb_Pair α β,
    pairFromDao (pairToDao p) = p
  | .mk _ _ _ _ => Eq.refl _

theorem pairRightInv {α : Type u} {β : Type v} : ∀ p : α × β,
    pairToDao (pairFromDao p) = p
  | (_, _) => Eq.refl _

def pairBoolToDao {O : Type w} (p : DaoliKernelV2Export.sb_Pair O DaoliKernelV2Export.Bool) : O × Bool :=
  match p with
  | .mk _ _ a b => (a, boolToDao b)

def pairBoolFromDao {O : Type w} (p : O × Bool) : DaoliKernelV2Export.sb_Pair O DaoliKernelV2Export.Bool :=
  .mk O DaoliKernelV2Export.Bool p.1 (boolFromDao p.2)

theorem extendEqIff {S : Type u} {O : Type w} (obs : S → O) (probe : S → DaoliKernelV2Export.Bool)
    (s1 s2 : S) :
    DaoliKernelV2Export.sb_extend_obs S O obs probe s1 =
      DaoliKernelV2Export.sb_extend_obs S O obs probe s2 ↔
    extendObs obs (fun s => boolToDao (probe s)) s1 =
      extendObs obs (fun s => boolToDao (probe s)) s2 :=
  ⟨fun h =>
    have hp := eqCongrArg pairBoolToDao h
    have h1 := eqCongrArg Prod.fst hp
    have h2 := eqCongrArg Prod.snd hp
    eqTrans (eqCongrArg (fun a => (a, boolToDao (probe s1))) h1)
      (eqCongrArg (fun b => (obs s2, b)) h2),
   fun h =>
    have h1 := eqCongrArg Prod.fst h
    have h2 := eqTrans (eqSymm (boolLeftInv (probe s1)))
      (eqTrans (eqCongrArg boolFromDao (eqCongrArg Prod.snd h)) (boolLeftInv (probe s2)))
    eqTrans (eqCongrArg (fun a => DaoliKernelV2Export.sb_Pair.mk O DaoliKernelV2Export.Bool a (probe s1)) h1)
      (eqCongrArg (fun b => DaoliKernelV2Export.sb_Pair.mk O DaoliKernelV2Export.Bool (obs s2) b) h2)⟩

namespace WenEntry
def hProbe {S : Type u} {O : Type w} (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.sb_CoarsestProbe S O obs P probe

def hSplit {S : Type u} {O : Type w} (obs : S → O) (P : S → Prop) : Prop :=
  DaoliKernelV2Export.sb_FiberSplit S O obs P

def conclusion.{u1, u2} {S : Type u1} {O : Type u2}
    (obs : S → O) (P : S → Prop) (probe : S → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.Exists.{u1 + 1} S fun s1 =>
      DaoliKernelV2Export.Exists.{u1 + 1} S fun s2 =>
        DaoliKernelV2Export.And (DaoliKernelV2Export.Eq.{u2 + 1} O (obs s1) (obs s2))
          (DaoliKernelV2Export.Not
            (DaoliKernelV2Export.Eq.{max u2 0 + 1} (DaoliKernelV2Export.sb_Pair O DaoliKernelV2Export.Bool)
              (DaoliKernelV2Export.sb_extend_obs S O obs probe s1)
              (DaoliKernelV2Export.sb_extend_obs S O obs probe s2))))
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.Not
        (DaoliKernelV2Export.sb_Refines S O (DaoliKernelV2Export.sb_Pair O DaoliKernelV2Export.Bool)
          obs (DaoliKernelV2Export.sb_extend_obs S O obs probe)))
      (DaoliKernelV2Export.Exists.{max u2 0 + 1} (DaoliKernelV2Export.sb_Pair O DaoliKernelV2Export.Bool → Prop)
        fun d => ∀ s : S,
          DaoliKernelV2Export.And
            (P s → d (DaoliKernelV2Export.sb_extend_obs S O obs probe s))
            (d (DaoliKernelV2Export.sb_extend_obs S O obs probe s) → P s)))
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{u1, u2} : Prop :=
  ∀ (S : Type u1) (O : Type u2) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe)
    (hSplit : WenEntry.hSplit obs P),
    WenEntry.conclusion obs P probe

theorem wenStatementIsExport : WenStatement.{u, w} :=
  @DaoliKernelV2Export.bf_coarsest_probe_separates_split

namespace DaoEntry
def hProbe {S : Type u} {O : Type w} (obs : S → O) (P : S → Prop) (probe : S → Bool) : Prop :=
  CoarsestProbe obs P probe

def hSplit {S : Type u} {O : Type w} (obs : S → O) (P : S → Prop) : Prop :=
  FiberSplit obs P

def conclusion {S : Type u} {O : Type w} (obs : S → O) (P : S → Prop) (probe : S → Bool) : Prop :=
  (∃ s1 s2, obs s1 = obs s2 ∧ extendObs obs probe s1 ≠ extendObs obs probe s2) ∧
  ¬ Refines obs (extendObs obs probe) ∧
  (∃ d : O × Bool → Prop, ∀ s, P s ↔ d (extendObs obs probe s))
end DaoEntry

def DaoStatement.{u1, u2} : Prop :=
  ∀ {S : Type u1} {O : Type u2} {obs : S → O} {P : S → Prop} {probe : S → Bool},
    DaoEntry.hProbe obs P probe →
    DaoEntry.hSplit obs P →
    DaoEntry.conclusion obs P probe

theorem daoStatementIsDao : DaoStatement.{u, w} :=
  @Dao.Core.Kernel.BeliefFilter.coarsestProbeSeparatesSplit

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) : Type u := S
def sigmaO (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) : Type w := O
def sigmaObs (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) : S → O := obs
def sigmaP (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) : S → Prop := P
def sigmaProbe (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) : S → Bool :=
  fun s => boolToDao (probe s)

theorem hProbeGlue (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) :
    DaoEntry.hProbe
      (sigmaObs S O obs P probe hProbe hSplit)
      (sigmaP S O obs P probe hProbe hSplit)
      (sigmaProbe S O obs P probe hProbe hSplit) :=
  let h1 := (andIff _ _).mp hProbe
  let h2 := (andIff _ _).mp h1.2
  { readsTarget := fun s =>
      let r := (andIff _ _).mp (h1.1 s)
      ⟨fun hT => r.1 ((eqIff _ _).mpr (eqTrans (eqSymm (boolLeftInv (probe s))) (eqCongrArg boolFromDao hT))),
       fun hP => eqCongrArg boolToDao ((eqIff _ _).mp (r.2 hP))⟩
    preservesOld := fun x y hEq => (eqIff _ _).mp (h2.1 x y ((eqIff _ _).mpr ((extendEqIff obs probe x y).mpr hEq)))
    targetClosed := fun x hx y hEq => h2.2 x hx y ((eqIff _ _).mpr ((extendEqIff obs probe x y).mpr hEq)) }

theorem hSplitGlue (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P) :
    DaoEntry.hSplit
      (sigmaObs S O obs P probe hProbe hSplit)
      (sigmaP S O obs P probe hProbe hSplit) :=
  Exists.rec (motive := fun _ => FiberSplit obs P)
    (fun s1 hs1 =>
      Exists.rec (motive := fun _ => FiberSplit obs P)
        (fun s2 hs2 =>
          let p := (andIff _ _).mp hs2
          let q := (andIff _ _).mp p.2
          ⟨s1, s2, (eqIff _ _).mp p.1, q.1, (notIff _).mp q.2⟩)
        ((existsIff _).mp hs1))
    ((existsIff _).mp hSplit)

theorem conclusionGlue (S : Type u) (O : Type w) (obs : S → O) (P : S → Prop)
    (probe : S → DaoliKernelV2Export.Bool)
    (hProbe : WenEntry.hProbe obs P probe) (hSplit : WenEntry.hSplit obs P)
    (hDao : DaoEntry.conclusion
      (sigmaObs S O obs P probe hProbe hSplit)
      (sigmaP S O obs P probe hProbe hSplit)
      (sigmaProbe S O obs P probe hProbe hSplit)) :
    WenEntry.conclusion obs P probe :=
  match hDao with
  | ⟨⟨s1, s2, hEq, hNe⟩, hNotRef, ⟨d, hd⟩⟩ =>
    (andIff _ _).mpr
      ⟨(existsIff _).mpr ⟨s1, (existsIff _).mpr ⟨s2,
        (andIff _ _).mpr ⟨(eqIff _ _).mpr hEq,
          (notIff _).mpr (fun hWEq => hNe ((extendEqIff obs probe s1 s2).mp ((eqIff _ _).mp hWEq)))⟩⟩⟩,
       (andIff _ _).mpr
         ⟨(notIff _).mpr (fun hWRef =>
            hNotRef (fun x y hObs =>
              (extendEqIff obs probe x y).mp ((eqIff _ _).mp (hWRef x y ((eqIff _ _).mpr hObs))))),
          (existsIff _).mpr ⟨fun p => d (pairBoolToDao p), fun s =>
            (andIff _ _).mpr ⟨(hd s).mp, (hd s).mpr⟩⟩⟩⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, w} :=
  fun S O obs P probe hProbe hSplit =>
    conclusionGlue S O obs P probe hProbe hSplit
      (@Dao.Core.Kernel.BeliefFilter.coarsestProbeSeparatesSplit
        (sigmaS S O obs P probe hProbe hSplit)
        (sigmaO S O obs P probe hProbe hSplit)
        (sigmaObs S O obs P probe hProbe hSplit)
        (sigmaP S O obs P probe hProbe hSplit)
        (sigmaProbe S O obs P probe hProbe hSplit)
        (hProbeGlue S O obs P probe hProbe hSplit)
        (hSplitGlue S O obs P probe hProbe hSplit))

theorem daoFromWen : DaoStatement.{u, w} :=
  fun {S O obs P probe} hProbe hSplit =>
    let probeW : S → DaoliKernelV2Export.Bool := fun s => boolFromDao (probe s)
    let hExtendEq : ∀ x y,
        DaoliKernelV2Export.sb_extend_obs S O obs probeW x =
          DaoliKernelV2Export.sb_extend_obs S O obs probeW y ↔
        extendObs obs probe x = extendObs obs probe y :=
      fun x y =>
        ⟨fun h =>
          have hp := eqCongrArg pairBoolToDao h
          have h1 := eqCongrArg Prod.fst hp
          have h2 := eqTrans (eqSymm (boolRightInv (probe x)))
            (eqTrans (eqCongrArg Prod.snd hp) (boolRightInv (probe y)))
          eqTrans (eqCongrArg (fun a => (a, probe x)) h1)
            (eqCongrArg (fun b => (obs y, b)) h2),
         fun h =>
          have h1 := eqCongrArg Prod.fst h
          have h2 := eqCongrArg boolFromDao (eqCongrArg Prod.snd h)
          eqTrans (eqCongrArg (fun a => DaoliKernelV2Export.sb_Pair.mk O DaoliKernelV2Export.Bool a (probeW x)) h1)
            (eqCongrArg (fun b => DaoliKernelV2Export.sb_Pair.mk O DaoliKernelV2Export.Bool (obs y) b) h2)⟩
    have hProbeW : DaoliKernelV2Export.sb_CoarsestProbe S O obs P probeW :=
      (andIff _ _).mpr
        ⟨fun s => (andIff _ _).mpr
          ⟨fun hT => (hProbe.readsTarget s).mp
            (eqTrans (eqSymm (boolRightInv (probe s))) (eqCongrArg boolToDao ((eqIff _ _).mp hT))),
           fun hP => (eqIff _ _).mpr (eqCongrArg boolFromDao ((hProbe.readsTarget s).mpr hP))⟩,
         (andIff _ _).mpr
          ⟨fun x y hEq => (eqIff _ _).mpr (hProbe.preservesOld x y ((hExtendEq x y).mp ((eqIff _ _).mp hEq))),
           fun x hx y hEq => hProbe.targetClosed x hx y ((hExtendEq x y).mp ((eqIff _ _).mp hEq))⟩⟩
    have hSplitW : DaoliKernelV2Export.sb_FiberSplit S O obs P :=
      match hSplit with
      | ⟨s1, s2, hEq, hP1, hNotP2⟩ =>
        (existsIff _).mpr ⟨s1, (existsIff _).mpr ⟨s2,
          (andIff _ _).mpr ⟨(eqIff _ _).mpr hEq,
            (andIff _ _).mpr ⟨hP1, (notIff _).mpr hNotP2⟩⟩⟩⟩
    have hRes := (andIff _ _).mp
      (DaoliKernelV2Export.bf_coarsest_probe_separates_split S O obs P probeW hProbeW hSplitW)
    have hRes2 := (andIff _ _).mp hRes.2
    ⟨Exists.rec (motive := fun _ => _)
       (fun s1 hs1 =>
         Exists.rec (motive := fun _ => _)
           (fun s2 hs2 =>
             let p := (andIff _ _).mp hs2
             ⟨s1, s2, (eqIff _ _).mp p.1, fun hDEq =>
               (notIff _).mp p.2 ((eqIff _ _).mpr ((hExtendEq s1 s2).mpr hDEq))⟩)
           ((existsIff _).mp hs1))
       ((existsIff _).mp hRes.1),
     fun hRef =>
       (notIff _).mp hRes2.1 (fun x y hObs =>
         (eqIff _ _).mpr ((hExtendEq x y).mpr (hRef x y ((eqIff _ _).mp hObs)))),
     Exists.rec (motive := fun _ => _)
       (fun d hd => ⟨fun p => d (pairBoolFromDao p), fun s =>
         let r := (andIff _ _).mp (hd s)
         ⟨r.1, r.2⟩⟩)
       ((existsIff _).mp hRes2.2)⟩

def spec : Guard.Spec where
  id := "bf_coarsest_probe_separates_split"
  wenZh := "最粗探针分分裂"
  wenEn := "bf_coarsest_probe_separates_split"
  wenUnit := "DAO-CANON-05-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon_05_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.bf_coarsest_probe_separates_split
  daoThm := ``Dao.Core.Kernel.BeliefFilter.coarsestProbeSeparatesSplit
  daoFile := "formal/Dao/Core/Kernel/BeliefFilter.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
    (``DaoliKernelV2Export.sb_Pair, ``Prod, ``pairLeftInv)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``boolToDao, ``boolFromDao, ``boolRightInv,
    ``pairToDao, ``pairFromDao, ``pairRightInv, ``pairBoolToDao, ``pairBoolFromDao, ``extendEqIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over False/Not/Eq/And/Exists/Bool/Prod bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "O" },
    { sort := "carrier", index := 2, name := "obs" },
    { sort := "carrier", index := 3, name := "P" },
    { sort := "carrier", index := 4, name := "probe" },
    { sort := "premise", index := 5, name := "hProbe", entry := ``WenEntry.hProbe },
    { sort := "premise", index := 6, name := "hSplit", entry := ``WenEntry.hSplit },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "O", glue := ``sigmaO },
    { sort := "carrier", index := 2, name := "obs", glue := ``sigmaObs },
    { sort := "carrier", index := 3, name := "P", glue := ``sigmaP },
    { sort := "carrier", index := 4, name := "probe", glue := ``sigmaProbe },
    { sort := "premise", index := 5, name := "hProbe", entry := ``DaoEntry.hProbe, glue := ``hProbeGlue },
    { sort := "premise", index := 6, name := "hSplit", entry := ``DaoEntry.hSplit, glue := ``hSplitGlue },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.BeliefFilter.CoarsestProbeSeparatesSplitBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hProbeGlue
#print axioms hSplitGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end CoarsestProbeSeparatesSplitBridge

end WenBridges.General.BeliefFilter
