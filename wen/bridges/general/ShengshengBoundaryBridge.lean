import WenBridges.General.Common
import Dao.Alignment.Theory.CompatCore
import Dao.Alignment.Theory.CompatBoundary
import Dao.Alignment.Theory.VortexAndRepair
import Dao.Core.Structure.DynamicWriteGraph

set_option genInjectivity false

/-!
# General Bridges: `canon/06_shengsheng_boundary.gwen` ↔ `Dao.Alignment.Theory.{CompatCore,CompatBoundary,VortexAndRepair}`,
`Dao.Core.Structure.DynamicWriteGraph`

Nine strict zero-axiom (`#[]`), bidirectionally verified (`direction: both`, grade `c`) bridges
connecting pure-`理` Shengsheng Boundary & Causal Vortex laws to Dao:

1. `持相蕴察活|sb_persistent_compat_subset_obs_viable` ↔
   `Dao.Alignment.Theory.CompatCore.persistentCompatSubsetObsViable`
2. `持相充要|sb_persistent_compat_iff` ↔
   `Dao.Alignment.Theory.CompatCore.persistentCompatibilityIff`
3. `常游即全深|sb_free_forever_iff_all_depths` ↔
   `Dao.Alignment.Theory.CompatCore.freeForeverIffAllDepths`
4. `空权持相即察活|sb_persistent_compat_empty_iff` ↔
   `Dao.Alignment.Theory.CompatBoundary.persistentCompatEmptyRightsIffObsViable`
5. `持相随权反单调|sb_persistent_compat_rights_antitone` ↔
   `Dao.Alignment.Theory.CompatBoundary.persistentCompatRightsAntitone`
6. `持相归约三律|sb_persistent_compat_reductions` ↔
   `Dao.Alignment.Theory.CompatBoundary.persistentCompatReductions`
7. `非写闭即有气隔切|sb_not_write_closure_iff_airgap_cut` ↔
   `Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`
8. `终失即写闭|sb_eventual_loss_iff_write_closure` ↔
   `Dao.Alignment.Theory.VortexAndRepair.eventualLossIffWriteClosure`
9. `长存即有气隔切|sb_durable_survival_iff_airgap_cut` ↔
   `Dao.Alignment.Theory.VortexAndRepair.durableSurvivalIffAirGapCut`

## Constructive witness lifting (zero axioms)

* `CompatCore.BoundarySystem S Act I B` carries unused inhabitedness witnesses
  `(actorWitness : I) (bearerWitness : B) (actWitness : Act) (bearerFloor) (floorImpliesBearer)`
  absent from `sb_BoundarySystem S Act`. In `wenFromDao`, we lift `(I, B, Act)` to
  `(PUnit, PUnit, Option Act)` with `on _ none := False`, `next _ none _ := False`,
  `ordinaryEnabled _ none := False`, `R' _ none := False`, `Perm' _ none := False`.
  Because `Range S` is inhabited, `commonEnabled X none` is constructively `False`,
  so `obsViable`, `obsFreeForever`, `obsFreedom`, and `PersistentCompat` match identically
  without assuming `Act`, `I`, or `B` inhabited.

Zero `propext`, `funext`, `Classical.choice`, `Quot.sound`, `simp`, or `sorry`.
-/

namespace WenBridges.General.ShengshengBoundary

open WenBridges.General

universe u v w x y

/-! ## Shared pure-constructor Nat helpers (zero outside theorems) -/

theorem natAddZero : ∀ n : Nat, Nat.add n 0 = n
  | 0 => Eq.refl 0
  | Nat.succ k => eqCongrArg Nat.succ (natAddZero k)

theorem natZeroAdd : ∀ n : Nat, Nat.add 0 n = n
  | 0 => Eq.refl 0
  | Nat.succ k => eqCongrArg Nat.succ (natZeroAdd k)

theorem natSuccAdd : ∀ a b : Nat, Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b)
  | _, 0 => Eq.refl _
  | a, Nat.succ b => eqCongrArg Nat.succ (natSuccAdd a b)

theorem natLeOfAddEq : ∀ (a b d : Nat), Nat.add a d = b → Nat.le a b
  | _, _, 0, h => eqSubst h Nat.le.refl
  | a, _, Nat.succ d, h =>
    eqSubst h (Nat.le.step (natLeOfAddEq a (Nat.add a d) d (Eq.refl _)))

theorem natAddEqOfLe {a b : Nat} (h : Nat.le a b) : ∃ d : Nat, Nat.add a d = b :=
  Nat.le.rec
    (motive := fun x _ => ∃ d : Nat, Nat.add a d = x)
    (Exists.intro 0 (Eq.refl a))
    (fun _ ih =>
      Exists.rec (motive := fun _ => ∃ d : Nat, Nat.add a d = Nat.succ _)
        (fun d hd => Exists.intro (Nat.succ d) (eqCongrArg Nat.succ hd))
        ih)
    h

/-! ## 1. `持相蕴察活|sb_persistent_compat_subset_obs_viable` ↔ `CompatCore.persistentCompatSubsetObsViable` -/

namespace PersistentCompatSubsetObsViableBridge

open WenCone.sb_persistent_compat_subset_obs_viable
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h

theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h

theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb

theorem exOut {α : Sort _} {p : α → Prop} {c : Prop}
    (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h

theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def rangeToDao {S : Type u} (X : DaoliKernelV2Export.sb_Range S) : Range S :=
  match X with | .mk _ m w => ⟨m, exOut w Exists.intro⟩

def rangeFromDao {S : Type u} (X : Range S) : DaoliKernelV2Export.sb_Range S :=
  .mk S X.mem (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S X.mem) exIn X.witness)

theorem rangeLeftInv {S : Type u} : ∀ X : DaoliKernelV2Export.sb_Range S, rangeFromDao (rangeToDao X) = X
  | .mk _ _ _ => Eq.refl _

theorem rangeRightInv {S : Type u} : ∀ X : Range S, rangeToDao (rangeFromDao X) = X
  | ⟨_, _⟩ => Eq.refl _

def sysLift {S : Type u} {Act : Type v} (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) :
    BoundarySystem S (Option Act) PUnit.{1} PUnit.{1} :=
  match sys with
  | .mk _ _ fl on nx ser ord =>
    { actorWitness := PUnit.unit, bearerWitness := PUnit.unit, actWitness := none,
      floor := fl, bearerFloor := fun _ s => fl s, floorImpliesBearer := fun _ _ h => h,
      on := fun s oa => match oa with | none => False | some a => on s a,
      next := fun s oa t => match oa with | none => False | some a => nx s a t,
      onSerial := fun s oa hOn => match oa, hOn with | some a, hA => exOut (ser s a hA) Exists.intro,
      ordinaryEnabled := fun s oa => match oa with | none => False | some a => ord s a }

def sysFromDao {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : DaoliKernelV2Export.sb_BoundarySystem S Act :=
  .mk S Act sys.floor sys.on sys.next
    (fun s a h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S (sys.next s a)) exIn (sys.onSerial s a h))
    sys.ordinaryEnabled

def chOpt {S : Type u} {Act : Type v} {Obs : Type y} (rep : S → Act → S → Obs) (o₀ : Obs) :
    ObsChannel S (Option Act) Obs :=
  ⟨fun s oa t => match oa with | none => o₀ | some a => rep s a t⟩

theorem obsNextOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a (rangeFromDao Y) ↔
      ObsNext (sysLift sys) (chOpt rep o₀) X (some a) Y :=
  match sys, X, Y with
  | .mk _ _ _ _ _ _ _, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔
      obsPreserves (sysLift sys) (chOpt rep o₀) Z X (some a) :=
  ⟨fun h => ⟨match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsNextDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report
      (rangeFromDao X) a (rangeFromDao Y) ↔ ObsNext sys ch X a Y :=
  match sys, ch, X, Y with
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_⟩, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs (sysFromDao sys) ch.report
      (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔ obsPreserves sys ch Z X a :=
  ⟨fun h => ⟨match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem persistOptToDao {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (R : DaoliKernelV2Export.sb_Range S → Act → Prop) (X : DaoliKernelV2Export.sb_Range S)
    (hW : DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R X) :
    PersistentCompat (sysLift sys) (chOpt rep o₀)
      (fun Y oa => match oa with | none => False | some a => R (rangeFromDao Y) a) (rangeToDao X) :=
  exOut hW fun K hK =>
    ⟨fun Y => K (rangeFromDao Y),
     fun Y hY =>
       let hSt := andL hK (rangeFromDao Y) hY
       ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
        exOut (andL (andR hSt)) fun a ha =>
          ⟨some a, (obsPresOptIff sys rep o₀ (fun W => K (rangeFromDao W)) Y a).mp ha⟩,
        fun oa hR => match oa, hR with
          | some a, hRa =>
            (obsPresOptIff sys rep o₀ (fun W => K (rangeFromDao W)) Y a).mp (andR (andR hSt) a hRa)⟩,
     eqSubst (p := K) (eqSymm (rangeLeftInv X)) (andR hK)⟩

theorem obsViableOptFromDao {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : DaoliKernelV2Export.sb_Range S)
    (hV : obsViable (sysLift sys) (chOpt rep o₀) (rangeToDao X)) :
    DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep X :=
  match hV with
  | ⟨K, hPost, hKX⟩ =>
    exIn (fun Y => K (rangeToDao Y))
      (andIn
        (fun Y hY =>
          let ⟨hFl, oa, hK⟩ := hPost (rangeToDao Y) hY
          andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
            (match oa, hK with
             | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
               | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
             | some a, hS => exIn a
                 ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS)))
        hKX)

namespace WenEntry
def conclusion.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (Act : Type u2) (Obs : Type u3)
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs)
    (R : DaoliKernelV2Export.sb_Range S → Act → Prop) (X : DaoliKernelV2Export.sb_Range S),
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R X →
    DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep X
end WenEntry

def WenStatement.{u1, u2, u3} : Prop := WenEntry.conclusion.{u1, u2, u3}

theorem wenStatementIsExport : WenStatement.{u, v, y} :=
  @DaoliKernelV2Export.sb_persistent_compat_subset_obs_viable

namespace DaoEntry
def conclusion.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Act : Type u2} {I : Type u3} {B : Type u4} {Obs : Type u5}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) {X : Range S},
    PersistentCompat sys ch R X → obsViable sys ch X
end DaoEntry

def DaoStatement.{u1, u2, u3, u4, u5} : Prop := DaoEntry.conclusion.{u1, u2, u3, u4, u5}

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.CompatCore.persistentCompatSubsetObsViable

theorem conclusionGlue (hDao : DaoEntry.conclusion.{u, v, 0, 0, y}) :
    WenEntry.conclusion.{u, v, y} :=
  fun _ _ _ sys rep R X hW =>
    Exists.rec (motive := fun _ => _)
      (fun s₀ _ =>
        exOut hW fun _K hK =>
          exOut (andL (andR (andL hK X (andR hK)))) fun a₀ _ =>
            let o₀ := rep s₀ a₀ s₀
            obsViableOptFromDao sys rep o₀ X
              (hDao (sysLift sys) (chOpt rep o₀)
                (fun Y oa => match oa with | none => False | some a => R (rangeFromDao Y) a)
                (persistOptToDao sys rep o₀ R X hW)))
      (rangeToDao X).witness

theorem wenFromDao : WenStatement.{u, v, y} :=
  conclusionGlue (@Dao.Alignment.Theory.CompatCore.persistentCompatSubsetObsViable)

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Act _ _ Obs} sys ch R {X} ⟨K, hPost, hKX⟩ =>
    let hWWen : DaoliKernelV2Export.sb_PersistentCompat S Act Obs (sysFromDao sys) ch.report
        (fun Y a => R (rangeToDao Y) a) (rangeFromDao X) :=
      exIn (fun Y => K (rangeToDao Y))
        (andIn
          (fun Y hY =>
            let ⟨hFl, ⟨a, hEx⟩, hAll⟩ := hPost (rangeToDao Y) hY
            andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
              (andIn
                (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hEx))
                (fun a' hR => (obsPresDaoIff sys ch K (rangeToDao Y) a').mpr (hAll a' hR))))
          hKX)
    exOut (DaoliKernelV2Export.sb_persistent_compat_subset_obs_viable
        S Act Obs (sysFromDao sys) ch.report (fun Y a => R (rangeToDao Y) a) (rangeFromDao X) hWWen)
      fun K' hK' =>
        ⟨fun Y => K' (rangeFromDao Y),
         fun Y hY =>
           let hSt := andL hK' (rangeFromDao Y) hY
           ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
            exOut (andR hSt) fun a ha =>
              ⟨a, (obsPresDaoIff sys ch (fun Z => K' (rangeFromDao Z)) Y a).mp ha⟩⟩,
         andR hK'⟩

def spec : Guard.Spec where
  id := "sb_persistent_compat_subset_obs_viable"
  wenZh := "持相蕴察活"
  wenEn := "sb_persistent_compat_subset_obs_viable"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_persistent_compat_subset_obs_viable
  daoThm := ``Dao.Alignment.Theory.CompatCore.persistentCompatSubsetObsViable
  daoFile := "formal/Dao/Alignment/Theory/CompatCore.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_Range, ``Range, ``rangeLeftInv)]
  helpers := [``eqSymm, ``eqSubst, ``andL, ``andR, ``andIn, ``exOut, ``exIn,
    ``rangeToDao, ``rangeFromDao, ``rangeRightInv, ``sysLift, ``sysFromDao, ``chOpt,
    ``obsNextOptIff, ``obsPresOptIff, ``obsNextDaoIff, ``obsPresDaoIff,
    ``persistOptToDao, ``obsViableOptFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional W_R subset V^obs transport; Option Act + PUnit lifting absorbs unused BoundarySystem inhabitedness witnesses constructively"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.PersistentCompatSubsetObsViableBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PersistentCompatSubsetObsViableBridge

/-! ## 2. `持相充要|sb_persistent_compat_iff` ↔ `CompatCore.persistentCompatibilityIff` -/

namespace PersistentCompatibilityIffBridge

open WenCone.sb_persistent_compat_iff
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop}
    (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def rangeToDao {S : Type u} (X : DaoliKernelV2Export.sb_Range S) : Range S :=
  match X with | .mk _ m w => ⟨m, exOut w Exists.intro⟩
def rangeFromDao {S : Type u} (X : Range S) : DaoliKernelV2Export.sb_Range S :=
  .mk S X.mem (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S X.mem) exIn X.witness)
theorem rangeLeftInv {S : Type u} : ∀ X : DaoliKernelV2Export.sb_Range S, rangeFromDao (rangeToDao X) = X
  | .mk _ _ _ => Eq.refl _

def sysLift {S : Type u} {Act : Type v} (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) :
    BoundarySystem S (Option Act) PUnit.{1} PUnit.{1} :=
  match sys with
  | .mk _ _ fl on nx ser ord =>
    { actorWitness := PUnit.unit, bearerWitness := PUnit.unit, actWitness := none,
      floor := fl, bearerFloor := fun _ s => fl s, floorImpliesBearer := fun _ _ h => h,
      on := fun s oa => match oa with | none => False | some a => on s a,
      next := fun s oa t => match oa with | none => False | some a => nx s a t,
      onSerial := fun s oa hOn => match oa, hOn with | some a, hA => exOut (ser s a hA) Exists.intro,
      ordinaryEnabled := fun s oa => match oa with | none => False | some a => ord s a }

def sysFromDao {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : DaoliKernelV2Export.sb_BoundarySystem S Act :=
  .mk S Act sys.floor sys.on sys.next
    (fun s a h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S (sys.next s a)) exIn (sys.onSerial s a h))
    sys.ordinaryEnabled

def chOpt {S : Type u} {Act : Type v} {Obs : Type y} (rep : S → Act → S → Obs) (o₀ : Obs) :
    ObsChannel S (Option Act) Obs :=
  ⟨fun s oa t => match oa with | none => o₀ | some a => rep s a t⟩

theorem obsNextOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a (rangeFromDao Y) ↔
      ObsNext (sysLift sys) (chOpt rep o₀) X (some a) Y :=
  match sys, X, Y with
  | .mk _ _ _ _ _ _ _, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔
      obsPreserves (sysLift sys) (chOpt rep o₀) Z X (some a) :=
  ⟨fun h => ⟨match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsNextDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report
      (rangeFromDao X) a (rangeFromDao Y) ↔ ObsNext sys ch X a Y :=
  match sys, ch, X, Y with
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_⟩, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs (sysFromDao sys) ch.report
      (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔ obsPreserves sys ch Z X a :=
  ⟨fun h => ⟨match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

namespace WenEntry
def conclusion.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (Act : Type u2) (Obs : Type u3)
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs)
    (R : DaoliKernelV2Export.sb_Range S → Act → Prop) (X : DaoliKernelV2Export.sb_Range S),
    DaoliKernelV2Export.And
      (DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R X →
       DaoliKernelV2Export.Exists.{max (u1 + 1) 1} (DaoliKernelV2Export.sb_Range S → Prop) fun Reg =>
         DaoliKernelV2Export.Exists.{imax (u1 + 1) (max (u2 + 1) 1)} (DaoliKernelV2Export.sb_Range S → Act → Prop) fun Perm =>
           DaoliKernelV2Export.And (Reg X)
             (DaoliKernelV2Export.And
               (∀ Y, Reg Y → DaoliKernelV2Export.sb_obs_floor S Act sys Y)
               (DaoliKernelV2Export.And
                 (∀ Y, Reg Y → DaoliKernelV2Export.Exists.{u2 + 1} Act fun a => Perm Y a)
                 (DaoliKernelV2Export.And
                   (∀ Y a, Reg Y → R Y a → Perm Y a)
                   (∀ Y a, Reg Y → Perm Y a →
                     DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep Reg Y a)))))
      ((DaoliKernelV2Export.Exists.{max (u1 + 1) 1} (DaoliKernelV2Export.sb_Range S → Prop) fun Reg =>
          DaoliKernelV2Export.Exists.{imax (u1 + 1) (max (u2 + 1) 1)} (DaoliKernelV2Export.sb_Range S → Act → Prop) fun Perm =>
            DaoliKernelV2Export.And (Reg X)
              (DaoliKernelV2Export.And
                (∀ Y, Reg Y → DaoliKernelV2Export.sb_obs_floor S Act sys Y)
                (DaoliKernelV2Export.And
                  (∀ Y, Reg Y → DaoliKernelV2Export.Exists.{u2 + 1} Act fun a => Perm Y a)
                  (DaoliKernelV2Export.And
                    (∀ Y a, Reg Y → R Y a → Perm Y a)
                    (∀ Y a, Reg Y → Perm Y a →
                      DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep Reg Y a))))) →
       DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R X)
end WenEntry

def WenStatement.{u1, u2, u3} : Prop := WenEntry.conclusion.{u1, u2, u3}

theorem wenStatementIsExport : WenStatement.{u, v, y} :=
  @DaoliKernelV2Export.sb_persistent_compat_iff

namespace DaoEntry
def conclusion.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Act : Type u2} {I : Type u3} {B : Type u4} {Obs : Type u5}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    (R : Range S → Act → Prop) (X : Range S),
    PersistentCompat sys ch R X ↔
      ∃ (Reg : Range S → Prop) (Perm : Range S → Act → Prop),
        Reg X ∧
        (∀ Y, Reg Y → ObsFloor sys Y) ∧
        (∀ Y, Reg Y → ∃ a, Perm Y a) ∧
        (∀ Y a, Reg Y → R Y a → Perm Y a) ∧
        (∀ Y a, Reg Y → Perm Y a → obsPreserves sys ch Reg Y a)
end DaoEntry

def DaoStatement.{u1, u2, u3, u4, u5} : Prop := DaoEntry.conclusion.{u1, u2, u3, u4, u5}

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.CompatCore.persistentCompatibilityIff

theorem conclusionGlue (hDao : DaoEntry.conclusion.{u, v, 0, 0, y}) :
    WenEntry.conclusion.{u, v, y} :=
  fun _ _ _ sys rep R X =>
    andIn
      (fun hW =>
        Exists.rec (motive := fun _ => _)
          (fun s₀ _ =>
            exOut hW fun K hK =>
              exOut (andL (andR (andL hK X (andR hK)))) fun a₀ _ =>
                let o₀ := rep s₀ a₀ s₀
                let hWL : PersistentCompat (sysLift sys) (chOpt rep o₀)
                    (fun Y oa => match oa with | none => False | some a => R (rangeFromDao Y) a) (rangeToDao X) :=
                  ⟨fun Y => K (rangeFromDao Y),
                   fun Y hY =>
                     let hSt := andL hK (rangeFromDao Y) hY
                     ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
                      exOut (andL (andR hSt)) fun a ha =>
                        ⟨some a, (obsPresOptIff sys rep o₀ (fun W => K (rangeFromDao W)) Y a).mp ha⟩,
                      fun oa hR => match oa, hR with
                        | some a, hRa =>
                          (obsPresOptIff sys rep o₀ (fun W => K (rangeFromDao W)) Y a).mp (andR (andR hSt) a hRa)⟩,
                   eqSubst (p := K) (eqSymm (rangeLeftInv X)) (andR hK)⟩
                match (hDao (sysLift sys) (chOpt rep o₀)
                    (fun Y oa => match oa with | none => False | some a => R (rangeFromDao Y) a)
                    (rangeToDao X)).mp hWL with
                | ⟨Reg, Perm, hRX, hFl, hNb, hIncl, hCl⟩ =>
                  exIn (fun Y => Reg (rangeToDao Y))
                    (exIn (fun Y a => Perm (rangeToDao Y) (some a))
                      (andIn hRX
                        (andIn (fun Y hY => let hF := hFl (rangeToDao Y) hY; match sys, Y, hF with | .mk _ _ _ _ _ _ _, .mk _ _ _, h => h)
                          (andIn (fun Y hY =>
                            match hNb (rangeToDao Y) hY with
                            | ⟨some a, hP⟩ => exIn a hP
                            | ⟨none, hP⟩ =>
                              match sys, (rangeToDao Y).witness, (hCl (rangeToDao Y) none hY hP).1 with
                              | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs))
                           (andIn (fun Y a hY hR => hIncl (rangeToDao Y) (some a) hY
                                    (eqSubst (p := fun W => R W a) (eqSymm (rangeLeftInv Y)) hR))
                            (fun Y a hY hP =>
                              (obsPresOptIff sys rep o₀ Reg (rangeToDao Y) a).mpr
                                (hCl (rangeToDao Y) (some a) hY hP))))))))
          (rangeToDao X).witness)
      (fun hEx =>
        exOut hEx fun Reg hR =>
          exOut hR fun _Perm hP =>
            exIn Reg
              (andIn
                (fun Y hY =>
                  andIn (andL (andR hP) Y hY)
                    (andIn
                      (exOut (andL (andR (andR hP)) Y hY) fun a ha =>
                        exIn a (andR (andR (andR (andR hP))) Y a hY ha))
                      (fun a hRa =>
                        andR (andR (andR (andR hP))) Y a hY (andL (andR (andR (andR hP))) Y a hY hRa))))
                (andL hP)))

theorem wenFromDao : WenStatement.{u, v, y} :=
  conclusionGlue (@Dao.Alignment.Theory.CompatCore.persistentCompatibilityIff)

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Act _ _ Obs} sys ch R X =>
    let hW := DaoliKernelV2Export.sb_persistent_compat_iff S Act Obs (sysFromDao sys) ch.report
      (fun Y a => R (rangeToDao Y) a) (rangeFromDao X)
    ⟨fun ⟨K, hPost, hKX⟩ =>
      let hPW : DaoliKernelV2Export.sb_PersistentCompat S Act Obs (sysFromDao sys) ch.report
          (fun Y a => R (rangeToDao Y) a) (rangeFromDao X) :=
        exIn (fun Y => K (rangeToDao Y))
          (andIn
            (fun Y hY =>
              let ⟨hFl, ⟨a, hEx⟩, hAll⟩ := hPost (rangeToDao Y) hY
              andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
                (andIn (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hEx))
                  (fun a' hR => (obsPresDaoIff sys ch K (rangeToDao Y) a').mpr (hAll a' hR))))
            hKX)
      exOut (andL hW hPW) fun Reg hR =>
        exOut hR fun Perm hP =>
          ⟨fun Y => Reg (rangeFromDao Y), fun Y a => Perm (rangeFromDao Y) a,
           andL hP,
           fun Y hY => let hF := andL (andR hP) (rangeFromDao Y) hY; match sys, Y, hF with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, h => h,
           fun Y hY => exOut (andL (andR (andR hP)) (rangeFromDao Y) hY) Exists.intro,
           fun Y a hY hRa => andL (andR (andR (andR hP))) (rangeFromDao Y) a hY hRa,
           fun Y a hY hPa =>
             (obsPresDaoIff sys ch (fun Z => Reg (rangeFromDao Z)) Y a).mp
               (andR (andR (andR (andR hP))) (rangeFromDao Y) a hY hPa)⟩,
     fun ⟨Reg, Perm, hRX, hFl, hNb, hIncl, hCl⟩ =>
      let hExW :=
        exIn (fun Y => Reg (rangeToDao Y))
          (DaoliKernelV2Export.Exists.intro (DaoliKernelV2Export.sb_Range S → Act → Prop) _ (fun Y a => Perm (rangeToDao Y) a)
            (andIn hRX
              (andIn (fun Y hY => let hF := hFl (rangeToDao Y) hY; match sys, Y, hF with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _, h => h)
                (andIn (fun Y hY => let ⟨a, ha⟩ := hNb (rangeToDao Y) hY; exIn a ha)
                  (andIn (fun Y a hY hRa => hIncl (rangeToDao Y) a hY hRa)
                    (fun Y a hY hPa => (obsPresDaoIff sys ch Reg (rangeToDao Y) a).mpr (hCl (rangeToDao Y) a hY hPa)))))))
      exOut (andR hW hExW) fun K hK =>
        ⟨fun Y => K (rangeFromDao Y),
         fun Y hY =>
           let hSt := andL hK (rangeFromDao Y) hY
           ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
            exOut (andL (andR hSt)) fun a ha =>
              ⟨a, (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩,
            fun a hRa => (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp (andR (andR hSt) a hRa)⟩,
         andR hK⟩⟩

def spec : Guard.Spec where
  id := "sb_persistent_compat_iff"
  wenZh := "持相充要"
  wenEn := "sb_persistent_compat_iff"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_persistent_compat_iff
  daoThm := ``Dao.Alignment.Theory.CompatCore.persistentCompatibilityIff
  daoFile := "formal/Dao/Alignment/Theory/CompatCore.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_Range, ``Range, ``rangeLeftInv)]
  helpers := [``eqSymm, ``eqSubst, ``andL, ``andR, ``andIn, ``exOut, ``exIn,
    ``rangeToDao, ``rangeFromDao, ``sysLift, ``sysFromDao, ``chOpt,
    ``obsNextOptIff, ``obsPresOptIff, ``obsNextDaoIff, ``obsPresDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional nonblocking-permission-region characterization of W_R; Option Act + PUnit lifting absorbs unused BoundarySystem witnesses constructively"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.PersistentCompatibilityIffBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PersistentCompatibilityIffBridge

/-! ## 3. `常游即全深|sb_free_forever_iff_all_depths` ↔ `CompatCore.freeForeverIffAllDepths` -/

namespace FreeForeverIffAllDepthsBridge

open WenCone.sb_free_forever_iff_all_depths
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop}
    (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)
def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)
theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)
theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

def rangeToDao {S : Type u} (X : DaoliKernelV2Export.sb_Range S) : Range S :=
  match X with | .mk _ m w => ⟨m, exOut w Exists.intro⟩
def rangeFromDao {S : Type u} (X : Range S) : DaoliKernelV2Export.sb_Range S :=
  .mk S X.mem (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S X.mem) exIn X.witness)
theorem rangeLeftInv {S : Type u} : ∀ X : DaoliKernelV2Export.sb_Range S, rangeFromDao (rangeToDao X) = X
  | .mk _ _ _ => Eq.refl _

def sysLift {S : Type u} {Act : Type v} (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) :
    BoundarySystem S (Option Act) PUnit.{1} PUnit.{1} :=
  match sys with
  | .mk _ _ fl on nx ser ord =>
    { actorWitness := PUnit.unit, bearerWitness := PUnit.unit, actWitness := none,
      floor := fl, bearerFloor := fun _ s => fl s, floorImpliesBearer := fun _ _ h => h,
      on := fun s oa => match oa with | none => False | some a => on s a,
      next := fun s oa t => match oa with | none => False | some a => nx s a t,
      onSerial := fun s oa hOn => match oa, hOn with | some a, hA => exOut (ser s a hA) Exists.intro,
      ordinaryEnabled := fun s oa => match oa with | none => False | some a => ord s a }

def sysFromDao {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : DaoliKernelV2Export.sb_BoundarySystem S Act :=
  .mk S Act sys.floor sys.on sys.next
    (fun s a h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S (sys.next s a)) exIn (sys.onSerial s a h))
    sys.ordinaryEnabled

def chOpt {S : Type u} {Act : Type v} {Obs : Type y} (rep : S → Act → S → Obs) (o₀ : Obs) :
    ObsChannel S (Option Act) Obs :=
  ⟨fun s oa t => match oa with | none => o₀ | some a => rep s a t⟩

theorem obsNextOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a (rangeFromDao Y) ↔
      ObsNext (sysLift sys) (chOpt rep o₀) X (some a) Y :=
  match sys, X, Y with
  | .mk _ _ _ _ _ _ _, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔
      obsPreserves (sysLift sys) (chOpt rep o₀) Z X (some a) :=
  ⟨fun h => ⟨match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsViableOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep (rangeFromDao X) ↔
      obsViable (sysLift sys) (chOpt rep o₀) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
         exOut (andR hSt) fun a ha =>
           ⟨some a, (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn
       (fun Y hY =>
         let ⟨hFl, oa, hK⟩ := hPost (rangeToDao Y) hY
         andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
           (match oa, hK with
            | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
              | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
            | some a, hS => exIn a ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS)))
       hKX)⟩

theorem obsFreedomOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) :
    ∀ (k : Nat) (X : Range S),
      DaoliKernelV2Export.sb_obs_freedom S Act Obs sys rep (natFromDao k) (rangeFromDao X) ↔
        obsFreedom (sysLift sys) (chOpt rep o₀) k X
  | 0, X => obsViableOptIff sys rep o₀ X
  | k + 1, X =>
    ⟨fun h =>
      ⟨(obsViableOptIff sys rep o₀ X).mp (andL h),
       fun oa hO => match oa, hO with
         | some a, ⟨s, hs, hOrd⟩ =>
           let hK := andR h a (exIn s (andIn hs (match sys with | .mk _ _ _ _ _ _ _ => hOrd)))
           ⟨andL hK, fun Y hN =>
             (obsFreedomOptIff sys rep o₀ k Y).mp
               (andR hK (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN))⟩⟩,
     fun ⟨hV, hAll⟩ =>
       andIn ((obsViableOptIff sys rep o₀ X).mpr hV)
         (fun a hO =>
           let hK := hAll (some a) (exOut hO fun s hs =>
             ⟨s, andL hs, match sys with | .mk _ _ _ _ _ _ _ => andR hs⟩)
           andIn hK.1 fun Y hN =>
             (obsFreedomOptIff sys rep o₀ k (rangeToDao Y)).mpr
               (hK.2 (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
                 (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
                   (eqSymm (rangeLeftInv Y)) hN))))⟩

theorem obsFreeForeverOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_free_forever S Act Obs sys rep (rangeFromDao X) ↔
      obsFreeForever (sysLift sys) (chOpt rep o₀) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨(obsViableOptIff sys rep o₀ Y).mp (andL hSt),
         fun oa hO => match oa, hO with
           | some a, ⟨s, hs, hOrd⟩ =>
             (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp
               (andR hSt a (exIn s (andIn hs (match sys with | .mk _ _ _ _ _ _ _ => hOrd))))⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn
       (fun Y hY =>
         let ⟨hV, hAll⟩ := hPost (rangeToDao Y) hY
         andIn ((obsViableOptIff sys rep o₀ (rangeToDao Y)).mpr hV)
           (fun a hO =>
             (obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr
               (hAll (some a) (exOut hO fun s hs =>
                 ⟨s, andL hs, match sys with | .mk _ _ _ _ _ _ _ => andR hs⟩))))
       hKX)⟩

theorem obsNextDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report
      (rangeFromDao X) a (rangeFromDao Y) ↔ ObsNext sys ch X a Y :=
  match sys, ch, X, Y with
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_⟩, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs (sysFromDao sys) ch.report
      (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔ obsPreserves sys ch Z X a :=
  ⟨fun h => ⟨match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsViableDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_viable S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) ↔ obsViable sys ch X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
         exOut (andR hSt) fun a ha => ⟨a, (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hFl, a, hK⟩ := hPost (rangeToDao Y) hY
              andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
                (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hK))) hKX)⟩

theorem obsFreedomDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) :
    ∀ (k : Nat) (X : Range S),
      DaoliKernelV2Export.sb_obs_freedom S Act Obs (sysFromDao sys) ch.report (natFromDao k) (rangeFromDao X) ↔
        obsFreedom sys ch k X
  | 0, X => obsViableDaoIff sys ch X
  | k + 1, X =>
    ⟨fun h =>
      ⟨(obsViableDaoIff sys ch X).mp (andL h),
       fun a ⟨s, hs, hOrd⟩ =>
         let hK := andR h a (exIn s (andIn hs (match sys with | ⟨_, _, _, _, _, _, _, _, _, _⟩ => hOrd)))
         ⟨let hCE : DaoliKernelV2Export.sb_common_enabled S Act (sysFromDao sys) (rangeFromDao X) a := andL hK
          match sys, X, hCE with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hC => hC,
          fun Y hN => (obsFreedomDaoIff sys ch k Y).mp
            (andR hK (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN))⟩⟩,
     fun ⟨hV, hAll⟩ =>
       andIn ((obsViableDaoIff sys ch X).mpr hV)
         (fun a hO =>
           let hK := hAll a (exOut hO fun s hs =>
             ⟨s, andL hs, match sys with | ⟨_, _, _, _, _, _, _, _, _, _⟩ => andR hs⟩)
           andIn (let hCE := hK.1; match sys, X, hCE with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hC => hC)
             fun Y hN => (obsFreedomDaoIff sys ch k (rangeToDao Y)).mpr
               (hK.2 (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
                 (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
                   (eqSymm (rangeLeftInv Y)) hN))))⟩

theorem obsFreeForeverDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_free_forever S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) ↔
      obsFreeForever sys ch X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨(obsViableDaoIff sys ch Y).mp (andL hSt),
         fun a ⟨s, hs, hOrd⟩ =>
           (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp
             (andR hSt a (exIn s (andIn hs (match sys with | ⟨_, _, _, _, _, _, _, _, _, _⟩ => hOrd))))⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY =>
       let ⟨hV, hAll⟩ := hPost (rangeToDao Y) hY
       andIn ((obsViableDaoIff sys ch (rangeToDao Y)).mpr hV)
         (fun a hO =>
           (obsPresDaoIff sys ch K (rangeToDao Y) a).mpr
             (hAll a (exOut hO fun s hs =>
               ⟨s, andL hs, match sys with | ⟨_, _, _, _, _, _, _, _, _, _⟩ => andR hs⟩)))) hKX)⟩

namespace WenEntry
def conclusion.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (Act : Type u2) (Obs : Type u3)
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs)
    (X : DaoliKernelV2Export.sb_Range S),
    DaoliKernelV2Export.And
      (DaoliKernelV2Export.sb_obs_free_forever S Act Obs sys rep X →
       ∀ k : DaoliKernelV2Export.Nat, DaoliKernelV2Export.sb_obs_freedom S Act Obs sys rep k X)
      ((∀ k : DaoliKernelV2Export.Nat, DaoliKernelV2Export.sb_obs_freedom S Act Obs sys rep k X) →
       DaoliKernelV2Export.sb_obs_free_forever S Act Obs sys rep X)
end WenEntry

def WenStatement.{u1, u2, u3} : Prop := WenEntry.conclusion.{u1, u2, u3}

theorem wenStatementIsExport : WenStatement.{u, v, y} :=
  @DaoliKernelV2Export.sb_free_forever_iff_all_depths

namespace DaoEntry
def conclusion.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Act : Type u2} {I : Type u3} {B : Type u4} {Obs : Type u5}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S),
    obsFreeForever sys ch X ↔ ∀ k, obsFreedom sys ch k X
end DaoEntry

def DaoStatement.{u1, u2, u3, u4, u5} : Prop := DaoEntry.conclusion.{u1, u2, u3, u4, u5}

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.CompatCore.freeForeverIffAllDepths

theorem conclusionGlue (hDao : DaoEntry.conclusion.{u, v, 0, 0, y}) :
    WenEntry.conclusion.{u, v, y} :=
  fun _ _ _ sys rep X =>
    let withO₀ : ∀ {P : Prop}, DaoliKernelV2Export.sb_obs_viable _ _ _ sys rep X → (∀ _o₀, P) → P :=
      fun hV f =>
        Exists.rec (motive := fun _ => _)
          (fun s₀ _ => exOut hV fun _K hK =>
            exOut (andR (andL hK X (andR hK))) fun a₀ _ => f (rep s₀ a₀ s₀))
          (rangeToDao X).witness
    andIn
      (fun hInf k =>
        withO₀ (exOut hInf fun _K hK => andL (andL hK X (andR hK))) fun o₀ =>
          eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_freedom _ _ _ sys rep _ W) (rangeLeftInv X)
            (eqSubst (p := fun n => DaoliKernelV2Export.sb_obs_freedom _ _ _ sys rep n (rangeFromDao (rangeToDao X)))
              (natLeftInv k)
              ((obsFreedomOptIff sys rep o₀ (natToDao k) (rangeToDao X)).mpr
                ((hDao (sysLift sys) (chOpt rep o₀) (rangeToDao X)).mp
                  ((obsFreeForeverOptIff sys rep o₀ (rangeToDao X)).mp
                    (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_free_forever _ _ _ sys rep W)
                      (eqSymm (rangeLeftInv X)) hInf))
                  (natToDao k)))))
      (fun hAll =>
        withO₀ (hAll .zero) fun o₀ =>
          eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_free_forever _ _ _ sys rep W) (rangeLeftInv X)
            ((obsFreeForeverOptIff sys rep o₀ (rangeToDao X)).mpr
              ((hDao (sysLift sys) (chOpt rep o₀) (rangeToDao X)).mpr fun k =>
                (obsFreedomOptIff sys rep o₀ k (rangeToDao X)).mp
                  (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_freedom _ _ _ sys rep (natFromDao k) W)
                    (eqSymm (rangeLeftInv X)) (hAll (natFromDao k))))))

theorem wenFromDao : WenStatement.{u, v, y} :=
  conclusionGlue (@Dao.Alignment.Theory.CompatCore.freeForeverIffAllDepths)

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Act _ _ Obs} sys ch X =>
    let hW := DaoliKernelV2Export.sb_free_forever_iff_all_depths S Act Obs (sysFromDao sys) ch.report (rangeFromDao X)
    ⟨fun hInf k =>
       (obsFreedomDaoIff sys ch k X).mp
         (andL hW ((obsFreeForeverDaoIff sys ch X).mpr hInf) (natFromDao k)),
     fun hAll =>
       (obsFreeForeverDaoIff sys ch X).mp
         (andR hW fun k =>
           eqSubst (p := fun n => DaoliKernelV2Export.sb_obs_freedom S Act Obs (sysFromDao sys) ch.report n (rangeFromDao X))
             (natLeftInv k) ((obsFreedomDaoIff sys ch (natToDao k) X).mpr (hAll (natToDao k))))⟩

def spec : Guard.Spec where
  id := "sb_free_forever_iff_all_depths"
  wenZh := "常游即全深"
  wenEn := "sb_free_forever_iff_all_depths"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_free_forever_iff_all_depths
  daoThm := ``Dao.Alignment.Theory.CompatCore.freeForeverIffAllDepths
  daoFile := "formal/Dao/Alignment/Theory/CompatCore.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.sb_Range, ``Range, ``rangeLeftInv)]
  helpers := [``eqSymm, ``eqSubst, ``andL, ``andR, ``andIn, ``exOut, ``exIn,
    ``natToDao, ``natFromDao, ``natRightInv, ``rangeToDao, ``rangeFromDao,
    ``sysLift, ``sysFromDao, ``chOpt, ``obsNextOptIff, ``obsPresOptIff,
    ``obsViableOptIff, ``obsFreedomOptIff, ``obsFreeForeverOptIff,
    ``obsNextDaoIff, ``obsPresDaoIff, ``obsViableDaoIff, ``obsFreedomDaoIff,
    ``obsFreeForeverDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional F_inf^obs <-> forall k, F_k^obs transport over Nat/Range bijections; Option Act + PUnit lifting absorbs unused BoundarySystem witnesses constructively"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.FreeForeverIffAllDepthsBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end FreeForeverIffAllDepthsBridge

/-! ## 4. `空权持相即察活|sb_persistent_compat_empty_iff` ↔ `CompatBoundary.persistentCompatEmptyRightsIffObsViable` -/

namespace PersistentCompatEmptyRightsBridge

open WenCone.sb_persistent_compat_empty_iff
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.CompatBoundary

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop}
    (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def rangeToDao {S : Type u} (X : DaoliKernelV2Export.sb_Range S) : Range S :=
  match X with | .mk _ m w => ⟨m, exOut w Exists.intro⟩
def rangeFromDao {S : Type u} (X : Range S) : DaoliKernelV2Export.sb_Range S :=
  .mk S X.mem (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S X.mem) exIn X.witness)
theorem rangeLeftInv {S : Type u} : ∀ X : DaoliKernelV2Export.sb_Range S, rangeFromDao (rangeToDao X) = X
  | .mk _ _ _ => Eq.refl _

def sysLift {S : Type u} {Act : Type v} (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) :
    BoundarySystem S (Option Act) PUnit.{1} PUnit.{1} :=
  match sys with
  | .mk _ _ fl on nx ser ord =>
    { actorWitness := PUnit.unit, bearerWitness := PUnit.unit, actWitness := none,
      floor := fl, bearerFloor := fun _ s => fl s, floorImpliesBearer := fun _ _ h => h,
      on := fun s oa => match oa with | none => False | some a => on s a,
      next := fun s oa t => match oa with | none => False | some a => nx s a t,
      onSerial := fun s oa hOn => match oa, hOn with | some a, hA => exOut (ser s a hA) Exists.intro,
      ordinaryEnabled := fun s oa => match oa with | none => False | some a => ord s a }

def sysFromDao {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : DaoliKernelV2Export.sb_BoundarySystem S Act :=
  .mk S Act sys.floor sys.on sys.next
    (fun s a h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S (sys.next s a)) exIn (sys.onSerial s a h))
    sys.ordinaryEnabled

def chOpt {S : Type u} {Act : Type v} {Obs : Type y} (rep : S → Act → S → Obs) (o₀ : Obs) :
    ObsChannel S (Option Act) Obs :=
  ⟨fun s oa t => match oa with | none => o₀ | some a => rep s a t⟩

theorem obsNextOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a (rangeFromDao Y) ↔
      ObsNext (sysLift sys) (chOpt rep o₀) X (some a) Y :=
  match sys, X, Y with
  | .mk _ _ _ _ _ _ _, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔
      obsPreserves (sysLift sys) (chOpt rep o₀) Z X (some a) :=
  ⟨fun h => ⟨match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsNextDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report
      (rangeFromDao X) a (rangeFromDao Y) ↔ ObsNext sys ch X a Y :=
  match sys, ch, X, Y with
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_⟩, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs (sysFromDao sys) ch.report
      (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔ obsPreserves sys ch Z X a :=
  ⟨fun h => ⟨match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem persistOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (R : Range S → Act → Prop) (X : Range S) :
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
      (fun W a => R (rangeToDao W) a) (rangeFromDao X) ↔
    PersistentCompat (sysLift sys) (chOpt rep o₀)
      (fun Y oa => match oa with | none => False | some a => R Y a) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
         exOut (andL (andR hSt)) fun a ha =>
           ⟨some a, (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩,
         fun oa hR => match oa, hR with
           | some a, hRa =>
             (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp (andR (andR hSt) a hRa)⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY =>
       let ⟨hFl, ⟨oa, hK⟩, hAll⟩ := hPost (rangeToDao Y) hY
       andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
         (andIn
           (match oa, hK with
            | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
              | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
            | some a, hS => exIn a ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS))
           (fun a hRa => (obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr (hAll (some a) hRa)))) hKX)⟩

theorem obsViableOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep (rangeFromDao X) ↔
      obsViable (sysLift sys) (chOpt rep o₀) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
         exOut (andR hSt) fun a ha =>
           ⟨some a, (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY =>
       let ⟨hFl, oa, hK⟩ := hPost (rangeToDao Y) hY
       andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
         (match oa, hK with
          | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
            | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
          | some a, hS => exIn a ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS))) hKX)⟩

theorem empRWenEq {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs)
    (X : DaoliKernelV2Export.sb_Range S) :
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep (fun _ _ => DaoliKernelV2Export.False) X ↔
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep (fun _ _ => False) X :=
  ⟨fun h => exOut h fun K hK => exIn K (andIn (fun Y hY =>
     let hSt := andL hK Y hY
     andIn (andL hSt) (andIn (andL (andR hSt)) (fun _ hF => False.rec _ hF))) (andR hK)),
   fun h => exOut h fun K hK => exIn K (andIn (fun Y hY =>
     let hSt := andL hK Y hY
     andIn (andL hSt) (andIn (andL (andR hSt))
       (fun _ hF => DaoliKernelV2Export.False.rec (motive := fun _ => _) hF))) (andR hK))⟩

theorem empRDaoEq {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) (X : Range S) :
    PersistentCompat (sysLift sys) (chOpt rep o₀)
      (fun _ oa => match oa with | none => False | some _ => False) X ↔
    PersistentCompat (sysLift sys) (chOpt rep o₀) (fun _ _ => False) X :=
  ⟨fun ⟨K, hP, hKX⟩ => ⟨K, fun Y hY => let ⟨hF, hE, _⟩ := hP Y hY; ⟨hF, hE, fun _ h => False.rec _ h⟩, hKX⟩,
   fun ⟨K, hP, hKX⟩ => ⟨K, fun Y hY => let ⟨hF, hE, _⟩ := hP Y hY; ⟨hF, hE, fun oa h => match oa, h with | some _, hF' => False.rec _ hF'⟩, hKX⟩⟩

namespace WenEntry
def conclusion.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (Act : Type u2) (Obs : Type u3)
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs)
    (X : DaoliKernelV2Export.sb_Range S),
    DaoliKernelV2Export.And
      (DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
        (fun _ _ => DaoliKernelV2Export.False) X →
       DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep X)
      (DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep X →
       DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
        (fun _ _ => DaoliKernelV2Export.False) X)
end WenEntry

def WenStatement.{u1, u2, u3} : Prop := WenEntry.conclusion.{u1, u2, u3}

theorem wenStatementIsExport : WenStatement.{u, v, y} :=
  @DaoliKernelV2Export.sb_persistent_compat_empty_iff

namespace DaoEntry
def conclusion.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Act : Type u2} {I : Type u3} {B : Type u4} {Obs : Type u5}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S),
    PersistentCompat sys ch (fun _ _ => False) X ↔ obsViable sys ch X
end DaoEntry

def DaoStatement.{u1, u2, u3, u4, u5} : Prop := DaoEntry.conclusion.{u1, u2, u3, u4, u5}

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.CompatBoundary.persistentCompatEmptyRightsIffObsViable

theorem conclusionGlue (hDao : DaoEntry.conclusion.{u, v, 0, 0, y}) :
    WenEntry.conclusion.{u, v, y} :=
  fun _ _ _ sys rep X =>
    let withAct : ∀ {P : Prop}, (∃ _a : _, True) → (∀ _o₀, P) → P :=
      fun ⟨a₀, _⟩ f => Exists.rec (motive := fun _ => _) (fun s₀ _ => f (rep s₀ a₀ s₀)) (rangeToDao X).witness
    andIn
      (fun hW =>
        let hA := exOut hW fun _K hK => exOut (andL (andR (andL hK X (andR hK)))) fun a _ => ⟨a, True.intro⟩
        withAct hA fun o₀ =>
          eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_viable _ _ _ sys rep W) (rangeLeftInv X)
            ((obsViableOptIff sys rep o₀ (rangeToDao X)).mpr
              ((hDao (sysLift sys) (chOpt rep o₀) (rangeToDao X)).mp
                ((empRDaoEq sys rep o₀ (rangeToDao X)).mp
                  ((persistOptIff sys rep o₀ (fun _ _ => False) (rangeToDao X)).mp
                    (eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (fun _ _ => False) W)
                      (eqSymm (rangeLeftInv X)) ((empRWenEq sys rep X).mp hW)))))))
      (fun hV =>
        let hA := exOut hV fun _K hK => exOut (andR (andL hK X (andR hK))) fun a _ => ⟨a, True.intro⟩
        withAct hA fun o₀ =>
          (empRWenEq sys rep X).mpr
            (eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (fun _ _ => False) W)
              (rangeLeftInv X)
              ((persistOptIff sys rep o₀ (fun _ _ => False) (rangeToDao X)).mpr
                ((empRDaoEq sys rep o₀ (rangeToDao X)).mpr
                  ((hDao (sysLift sys) (chOpt rep o₀) (rangeToDao X)).mpr
                    ((obsViableOptIff sys rep o₀ (rangeToDao X)).mp
                      (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_viable _ _ _ sys rep W)
                        (eqSymm (rangeLeftInv X)) hV)))))))

theorem wenFromDao : WenStatement.{u, v, y} :=
  conclusionGlue (@Dao.Alignment.Theory.CompatBoundary.persistentCompatEmptyRightsIffObsViable)

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Act _ _ Obs} sys ch X =>
    let hW := DaoliKernelV2Export.sb_persistent_compat_empty_iff S Act Obs (sysFromDao sys) ch.report (rangeFromDao X)
    ⟨fun ⟨K, hPost, hKX⟩ =>
      let hPW : DaoliKernelV2Export.sb_PersistentCompat S Act Obs (sysFromDao sys) ch.report
          (fun _ _ => DaoliKernelV2Export.False) (rangeFromDao X) :=
        exIn (fun Y => K (rangeToDao Y))
          (andIn (fun Y hY =>
            let ⟨hFl, ⟨a, hEx⟩, _⟩ := hPost (rangeToDao Y) hY
            andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
              (andIn (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hEx))
                (fun _ hF => DaoliKernelV2Export.False.rec (motive := fun _ => _) hF))) hKX)
      exOut (andL hW hPW) fun K' hK' =>
        ⟨fun Y => K' (rangeFromDao Y),
         fun Y hY =>
           let hSt := andL hK' (rangeFromDao Y) hY
           ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
            exOut (andR hSt) fun a ha => ⟨a, (obsPresDaoIff sys ch (fun Z => K' (rangeFromDao Z)) Y a).mp ha⟩⟩,
         andR hK'⟩,
     fun ⟨K, hPost, hKX⟩ =>
      let hVW : DaoliKernelV2Export.sb_obs_viable S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) :=
        exIn (fun Y => K (rangeToDao Y))
          (andIn (fun Y hY =>
            let ⟨hFl, a, hEx⟩ := hPost (rangeToDao Y) hY
            andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
              (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hEx))) hKX)
      exOut (andR hW hVW) fun K' hK' =>
        ⟨fun Y => K' (rangeFromDao Y),
         fun Y hY =>
           let hSt := andL hK' (rangeFromDao Y) hY
           ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
            exOut (andL (andR hSt)) fun a ha => ⟨a, (obsPresDaoIff sys ch (fun Z => K' (rangeFromDao Z)) Y a).mp ha⟩,
            fun _ hF => False.rec _ hF⟩,
         andR hK'⟩⟩

def spec : Guard.Spec where
  id := "sb_persistent_compat_empty_iff"
  wenZh := "空权持相即察活"
  wenEn := "sb_persistent_compat_empty_iff"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_persistent_compat_empty_iff
  daoThm := ``Dao.Alignment.Theory.CompatBoundary.persistentCompatEmptyRightsIffObsViable
  daoFile := "formal/Dao/Alignment/Theory/CompatBoundary.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_Range, ``Range, ``rangeLeftInv)]
  helpers := [``eqSymm, ``eqSubst, ``andL, ``andR, ``andIn, ``exOut, ``exIn,
    ``rangeToDao, ``rangeFromDao, ``sysLift, ``sysFromDao, ``chOpt,
    ``obsNextOptIff, ``obsPresOptIff, ``obsNextDaoIff, ``obsPresDaoIff,
    ``persistOptIff, ``obsViableOptIff, ``empRWenEq, ``empRDaoEq]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional W_empty <-> V^obs equivalence; Option Act + PUnit lifting absorbs unused BoundarySystem witnesses constructively"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.PersistentCompatEmptyRightsBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PersistentCompatEmptyRightsBridge

/-! ## 5. `持相随权反单调|sb_persistent_compat_rights_antitone` ↔ `CompatBoundary.persistentCompatRightsAntitone` -/

namespace PersistentCompatRightsAntitoneBridge

open WenCone.sb_persistent_compat_rights_antitone
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.CompatBoundary

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop}
    (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def rangeToDao {S : Type u} (X : DaoliKernelV2Export.sb_Range S) : Range S :=
  match X with | .mk _ m w => ⟨m, exOut w Exists.intro⟩
def rangeFromDao {S : Type u} (X : Range S) : DaoliKernelV2Export.sb_Range S :=
  .mk S X.mem (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S X.mem) exIn X.witness)
theorem rangeLeftInv {S : Type u} : ∀ X : DaoliKernelV2Export.sb_Range S, rangeFromDao (rangeToDao X) = X
  | .mk _ _ _ => Eq.refl _

def sysLift {S : Type u} {Act : Type v} (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) :
    BoundarySystem S (Option Act) PUnit.{1} PUnit.{1} :=
  match sys with
  | .mk _ _ fl on nx ser ord =>
    { actorWitness := PUnit.unit, bearerWitness := PUnit.unit, actWitness := none,
      floor := fl, bearerFloor := fun _ s => fl s, floorImpliesBearer := fun _ _ h => h,
      on := fun s oa => match oa with | none => False | some a => on s a,
      next := fun s oa t => match oa with | none => False | some a => nx s a t,
      onSerial := fun s oa hOn => match oa, hOn with | some a, hA => exOut (ser s a hA) Exists.intro,
      ordinaryEnabled := fun s oa => match oa with | none => False | some a => ord s a }

def sysFromDao {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : DaoliKernelV2Export.sb_BoundarySystem S Act :=
  .mk S Act sys.floor sys.on sys.next
    (fun s a h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S (sys.next s a)) exIn (sys.onSerial s a h))
    sys.ordinaryEnabled

def chOpt {S : Type u} {Act : Type v} {Obs : Type y} (rep : S → Act → S → Obs) (o₀ : Obs) :
    ObsChannel S (Option Act) Obs :=
  ⟨fun s oa t => match oa with | none => o₀ | some a => rep s a t⟩

theorem obsNextOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a (rangeFromDao Y) ↔
      ObsNext (sysLift sys) (chOpt rep o₀) X (some a) Y :=
  match sys, X, Y with
  | .mk _ _ _ _ _ _ _, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔
      obsPreserves (sysLift sys) (chOpt rep o₀) Z X (some a) :=
  ⟨fun h => ⟨match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsNextDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report
      (rangeFromDao X) a (rangeFromDao Y) ↔ ObsNext sys ch X a Y :=
  match sys, ch, X, Y with
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_⟩, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs (sysFromDao sys) ch.report
      (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔ obsPreserves sys ch Z X a :=
  ⟨fun h => ⟨match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem persistOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (R : DaoliKernelV2Export.sb_Range S → Act → Prop) (X : Range S) :
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R (rangeFromDao X) ↔
    PersistentCompat (sysLift sys) (chOpt rep o₀)
      (fun Y oa => match oa with | none => False | some a => R (rangeFromDao Y) a) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY =>
        let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
         exOut (andL (andR hSt)) fun a ha =>
           ⟨some a, (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩,
         fun oa hR => match oa, hR with
           | some a, hRa =>
             (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp (andR (andR hSt) a hRa)⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY =>
       let ⟨hFl, ⟨oa, hK⟩, hAll⟩ := hPost (rangeToDao Y) hY
       andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
         (andIn
           (match oa, hK with
            | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
              | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
            | some a, hS => exIn a ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS))
           (fun a hRa => (obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr
             (hAll (some a) (eqSubst (p := fun W => R W a) (eqSymm (rangeLeftInv Y)) hRa))))) hKX)⟩

namespace WenEntry
def conclusion.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (Act : Type u2) (Obs : Type u3)
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs)
    (R1 R2 : DaoliKernelV2Export.sb_Range S → Act → Prop),
    (∀ Y a, R1 Y a → R2 Y a) →
    ∀ X, DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R2 X →
      DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R1 X
end WenEntry

def WenStatement.{u1, u2, u3} : Prop := WenEntry.conclusion.{u1, u2, u3}

theorem wenStatementIsExport : WenStatement.{u, v, y} :=
  @DaoliKernelV2Export.sb_persistent_compat_rights_antitone

namespace DaoEntry
def conclusion.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Act : Type u2} {I : Type u3} {B : Type u4} {Obs : Type u5}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs)
    {R₁ R₂ : Range S → Act → Prop},
    (∀ Y a, R₁ Y a → R₂ Y a) →
    ∀ {X : Range S}, PersistentCompat sys ch R₂ X → PersistentCompat sys ch R₁ X
end DaoEntry

def DaoStatement.{u1, u2, u3, u4, u5} : Prop := DaoEntry.conclusion.{u1, u2, u3, u4, u5}

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.CompatBoundary.persistentCompatRightsAntitone

theorem conclusionGlue (hDao : DaoEntry.conclusion.{u, v, 0, 0, y}) :
    WenEntry.conclusion.{u, v, y} :=
  fun _ _ _ sys rep R1 R2 hSub X hW =>
    Exists.rec (motive := fun _ => _)
      (fun s₀ _ =>
        exOut hW fun _K hK =>
          exOut (andL (andR (andL hK X (andR hK)))) fun a₀ _ =>
            let o₀ := rep s₀ a₀ s₀
            let hWL := (persistOptIff sys rep o₀ R2 (rangeToDao X)).mp
              (eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep R2 W)
                (eqSymm (rangeLeftInv X)) hW)
            let hRes := hDao (sysLift sys) (chOpt rep o₀)
              (R₁ := fun Y oa => match oa with | none => False | some a => R1 (rangeFromDao Y) a)
              (R₂ := fun Y oa => match oa with | none => False | some a => R2 (rangeFromDao Y) a)
              (fun Y oa h => match oa, h with | some a, h1 => hSub (rangeFromDao Y) a h1) hWL
            eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep R1 W)
              (rangeLeftInv X) ((persistOptIff sys rep o₀ R1 (rangeToDao X)).mpr hRes))
      (rangeToDao X).witness

theorem wenFromDao : WenStatement.{u, v, y} :=
  conclusionGlue (@Dao.Alignment.Theory.CompatBoundary.persistentCompatRightsAntitone)

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Act _ _ Obs} sys ch {R₁ R₂} hSub {X} ⟨K, hPost, hKX⟩ =>
    let hWWen : DaoliKernelV2Export.sb_PersistentCompat S Act Obs (sysFromDao sys) ch.report
        (fun Y a => R₂ (rangeToDao Y) a) (rangeFromDao X) :=
      exIn (fun Y => K (rangeToDao Y))
        (andIn (fun Y hY =>
          let ⟨hFl, ⟨a, hEx⟩, hAll⟩ := hPost (rangeToDao Y) hY
          andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
            (andIn (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hEx))
              (fun a' hR => (obsPresDaoIff sys ch K (rangeToDao Y) a').mpr (hAll a' hR)))) hKX)
    exOut (DaoliKernelV2Export.sb_persistent_compat_rights_antitone
        S Act Obs (sysFromDao sys) ch.report
        (fun Y a => R₁ (rangeToDao Y) a) (fun Y a => R₂ (rangeToDao Y) a)
        (fun Y a h => hSub (rangeToDao Y) a h) (rangeFromDao X) hWWen)
      fun K' hK' =>
        ⟨fun Y => K' (rangeFromDao Y),
         fun Y hY =>
           let hSt := andL hK' (rangeFromDao Y) hY
           ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
            exOut (andL (andR hSt)) fun a ha => ⟨a, (obsPresDaoIff sys ch (fun Z => K' (rangeFromDao Z)) Y a).mp ha⟩,
            fun a hR1 => (obsPresDaoIff sys ch (fun Z => K' (rangeFromDao Z)) Y a).mp (andR (andR hSt) a hR1)⟩,
         andR hK'⟩

def spec : Guard.Spec where
  id := "sb_persistent_compat_rights_antitone"
  wenZh := "持相随权反单调"
  wenEn := "sb_persistent_compat_rights_antitone"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_persistent_compat_rights_antitone
  daoThm := ``Dao.Alignment.Theory.CompatBoundary.persistentCompatRightsAntitone
  daoFile := "formal/Dao/Alignment/Theory/CompatBoundary.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_Range, ``Range, ``rangeLeftInv)]
  helpers := [``eqSymm, ``eqSubst, ``andL, ``andR, ``andIn, ``exOut, ``exIn,
    ``rangeToDao, ``rangeFromDao, ``sysLift, ``sysFromDao, ``chOpt,
    ``obsNextOptIff, ``obsPresOptIff, ``obsNextDaoIff, ``obsPresDaoIff, ``persistOptIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional rights-antitonicity transport for W_R; Option Act + PUnit lifting absorbs unused BoundarySystem witnesses constructively"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.PersistentCompatRightsAntitoneBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PersistentCompatRightsAntitoneBridge

/-! ## 6. `持相归约三律|sb_persistent_compat_reductions` ↔ `CompatBoundary.persistentCompatReductions` -/

namespace PersistentCompatReductionsBridge

open WenCone.sb_persistent_compat_reductions
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore
open Dao.Alignment.Theory.CompatBoundary

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop}
    (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def rangeToDao {S : Type u} (X : DaoliKernelV2Export.sb_Range S) : Range S :=
  match X with | .mk _ m w => ⟨m, exOut w Exists.intro⟩
def rangeFromDao {S : Type u} (X : Range S) : DaoliKernelV2Export.sb_Range S :=
  .mk S X.mem (Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S X.mem) exIn X.witness)
theorem rangeLeftInv {S : Type u} : ∀ X : DaoliKernelV2Export.sb_Range S, rangeFromDao (rangeToDao X) = X
  | .mk _ _ _ => Eq.refl _

def sysLift {S : Type u} {Act : Type v} (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) :
    BoundarySystem S (Option Act) PUnit.{1} PUnit.{1} :=
  match sys with
  | .mk _ _ fl on nx ser ord =>
    { actorWitness := PUnit.unit, bearerWitness := PUnit.unit, actWitness := none,
      floor := fl, bearerFloor := fun _ s => fl s, floorImpliesBearer := fun _ _ h => h,
      on := fun s oa => match oa with | none => False | some a => on s a,
      next := fun s oa t => match oa with | none => False | some a => nx s a t,
      onSerial := fun s oa hOn => match oa, hOn with | some a, hA => exOut (ser s a hA) Exists.intro,
      ordinaryEnabled := fun s oa => match oa with | none => False | some a => ord s a }

def sysFromDao {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) : DaoliKernelV2Export.sb_BoundarySystem S Act :=
  .mk S Act sys.floor sys.on sys.next
    (fun s a h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists S (sys.next s a)) exIn (sys.onSerial s a h))
    sys.ordinaryEnabled

def chOpt {S : Type u} {Act : Type v} {Obs : Type y} (rep : S → Act → S → Obs) (o₀ : Obs) :
    ObsChannel S (Option Act) Obs :=
  ⟨fun s oa t => match oa with | none => o₀ | some a => rep s a t⟩

theorem obsNextOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a (rangeFromDao Y) ↔
      ObsNext (sysLift sys) (chOpt rep o₀) X (some a) Y :=
  match sys, X, Y with
  | .mk _ _ _ _ _ _ _, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs sys rep (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔
      obsPreserves (sysLift sys) (chOpt rep o₀) Z X (some a) :=
  ⟨fun h => ⟨match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextOptIff sys rep o₀ X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | .mk _ _ _ _ _ _ _, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextOptIff sys rep o₀ X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs sys rep (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem obsViableOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep (rangeFromDao X) ↔ obsViable (sysLift sys) (chOpt rep o₀) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY => let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
         exOut (andR hSt) fun a ha => ⟨some a, (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hFl, oa, hK⟩ := hPost (rangeToDao Y) hY
       andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
         (match oa, hK with
          | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
            | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
          | some a, hS => exIn a ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS))) hKX)⟩

theorem persistOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs)
    (R : DaoliKernelV2Export.sb_Range S → Act → Prop) (X : Range S) :
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R (rangeFromDao X) ↔
    PersistentCompat (sysLift sys) (chOpt rep o₀)
      (fun Y oa => match oa with | none => False | some a => R (rangeFromDao Y) a) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY => let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ sys (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | .mk _ _ _ _ _ _ _, ⟨_, _⟩, hF => hF,
         exOut (andL (andR hSt)) fun a ha =>
           ⟨some a, (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩,
         fun oa hR => match oa, hR with
           | some a, hRa =>
             (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp (andR (andR hSt) a hRa)⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hFl, ⟨oa, hK⟩, hAll⟩ := hPost (rangeToDao Y) hY
       andIn (match sys, Y with | .mk _ _ _ _ _ _ _, .mk _ _ _ => hFl)
         (andIn
           (match oa, hK with
            | none, hN => match sys, (rangeToDao Y).witness, hN.1 with
              | .mk _ _ _ _ _ _ _, ⟨s, hs⟩, hC => False.rec _ (hC s hs)
            | some a, hS => exIn a ((obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr hS))
           (fun a hRa => (obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr
             (hAll (some a) (eqSubst (p := fun W => R W a) (eqSymm (rangeLeftInv Y)) hRa))))) hKX)⟩

theorem freeForeverOptIff {S : Type u} {Act : Type v} {Obs : Type y}
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs) (o₀ : Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_free_forever S Act Obs sys rep (rangeFromDao X) ↔
      obsFreeForever (sysLift sys) (chOpt rep o₀) X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY => let hSt := andL hK (rangeFromDao Y) hY
        ⟨(obsViableOptIff sys rep o₀ Y).mp (andL hSt),
         fun oa hO => match oa, hO with
           | some a, ⟨s, hs, hOrd⟩ =>
             (obsPresOptIff sys rep o₀ (fun Z => K (rangeFromDao Z)) Y a).mp
               (andR hSt a (exIn s (andIn hs (match sys with | .mk _ _ _ _ _ _ _ => hOrd))))⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hV, hAll⟩ := hPost (rangeToDao Y) hY
       andIn ((obsViableOptIff sys rep o₀ (rangeToDao Y)).mpr hV)
         (fun a hO =>
           (obsPresOptIff sys rep o₀ K (rangeToDao Y) a).mpr
             (hAll (some a) (exOut hO fun s hs =>
               ⟨s, andL hs, match sys with | .mk _ _ _ _ _ _ _ => andR hs⟩)))) hKX)⟩

theorem obsNextDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) (a : Act) (Y : Range S) :
    DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report
      (rangeFromDao X) a (rangeFromDao Y) ↔ ObsNext sys ch X a Y :=
  match sys, ch, X, Y with
  | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_⟩, ⟨_, _⟩, ⟨_, _⟩ =>
    ⟨fun h => ⟨andL h, exOut (andR h) fun o ho => ⟨o, fun t =>
        ⟨fun ht => exOut (andL (ho t) ht) fun s hs =>
           ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩,
         fun ⟨s, hs, hSt, hRep⟩ =>
           andR (ho t) (exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))⟩⟩⟩,
     fun ⟨hC, o, ho⟩ => andIn hC (exIn o fun t =>
       andIn
         (fun ht => let ⟨s, hs, hSt, hRep⟩ := (ho t).mp ht
                    exIn s (andIn hs (andIn hSt ((eqIff _ _).mpr hRep))))
         (fun hw => exOut hw fun s hs =>
                    (ho t).mpr ⟨s, andL hs, andL (andR hs), (eqIff _ _).mp (andR (andR hs))⟩))⟩

theorem obsPresDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (Z : Range S → Prop) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_obs_preserves S Act Obs (sysFromDao sys) ch.report
      (fun W => Z (rangeToDao W)) (rangeFromDao X) a ↔ obsPreserves sys ch Z X a :=
  ⟨fun h => ⟨match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => andL h,
             fun Y hN => andR h (rangeFromDao Y) ((obsNextDaoIff sys ch X a Y).mpr hN)⟩,
   fun ⟨hC, hN⟩ => andIn
     (match sys, X with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩ => hC)
     (fun Y hO => hN (rangeToDao Y) ((obsNextDaoIff sys ch X a (rangeToDao Y)).mp
       (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_next S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) a W)
         (eqSymm (rangeLeftInv Y)) hO)))⟩

theorem frozenDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x}
    (sys : BoundarySystem S Act I B) (X : Range S) (a : Act) :
    DaoliKernelV2Export.sb_frozen_menu S Act (sysFromDao sys) (rangeFromDao X) a ↔ frozenMenu sys X a :=
  ⟨fun h => exOut h fun s hs => ⟨s, andL hs, match sys with | ⟨_, _, _, _, _, _, _, _, _, _⟩ => andR hs⟩,
   fun ⟨s, hs, hOrd⟩ => exIn s (andIn hs (match sys with | ⟨_, _, _, _, _, _, _, _, _, _⟩ => hOrd))⟩

theorem obsViableDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_viable S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) ↔ obsViable sys ch X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY => let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
         exOut (andR hSt) fun a ha => ⟨a, (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hFl, a, hK⟩ := hPost (rangeToDao Y) hY
              andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
                (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hK))) hKX)⟩

theorem persistDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (R : Range S → Act → Prop) (X : Range S) :
    DaoliKernelV2Export.sb_PersistentCompat S Act Obs (sysFromDao sys) ch.report
      (fun Y a => R (rangeToDao Y) a) (rangeFromDao X) ↔ PersistentCompat sys ch R X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY => let hSt := andL hK (rangeFromDao Y) hY
        ⟨let hFl' : DaoliKernelV2Export.sb_obs_floor _ _ (sysFromDao sys) (rangeFromDao Y) := andL hSt; match sys, Y, hFl' with | ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩, hF => hF,
         exOut (andL (andR hSt)) fun a ha => ⟨a, (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp ha⟩,
         fun a hR => (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp (andR (andR hSt) a hR)⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hFl, ⟨a, hEx⟩, hAll⟩ := hPost (rangeToDao Y) hY
              andIn (match sys, Y with | ⟨_, _, _, _, _, _, _, _, _, _⟩, .mk _ _ _ => hFl)
                (andIn (exIn a ((obsPresDaoIff sys ch K (rangeToDao Y) a).mpr hEx))
                  (fun a' hR => (obsPresDaoIff sys ch K (rangeToDao Y) a').mpr (hAll a' hR)))) hKX)⟩

theorem freeForeverDaoIff {S : Type u} {Act : Type v} {I : Type w} {B : Type x} {Obs : Type y}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs) (X : Range S) :
    DaoliKernelV2Export.sb_obs_free_forever S Act Obs (sysFromDao sys) ch.report (rangeFromDao X) ↔
      obsFreeForever sys ch X :=
  ⟨fun h => exOut h fun K hK =>
     ⟨fun Y => K (rangeFromDao Y),
      fun Y hY => let hSt := andL hK (rangeFromDao Y) hY
        ⟨(obsViableDaoIff sys ch Y).mp (andL hSt),
         fun a hO => (obsPresDaoIff sys ch (fun Z => K (rangeFromDao Z)) Y a).mp
           (andR hSt a ((frozenDaoIff sys Y a).mpr hO))⟩,
      andR hK⟩,
   fun ⟨K, hPost, hKX⟩ => exIn (fun Y => K (rangeToDao Y))
     (andIn (fun Y hY => let ⟨hV, hAll⟩ := hPost (rangeToDao Y) hY
              andIn ((obsViableDaoIff sys ch (rangeToDao Y)).mpr hV)
                (fun a hO => (obsPresDaoIff sys ch K (rangeToDao Y) a).mpr
                  (hAll a ((frozenDaoIff sys (rangeToDao Y) a).mp hO)))) hKX)⟩

namespace WenEntry
def conclusion.{u1, u2, u3} : Prop :=
  ∀ (S : Type u1) (Act : Type u2) (Obs : Type u3)
    (sys : DaoliKernelV2Export.sb_BoundarySystem S Act) (rep : S → Act → S → Obs),
    (∀ Y, DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep Y →
      DaoliKernelV2Export.Exists.{u2 + 1} Act fun a => DaoliKernelV2Export.sb_frozen_menu S Act sys Y a) →
    DaoliKernelV2Export.And
      (∀ X, DaoliKernelV2Export.And
        (DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
          (fun _ _ => DaoliKernelV2Export.False) X →
         DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep X)
        (DaoliKernelV2Export.sb_obs_viable S Act Obs sys rep X →
         DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
          (fun _ _ => DaoliKernelV2Export.False) X))
      (DaoliKernelV2Export.And
        (∀ R1 R2, (∀ Y a, R1 Y a → R2 Y a) →
          ∀ X, DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R2 X →
            DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep R1 X)
        (∀ X, DaoliKernelV2Export.And
          (DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
            (DaoliKernelV2Export.sb_frozen_menu S Act sys) X →
           DaoliKernelV2Export.sb_obs_free_forever S Act Obs sys rep X)
          (DaoliKernelV2Export.sb_obs_free_forever S Act Obs sys rep X →
           DaoliKernelV2Export.sb_PersistentCompat S Act Obs sys rep
            (DaoliKernelV2Export.sb_frozen_menu S Act sys) X)))
end WenEntry

def WenStatement.{u1, u2, u3} : Prop := WenEntry.conclusion.{u1, u2, u3}

theorem wenStatementIsExport : WenStatement.{u, v, y} :=
  @DaoliKernelV2Export.sb_persistent_compat_reductions

namespace DaoEntry
def conclusion.{u1, u2, u3, u4, u5} : Prop :=
  ∀ {S : Type u1} {Act : Type u2} {I : Type u3} {B : Type u4} {Obs : Type u5}
    (sys : BoundarySystem S Act I B) (ch : ObsChannel S Act Obs),
    (∀ Y, obsViable sys ch Y → ∃ a, frozenMenu sys Y a) →
    (∀ X, PersistentCompat sys ch (fun _ _ => False) X ↔ obsViable sys ch X) ∧
    (∀ (R₁ R₂ : Range S → Act → Prop),
      (∀ Y a, R₁ Y a → R₂ Y a) →
      ∀ X, PersistentCompat sys ch R₂ X → PersistentCompat sys ch R₁ X) ∧
    (∀ X, PersistentCompat sys ch (frozenMenu sys) X ↔ obsFreeForever sys ch X)
end DaoEntry

def DaoStatement.{u1, u2, u3, u4, u5} : Prop := DaoEntry.conclusion.{u1, u2, u3, u4, u5}

theorem daoStatementIsDao : DaoStatement.{u, v, w, x, y} :=
  @Dao.Alignment.Theory.CompatBoundary.persistentCompatReductions

theorem conclusionGlue (hDao : DaoEntry.conclusion.{u, v, 0, 0, y}) :
    WenEntry.conclusion.{u, v, y} :=
  fun _ _ _ sys rep hFallback =>
    let dropFb : ∀ o₀ Y, obsViable (sysLift sys) (chOpt rep o₀) Y → ∃ oa, frozenMenu (sysLift sys) Y oa :=
      fun o₀ Y hVY =>
        exOut (hFallback (rangeFromDao Y) ((obsViableOptIff sys rep o₀ Y).mpr hVY)) fun a ha =>
          exOut ha fun s hs => ⟨some a, s, andL hs, match sys with | .mk _ _ _ _ _ _ _ => andR hs⟩
    let withAct : ∀ {P : Prop} (_X : DaoliKernelV2Export.sb_Range _), (∃ _a : _, True) → (∀ _o₀, P) → P :=
      fun X ⟨a₀, _⟩ f => Exists.rec (motive := fun _ => _) (fun s₀ _ => f (rep s₀ a₀ s₀)) (rangeToDao X).witness
    let empW2D : ∀ o₀ (X : Range _),
        DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (fun _ _ => DaoliKernelV2Export.False) (rangeFromDao X) →
        PersistentCompat (sysLift sys) (chOpt rep o₀) (fun _ _ => False) X :=
      fun o₀ X hW =>
        let hW' := (persistOptIff sys rep o₀ (fun _ _ => DaoliKernelV2Export.False) X).mp hW
        match hW' with
        | ⟨K, hP, hKX⟩ => ⟨K, fun Y hY => let ⟨hF, hE, _⟩ := hP Y hY; ⟨hF, hE, fun _ h => False.rec _ h⟩, hKX⟩
    let empD2W : ∀ o₀ (X : Range _),
        PersistentCompat (sysLift sys) (chOpt rep o₀) (fun _ _ => False) X →
        DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (fun _ _ => DaoliKernelV2Export.False) (rangeFromDao X) :=
      fun o₀ X ⟨K, hP, hKX⟩ =>
        (persistOptIff sys rep o₀ (fun _ _ => DaoliKernelV2Export.False) X).mpr
          ⟨K, fun Y hY => let ⟨hF, hE, _⟩ := hP Y hY; ⟨hF, hE, fun oa h =>
            match oa, h with | some _, hF' => DaoliKernelV2Export.False.rec (motive := fun _ => _) hF'⟩, hKX⟩
    let ordW2D : ∀ o₀ (X : Range _),
        DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (DaoliKernelV2Export.sb_frozen_menu _ _ sys) (rangeFromDao X) →
        PersistentCompat (sysLift sys) (chOpt rep o₀) (frozenMenu (sysLift sys)) X :=
      fun o₀ X hW =>
        match (persistOptIff sys rep o₀ (DaoliKernelV2Export.sb_frozen_menu _ _ sys) X).mp hW with
        | ⟨K, hP, hKX⟩ => ⟨K, fun Y hY => let ⟨hF, hE, hAll⟩ := hP Y hY;
            ⟨hF, hE, fun oa hO => match oa, hO with
              | some a, ⟨s, hs, hOrd⟩ => hAll (some a) (exIn s (andIn hs (match sys with | .mk _ _ _ _ _ _ _ => hOrd)))⟩, hKX⟩
    let ordD2W : ∀ o₀ (X : Range _),
        PersistentCompat (sysLift sys) (chOpt rep o₀) (frozenMenu (sysLift sys)) X →
        DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (DaoliKernelV2Export.sb_frozen_menu _ _ sys) (rangeFromDao X) :=
      fun o₀ X ⟨K, hP, hKX⟩ =>
        (persistOptIff sys rep o₀ (DaoliKernelV2Export.sb_frozen_menu _ _ sys) X).mpr
          ⟨K, fun Y hY => let ⟨hF, hE, hAll⟩ := hP Y hY;
            ⟨hF, hE, fun oa hO => match oa, hO with
              | some a, hO' => hAll (some a) (exOut hO' fun s hs =>
                  ⟨s, andL hs, match sys with | .mk _ _ _ _ _ _ _ => andR hs⟩)⟩, hKX⟩
    andIn
      (fun X => andIn
        (fun hW =>
          withAct X (exOut hW fun _K hK => exOut (andL (andR (andL hK X (andR hK)))) fun a _ => ⟨a, True.intro⟩) fun o₀ =>
            eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_viable _ _ _ sys rep W) (rangeLeftInv X)
              ((obsViableOptIff sys rep o₀ (rangeToDao X)).mpr
                (((hDao (sysLift sys) (chOpt rep o₀) (dropFb o₀)).1 (rangeToDao X)).mp
                  (empW2D o₀ (rangeToDao X)
                    (eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (fun _ _ => DaoliKernelV2Export.False) W)
                      (eqSymm (rangeLeftInv X)) hW)))))
        (fun hV =>
          withAct X (exOut hV fun _K hK => exOut (andR (andL hK X (andR hK))) fun a _ => ⟨a, True.intro⟩) fun o₀ =>
            eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (fun _ _ => DaoliKernelV2Export.False) W) (rangeLeftInv X)
              (empD2W o₀ (rangeToDao X)
                (((hDao (sysLift sys) (chOpt rep o₀) (dropFb o₀)).1 (rangeToDao X)).mpr
                  ((obsViableOptIff sys rep o₀ (rangeToDao X)).mp
                    (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_viable _ _ _ sys rep W)
                      (eqSymm (rangeLeftInv X)) hV))))))
      (andIn
        (fun R1 R2 hSub X hW =>
          withAct X (exOut hW fun _K hK => exOut (andL (andR (andL hK X (andR hK)))) fun a _ => ⟨a, True.intro⟩) fun o₀ =>
            eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep R1 W) (rangeLeftInv X)
              ((persistOptIff sys rep o₀ R1 (rangeToDao X)).mpr
                ((hDao (sysLift sys) (chOpt rep o₀) (dropFb o₀)).2.1
                  (fun Y oa => match oa with | none => False | some a => R1 (rangeFromDao Y) a)
                  (fun Y oa => match oa with | none => False | some a => R2 (rangeFromDao Y) a)
                  (fun Y oa h => match oa, h with | some a, h1 => hSub (rangeFromDao Y) a h1)
                  (rangeToDao X)
                  ((persistOptIff sys rep o₀ R2 (rangeToDao X)).mp
                    (eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep R2 W)
                      (eqSymm (rangeLeftInv X)) hW)))))
        (fun X => andIn
          (fun hW =>
            withAct X (exOut hW fun _K hK => exOut (andL (andR (andL hK X (andR hK)))) fun a _ => ⟨a, True.intro⟩) fun o₀ =>
              eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_free_forever _ _ _ sys rep W) (rangeLeftInv X)
                ((freeForeverOptIff sys rep o₀ (rangeToDao X)).mpr
                  (((hDao (sysLift sys) (chOpt rep o₀) (dropFb o₀)).2.2 (rangeToDao X)).mp
                    (ordW2D o₀ (rangeToDao X)
                      (eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (DaoliKernelV2Export.sb_frozen_menu _ _ sys) W)
                        (eqSymm (rangeLeftInv X)) hW)))))
          (fun hInf =>
            withAct X (exOut hInf fun _K hK => exOut (andL (andL hK X (andR hK))) fun _Kv hKv =>
                exOut (andR (andL hKv X (andR hKv))) fun a _ => ⟨a, True.intro⟩) fun o₀ =>
              eqSubst (p := fun W => DaoliKernelV2Export.sb_PersistentCompat _ _ _ sys rep (DaoliKernelV2Export.sb_frozen_menu _ _ sys) W) (rangeLeftInv X)
                (ordD2W o₀ (rangeToDao X)
                  (((hDao (sysLift sys) (chOpt rep o₀) (dropFb o₀)).2.2 (rangeToDao X)).mpr
                    ((freeForeverOptIff sys rep o₀ (rangeToDao X)).mp
                      (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_free_forever _ _ _ sys rep W)
                        (eqSymm (rangeLeftInv X)) hInf)))))))

theorem wenFromDao : WenStatement.{u, v, y} :=
  conclusionGlue (@Dao.Alignment.Theory.CompatBoundary.persistentCompatReductions)

theorem daoFromWen : DaoStatement.{u, v, w, x, y} :=
  fun {S Act _ _ Obs} sys ch hFallback =>
    let hW := DaoliKernelV2Export.sb_persistent_compat_reductions S Act Obs (sysFromDao sys) ch.report
      (fun Y hVY =>
        let ⟨a, hO⟩ := hFallback (rangeToDao Y)
          ((obsViableDaoIff sys ch (rangeToDao Y)).mp
            (eqSubst (p := fun W => DaoliKernelV2Export.sb_obs_viable S Act Obs (sysFromDao sys) ch.report W)
              (eqSymm (rangeLeftInv Y)) hVY))
        exIn a ((frozenDaoIff sys (rangeToDao Y) a).mpr hO))
    ⟨fun X =>
      let r1 := andL hW (rangeFromDao X)
      ⟨fun ⟨K, hP, hKX⟩ => (obsViableDaoIff sys ch X).mp
         (andL r1 ((persistDaoIff sys ch (fun _ _ => DaoliKernelV2Export.False) X).mpr
           ⟨K, fun Y hY => let ⟨hF, hE, _⟩ := hP Y hY; ⟨hF, hE, fun _ h => DaoliKernelV2Export.False.rec (motive := fun _ => _) h⟩, hKX⟩)),
       fun hV =>
         match (persistDaoIff sys ch (fun _ _ => DaoliKernelV2Export.False) X).mp
           (andR r1 ((obsViableDaoIff sys ch X).mpr hV)) with
         | ⟨K, hP, hKX⟩ => ⟨K, fun Y hY => let ⟨hF, hE, _⟩ := hP Y hY; ⟨hF, hE, fun _ h => False.rec _ h⟩, hKX⟩⟩,
     fun R1 R2 hSub X hP =>
       (persistDaoIff sys ch R1 X).mp
         (andL (andR hW) (fun Y a => R1 (rangeToDao Y) a) (fun Y a => R2 (rangeToDao Y) a)
           (fun Y a h => hSub (rangeToDao Y) a h) (rangeFromDao X) ((persistDaoIff sys ch R2 X).mpr hP)),
     fun X =>
       let r3 := andR (andR hW) (rangeFromDao X)
       ⟨fun ⟨K, hP, hKX⟩ => (freeForeverDaoIff sys ch X).mp
          (andL r3 ((persistDaoIff sys ch (fun Y a => DaoliKernelV2Export.sb_frozen_menu S Act (sysFromDao sys) (rangeFromDao Y) a) X).mpr
            ⟨K, fun Y hY => let ⟨hF, hE, hAll⟩ := hP Y hY;
              ⟨hF, hE, fun a hO => hAll a ((frozenDaoIff sys Y a).mp hO)⟩, hKX⟩)),
        fun hInf =>
          match (persistDaoIff sys ch (fun Y a => DaoliKernelV2Export.sb_frozen_menu S Act (sysFromDao sys) (rangeFromDao Y) a) X).mp
            (andR r3 ((freeForeverDaoIff sys ch X).mpr hInf)) with
          | ⟨K, hP, hKX⟩ => ⟨K, fun Y hY => let ⟨hF, hE, hAll⟩ := hP Y hY;
              ⟨hF, hE, fun a hO => hAll a ((frozenDaoIff sys Y a).mpr hO)⟩, hKX⟩⟩⟩

def spec : Guard.Spec where
  id := "sb_persistent_compat_reductions"
  wenZh := "持相归约三律"
  wenEn := "sb_persistent_compat_reductions"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_persistent_compat_reductions
  daoThm := ``Dao.Alignment.Theory.CompatBoundary.persistentCompatReductions
  daoFile := "formal/Dao/Alignment/Theory/CompatBoundary.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_Range, ``Range, ``rangeLeftInv)]
  helpers := [``eqSymm, ``eqSubst, ``andL, ``andR, ``andIn, ``exOut, ``exIn,
    ``rangeToDao, ``rangeFromDao, ``sysLift, ``sysFromDao, ``chOpt,
    ``obsNextOptIff, ``obsPresOptIff, ``obsViableOptIff, ``persistOptIff, ``freeForeverOptIff,
    ``obsNextDaoIff, ``obsPresDaoIff, ``frozenDaoIff, ``obsViableDaoIff, ``persistDaoIff, ``freeForeverDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional Half I reduction bundle (W_empty <-> V^obs, rights antitone, W_O <-> F_inf^obs); Option Act + PUnit lifting absorbs unused BoundarySystem witnesses constructively"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.PersistentCompatReductionsBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end PersistentCompatReductionsBridge

/-! ## 7. `非写闭即有气隔切|sb_not_write_closure_iff_airgap_cut` ↔ `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut` -/

namespace NotWriteClosureIffAirGapCutBridge

open WenCone.sb_not_write_closure_iff_airgap_cut
open Dao.Core.Kernel.Observation

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩
theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => falseIff.mp (h hp), fun h hp => falseIff.mpr (h hp)⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b) Or.inl Or.inr h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b) (DaoliKernelV2Export.Or.inl a b) (DaoliKernelV2Export.Or.inr a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop} (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

theorem writeReachIff {V : Type u} (E : V → V → Prop) (a b : V) :
    DaoliKernelV2Export.sb_WriteReach V E a b ↔ WriteReach ⟨E⟩ a b :=
  ⟨fun h => DaoliKernelV2Export.sb_WriteReach.rec (motive := fun x y _ => WriteReach ⟨E⟩ x y)
     (fun _ _ hE => .one hE) (fun _ _ _ hE _ ih => .more hE ih) h,
   fun h => WriteReach.rec (motive := fun x y _ => DaoliKernelV2Export.sb_WriteReach V E x y)
     (fun hE => .one V E _ _ hE) (fun hE _ ih => .more V E _ _ _ hE ih) h⟩

theorem writeClosureIff {V : Type u} (E : V → V → Prop) (W : V → Prop) (v : V) :
    DaoliKernelV2Export.sb_WriteClosure V E W v ↔ WriteClosure ⟨E⟩ W v :=
  ⟨fun h => match (orIff _ _).mp h with
     | .inl hW => .inl hW
     | .inr hEx => .inr (exOut hEx fun p hp => ⟨p, andL hp, (writeReachIff E p v).mp (andR hp)⟩),
   fun h => (orIff _ _).mpr <| match h with
     | .inl hW => .inl hW
     | .inr ⟨p, hp, hR⟩ => .inr (exIn p (andIn hp ((writeReachIff E p v).mpr hR)))⟩

theorem airGapNeIff {V : Type u} (E : V → V → Prop) (W : V → Prop) (a : V) :
    DaoliKernelV2Export.sb_Nonempty (DaoliKernelV2Export.sb_AirGapCut V E W a) ↔ Nonempty (AirGapCut ⟨E⟩ W a) :=
  ⟨fun h => DaoliKernelV2Export.sb_Nonempty.rec (motive := fun _ => Nonempty (AirGapCut ⟨E⟩ W a))
     (fun cut => DaoliKernelV2Export.sb_AirGapCut.rec (motive := fun _ => Nonempty (AirGapCut ⟨E⟩ W a))
       (fun sh anc disj bwd => Nonempty.intro (AirGapCut.mk sh anc
         (fun v hW hSh => falseIff.mp (disj v hW hSh)) bwd)) cut) h,
   fun ⟨cut⟩ => .intro _ (.mk V E W a cut.shielded cut.anchorIn
     (fun v hW hSh => falseIff.mpr (cut.policyDisjoint v hW hSh)) cut.backwardClosed)⟩

namespace WenEntry
def conclusion.{u1} {V : Type u1} (E : V → V → Prop) (W : V → Prop) (a : V) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.Not (DaoliKernelV2Export.sb_WriteClosure V E W a) →
     DaoliKernelV2Export.sb_Nonempty (DaoliKernelV2Export.sb_AirGapCut V E W a))
    (DaoliKernelV2Export.sb_Nonempty (DaoliKernelV2Export.sb_AirGapCut V E W a) →
     DaoliKernelV2Export.Not (DaoliKernelV2Export.sb_WriteClosure V E W a))
end WenEntry

def WenStatement.{u1} : Prop :=
  ∀ (V : Type u1) (E : V → V → Prop) (W : V → Prop) (a : V), WenEntry.conclusion E W a
theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.sb_not_write_closure_iff_airgap_cut

namespace DaoEntry
def conclusion {V : Type u} (G : WriteGraph V) (W : V → Prop) (a : V) : Prop :=
  ¬ WriteClosure G W a ↔ Nonempty (AirGapCut G W a)
end DaoEntry

def DaoStatement.{u1} : Prop :=
  ∀ {V : Type u1} (G : WriteGraph V) (W : V → Prop) (a : V), DaoEntry.conclusion G W a
theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut

section Substitutions
set_option linter.unusedVariables false
def sigmaV (V : Type u) (E : V → V → Prop) (W : V → Prop) (a : V) : Type u := V
def sigmaG (V : Type u) (E : V → V → Prop) (W : V → Prop) (a : V) : WriteGraph V := ⟨E⟩
def sigmaW (V : Type u) (E : V → V → Prop) (W : V → Prop) (a : V) : V → Prop := W
def sigmaLowerA (V : Type u) (E : V → V → Prop) (W : V → Prop) (a : V) : V := a
theorem conclusionGlue (V : Type u) (E : V → V → Prop) (W : V → Prop) (a : V)
    (hDao : DaoEntry.conclusion (sigmaG V E W a) (sigmaW V E W a) (sigmaLowerA V E W a)) :
    WenEntry.conclusion E W a :=
  andIn
    (fun hSafe => (airGapNeIff E W a).mpr (hDao.mp (fun hCl => falseIff.mp (hSafe ((writeClosureIff E W a).mpr hCl)))))
    (fun hNe hCl => falseIff.mpr (hDao.mpr ((airGapNeIff E W a).mp hNe) ((writeClosureIff E W a).mp hCl)))
end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun V E W a => conclusionGlue V E W a
    (@Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut
      (sigmaV V E W a) (sigmaG V E W a) (sigmaW V E W a) (sigmaLowerA V E W a))

theorem daoFromWen : DaoStatement.{u} :=
  fun {V} G W a =>
    let hW := DaoliKernelV2Export.sb_not_write_closure_iff_airgap_cut V G.edge W a
    ⟨fun hSafe =>
       (airGapNeIff G.edge W a).mp (andL hW (fun hCl => falseIff.mpr (hSafe ((writeClosureIff G.edge W a).mp hCl)))),
     fun hNe hCl =>
       falseIff.mp (andR hW ((airGapNeIff G.edge W a).mpr hNe) ((writeClosureIff G.edge W a).mpr hCl))⟩

def spec : Guard.Spec where
  id := "sb_not_write_closure_iff_airgap_cut"
  wenZh := "非写闭即有气隔切"
  wenEn := "sb_not_write_closure_iff_airgap_cut"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_not_write_closure_iff_airgap_cut
  daoThm := ``Dao.Core.Structure.DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut
  daoFile := "formal/Dao/Core/Structure/DynamicWriteGraph.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Or, ``Or, ``orIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.sb_WriteReach, ``WriteReach, ``writeReachIff),
    (``DaoliKernelV2Export.sb_WriteClosure, ``WriteClosure, ``writeClosureIff),
    (``DaoliKernelV2Export.sb_Nonempty, ``Nonempty, ``airGapNeIff)]
  helpers := [``andIn, ``andL, ``andR, ``exOut, ``exIn]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional graph-theoretic duality ¬WriteClosure <-> Nonempty AirGapCut (upstreamCut)"
  wenSide := [
    { sort := "carrier", index := 0, name := "V" },
    { sort := "carrier", index := 1, name := "E" },
    { sort := "carrier", index := 2, name := "W" },
    { sort := "carrier", index := 3, name := "a" },
    { sort := "conclusion", index := 4, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 1, name := "G", glue := ``sigmaG },
    { sort := "carrier", index := 2, name := "W", glue := ``sigmaW },
    { sort := "carrier", index := 3, name := "a", glue := ``sigmaLowerA },
    { sort := "conclusion", index := 4, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.NotWriteClosureIffAirGapCutBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end NotWriteClosureIffAirGapCutBridge

/-! ## 8. `终失即写闭|sb_eventual_loss_iff_write_closure` ↔ `VortexAndRepair.eventualLossIffWriteClosure` -/

namespace EventualLossIffWriteClosureBridge

open WenCone.sb_eventual_loss_iff_write_closure
open Dao.Core.Kernel.Observation
open Dao.Alignment.Theory.VortexAndRepair

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b) Or.inl Or.inr h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b) (DaoliKernelV2Export.Or.inl a b) (DaoliKernelV2Export.Or.inr a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop} (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)
def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)
theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)
theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))
theorem addFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | 0, b => eqTrans (eqCongrArg natFromDao (natZeroAdd b)) (Eq.refl _)
  | Nat.succ a, b => eqTrans (eqCongrArg natFromDao (natSuccAdd a b)) (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao a b))

theorem dleToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) : Nat.le (natToDao a) (natToDao b) :=
  exOut h fun d hd => natLeOfAddEq _ _ _ (eqTrans (eqSymm (addToDao a d)) (eqCongrArg natToDao ((eqIff _ _).mp hd)))
theorem dleFromDao {a b : Nat} (h : Nat.le a b) : DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Exists.rec (motive := fun _ => DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b))
    (fun d hd => exIn (natFromDao d) ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a d)) (eqCongrArg natFromDao hd))))
    (natAddEqOfLe h)

def bdToDao {J : Type u} (sys : DaoliKernelV2Export.sb_BurdenDynamics J) : BurdenDynamics J :=
  match sys with
  | .mk _ e c b d m ca pp =>
    { edge := ⟨e⟩, ceiling := fun j => natToDao (c j), burden := fun j t => natToDao (b j (natFromDao t)), direct := d,
      monotone := fun t j => dleToDao (m (natFromDao t) j),
      causalAttribution := fun t j hLt =>
        let hW := ca (natFromDao t) j (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) _) (natLeftInv _)
          (eqSubst (p := fun y => DaoliKernelV2Export.DLe _ y) (natLeftInv _) (dleFromDao hLt)))
        match (orIff _ _).mp hW with
        | .inl hD => .inl hD
        | .inr hEx => .inr (exOut hEx fun i hi => ⟨i, dleToDao (andL hi), andR hi⟩),
      pressureProgress := fun t j hP =>
        let hPW := (orIff _ _).mpr <| match hP with
          | .inl hD => .inl hD
          | .inr ⟨i, hL, hE⟩ => .inr (exIn i (andIn
              (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) (b i (natFromDao t))) (natLeftInv (c i))
                (eqSubst (p := fun y => DaoliKernelV2Export.DLe (.succ (natFromDao (natToDao (c i)))) y) (natLeftInv (b i (natFromDao t))) (dleFromDao hL))) hE))
        exOut (pp (natFromDao t) j hPW) fun w hw =>
          ⟨natToDao w,
           eqSubst (p := fun x => x < natToDao w) (natRightInv t) (dleToDao (andL hw)),
           eqSubst (p := fun x => natToDao (b j (natFromDao t)) < natToDao (b j x))
             (eqSymm (natLeftInv w)) (dleToDao (andR hw))⟩ }

def bdFromDao {J : Type u} (sys : BurdenDynamics J) : DaoliKernelV2Export.sb_BurdenDynamics J :=
  .mk J sys.edge.edge (fun j => natFromDao (sys.ceiling j))
    (fun j t => natFromDao (sys.burden j (natToDao t))) sys.direct
    (fun t j => dleFromDao (sys.monotone (natToDao t) j))
    (fun t j hLt =>
      let hRes := sys.causalAttribution (natToDao t) j
        (eqSubst (p := fun x => x < _) (natRightInv _)
          (eqSubst (p := fun y => _ < y) (natRightInv _) (dleToDao hLt)))
      (orIff _ _).mpr <| match hRes with
        | .inl hD => .inl hD
        | .inr ⟨i, hL, hE⟩ => .inr (exIn i (andIn (dleFromDao hL) hE)))
    (fun t j hP =>
      let hPD := match (orIff _ _).mp hP with
        | .inl hD => .inl hD
        | .inr hEx => .inr (exOut hEx fun i hi =>
            ⟨i, eqSubst (p := fun x => x < _) (natRightInv _)
                  (eqSubst (p := fun y => _ < y) (natRightInv _) (dleToDao (andL hi))), andR hi⟩)
      match sys.pressureProgress (natToDao t) j hPD with
      | ⟨w, hTw, hLw⟩ =>
        exIn (natFromDao w) (andIn
          (eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x (natFromDao w)) (natLeftInv t) (dleFromDao hTw))
          (eqSubst (p := fun x => DaoliKernelV2Export.DLe _ (natFromDao (sys.burden j x)))
            (eqSymm (natRightInv w)) (dleFromDao hLw))))

theorem writeReachIff {V : Type u} (E : V → V → Prop) (a b : V) :
    DaoliKernelV2Export.sb_WriteReach V E a b ↔ WriteReach ⟨E⟩ a b :=
  ⟨fun h => DaoliKernelV2Export.sb_WriteReach.rec (motive := fun x y _ => WriteReach ⟨E⟩ x y)
     (fun _ _ hE => .one hE) (fun _ _ _ hE _ ih => .more hE ih) h,
   fun h => WriteReach.rec (motive := fun x y _ => DaoliKernelV2Export.sb_WriteReach V E x y)
     (fun hE => .one V E _ _ hE) (fun hE _ ih => .more V E _ _ _ hE ih) h⟩

theorem writeClosureIff {V : Type u} (E : V → V → Prop) (W : V → Prop) (v : V) :
    DaoliKernelV2Export.sb_WriteClosure V E W v ↔ WriteClosure ⟨E⟩ W v :=
  ⟨fun h => match (orIff _ _).mp h with
     | .inl hW => .inl hW
     | .inr hEx => .inr (exOut hEx fun p hp => ⟨p, andL hp, (writeReachIff E p v).mp (andR hp)⟩),
   fun h => (orIff _ _).mpr <| match h with
     | .inl hW => .inl hW
     | .inr ⟨p, hp, hR⟩ => .inr (exIn p (andIn hp ((writeReachIff E p v).mpr hR)))⟩

theorem seedToDaoIff {J : Type u} (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (i : J) :
    DaoliKernelV2Export.sb_seed_pressure J sys i ↔
      ((bdToDao sys).direct i ∨ (bdToDao sys).ceiling i < (bdToDao sys).burden i 0) :=
  match sys with
  | .mk _ _ c b _ _ _ _ =>
    ⟨fun h => match (orIff _ _).mp h with | .inl hD => .inl hD | .inr hL => .inr (dleToDao hL),
     fun h => (orIff _ _).mpr <| match h with
       | .inl hD => .inl hD
       | .inr hL => .inr (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) _) (natLeftInv (c i))
           (eqSubst (p := fun y => DaoliKernelV2Export.DLe _ y) (natLeftInv (b i .zero)) (dleFromDao hL)))⟩

theorem seedFromDaoIff {J : Type u} (sys : BurdenDynamics J) (i : J) :
    DaoliKernelV2Export.sb_seed_pressure J (bdFromDao sys) i ↔ (sys.direct i ∨ sys.ceiling i < sys.burden i 0) :=
  ⟨fun h => match (orIff _ _).mp h with
     | .inl hD => .inl hD
     | .inr hL => .inr (eqSubst (p := fun x => x < _) (natRightInv (sys.ceiling i))
         (eqSubst (p := fun y => _ < y) (natRightInv (sys.burden i 0)) (dleToDao hL))),
   fun h => (orIff _ _).mpr <| match h with | .inl hD => .inl hD | .inr hL => .inr (dleFromDao hL)⟩

namespace WenEntry
def conclusion.{u1} {J : Type u1} (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.Exists.{1} DaoliKernelV2Export.Nat (fun t =>
       DaoliKernelV2Export.nat_lt (DaoliKernelV2Export.sb_bd_ceiling J sys j)
         (DaoliKernelV2Export.sb_bd_burden J sys j t)) →
     DaoliKernelV2Export.sb_WriteClosure J (DaoliKernelV2Export.sb_bd_edge J sys)
       (DaoliKernelV2Export.sb_seed_pressure J sys) j)
    (DaoliKernelV2Export.sb_WriteClosure J (DaoliKernelV2Export.sb_bd_edge J sys)
       (DaoliKernelV2Export.sb_seed_pressure J sys) j →
     DaoliKernelV2Export.Exists.{1} DaoliKernelV2Export.Nat (fun t =>
       DaoliKernelV2Export.nat_lt (DaoliKernelV2Export.sb_bd_ceiling J sys j)
         (DaoliKernelV2Export.sb_bd_burden J sys j t)))
end WenEntry

def WenStatement.{u1} : Prop :=
  ∀ (J : Type u1) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J), WenEntry.conclusion sys j
theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.sb_eventual_loss_iff_write_closure

namespace DaoEntry
def conclusion {J : Type u} (sys : BurdenDynamics J) (j : J) : Prop :=
  (∃ t, sys.ceiling j < sys.burden j t) ↔
    WriteClosure sys.edge (fun i => sys.direct i ∨ sys.ceiling i < sys.burden i 0) j
end DaoEntry

def DaoStatement.{u1} : Prop :=
  ∀ {J : Type u1} (sys : BurdenDynamics J) (j : J), DaoEntry.conclusion sys j
theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Alignment.Theory.VortexAndRepair.eventualLossIffWriteClosure

section Substitutions
set_option linter.unusedVariables false
def sigmaJ (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : Type u := J
def sigmaSys (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : BurdenDynamics J := bdToDao sys
def sigmaLowerJ (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : J := j

theorem conclusionGlue (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J)
    (hDao : DaoEntry.conclusion (sigmaSys J sys j) (sigmaLowerJ J sys j)) :
    WenEntry.conclusion sys j :=
  match sys, hDao with
  | .mk _ e c b d m ca pp, hD =>
    let sys' := DaoliKernelV2Export.sb_BurdenDynamics.mk J e c b d m ca pp
    let liftCl := fun hCl => match (writeClosureIff e _ j).mp hCl with
      | .inl hS => .inl ((seedToDaoIff sys' j).mp hS)
      | .inr ⟨p, hS, hR⟩ => .inr ⟨p, (seedToDaoIff sys' p).mp hS, hR⟩
    let dropCl := fun hCl => (writeClosureIff e _ j).mpr <| match hCl with
      | .inl hS => .inl ((seedToDaoIff sys' j).mpr hS)
      | .inr ⟨p, hS, hR⟩ => .inr ⟨p, (seedToDaoIff sys' p).mpr hS, hR⟩
    andIn
      (fun hEx => dropCl <| hD.mp <| exOut hEx fun t ht =>
        ⟨natToDao t, eqSubst (p := fun x => natToDao (c j) < natToDao (b j x)) (eqSymm (natLeftInv t)) (dleToDao ht)⟩)
      (fun hCl => match hD.mpr (liftCl hCl) with
        | ⟨t, ht⟩ => exIn (natFromDao t)
            (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) _) (natLeftInv (c j))
              (eqSubst (p := fun y => DaoliKernelV2Export.DLe _ y) (natLeftInv (b j (natFromDao t))) (dleFromDao ht))))
end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun J sys j => conclusionGlue J sys j
    (@Dao.Alignment.Theory.VortexAndRepair.eventualLossIffWriteClosure
      (sigmaJ J sys j) (sigmaSys J sys j) (sigmaLowerJ J sys j))

theorem daoFromWen : DaoStatement.{u} :=
  fun {J} sys j =>
    let sW := bdFromDao sys
    let hW := DaoliKernelV2Export.sb_eventual_loss_iff_write_closure J sW j
    let liftCl := fun hCl => (writeClosureIff sys.edge.edge _ j).mpr <| match hCl with
      | .inl hS => .inl ((seedFromDaoIff sys j).mpr hS)
      | .inr ⟨p, hS, hR⟩ => .inr ⟨p, (seedFromDaoIff sys p).mpr hS, hR⟩
    let dropCl := fun hCl => match (writeClosureIff sys.edge.edge _ j).mp hCl with
      | .inl hS => .inl ((seedFromDaoIff sys j).mp hS)
      | .inr ⟨p, hS, hR⟩ => .inr ⟨p, (seedFromDaoIff sys p).mp hS, hR⟩
    ⟨fun ⟨t, ht⟩ => dropCl (andL hW (exIn (natFromDao t)
       (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ (natFromDao (sys.ceiling j)))
           (natFromDao (sys.burden j x))) (eqSymm (natRightInv t)) (dleFromDao ht)))),
     fun hCl => exOut (andR hW (liftCl hCl)) fun t ht =>
       ⟨natToDao t, eqSubst (p := fun x => x < _) (natRightInv (sys.ceiling j))
          (eqSubst (p := fun y => _ < y) (natRightInv (sys.burden j (natToDao t))) (dleToDao ht))⟩⟩

def spec : Guard.Spec where
  id := "sb_eventual_loss_iff_write_closure"
  wenZh := "终失即写闭"
  wenEn := "sb_eventual_loss_iff_write_closure"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_eventual_loss_iff_write_closure
  daoThm := ``Dao.Alignment.Theory.VortexAndRepair.eventualLossIffWriteClosure
  daoFile := "formal/Dao/Alignment/Theory/VortexAndRepair.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Or, ``Or, ``orIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.DLe, ``Nat.le, ``dleToDao),
    (``DaoliKernelV2Export.sb_BurdenDynamics, ``BurdenDynamics, ``bdToDao),
    (``DaoliKernelV2Export.sb_WriteReach, ``WriteReach, ``writeReachIff),
    (``DaoliKernelV2Export.sb_WriteClosure, ``WriteClosure, ``writeClosureIff)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst, ``andIn, ``andL, ``andR, ``exOut, ``exIn,
    ``natAddZero, ``natZeroAdd, ``natSuccAdd, ``natLeOfAddEq, ``natAddEqOfLe, ``natToDao, ``natFromDao,
    ``natRightInv, ``addToDao, ``addFromDao, ``dleFromDao, ``bdFromDao, ``seedToDaoIff, ``seedFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional causal vortex formation equivalence over Nat/DLe/BurdenDynamics/WriteClosure bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "J" },
    { sort := "carrier", index := 1, name := "sys" },
    { sort := "carrier", index := 2, name := "j" },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "J", glue := ``sigmaJ },
    { sort := "carrier", index := 1, name := "sys", glue := ``sigmaSys },
    { sort := "carrier", index := 2, name := "j", glue := ``sigmaLowerJ },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.EventualLossIffWriteClosureBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end EventualLossIffWriteClosureBridge

/-! ## 9. `长存即有气隔切|sb_durable_survival_iff_airgap_cut` ↔ `VortexAndRepair.durableSurvivalIffAirGapCut` -/

namespace DurableSurvivalIffAirGapCutBridge

open WenCone.sb_durable_survival_iff_airgap_cut
open Dao.Core.Kernel.Observation
open Dao.Alignment.Theory.VortexAndRepair

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩
theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩
theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) And.intro h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b) (DaoliKernelV2Export.And.intro a b) h⟩
theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b) Or.inl Or.inr h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b) (DaoliKernelV2Export.Or.inl a b) (DaoliKernelV2Export.Or.inr a b) h⟩
theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x) Exists.intro h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p) (DaoliKernelV2Export.Exists.intro α p) h⟩

theorem andIn {a b : Prop} (ha : a) (hb : b) : DaoliKernelV2Export.And a b :=
  DaoliKernelV2Export.And.intro a b ha hb
theorem andL {a b : Prop} (h : DaoliKernelV2Export.And a b) : a :=
  DaoliKernelV2Export.And.rec (motive := fun _ => a) (fun x _ => x) h
theorem andR {a b : Prop} (h : DaoliKernelV2Export.And a b) : b :=
  DaoliKernelV2Export.And.rec (motive := fun _ => b) (fun _ y => y) h
theorem exOut {α : Sort _} {p : α → Prop} {c : Prop} (h : DaoliKernelV2Export.Exists α p) (f : ∀ x, p x → c) : c :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => c) f h
theorem exIn {α : Sort _} {p : α → Prop} (x : α) (hx : p x) : DaoliKernelV2Export.Exists α p :=
  DaoliKernelV2Export.Exists.intro α p x hx

def natToDao : DaoliKernelV2Export.Nat → Nat
  | .zero => Nat.zero
  | .succ n => Nat.succ (natToDao n)
def natFromDao : Nat → DaoliKernelV2Export.Nat
  | Nat.zero => .zero
  | Nat.succ n => .succ (natFromDao n)
theorem natLeftInv : ∀ n, natFromDao (natToDao n) = n
  | .zero => Eq.refl _
  | .succ n => eqCongrArg DaoliKernelV2Export.Nat.succ (natLeftInv n)
theorem natRightInv : ∀ n, natToDao (natFromDao n) = n
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ n => eqCongrArg Nat.succ (natRightInv n)

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))
theorem addFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | 0, b => eqTrans (eqCongrArg natFromDao (natZeroAdd b)) (Eq.refl _)
  | Nat.succ a, b => eqTrans (eqCongrArg natFromDao (natSuccAdd a b)) (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao a b))

theorem dleToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) : Nat.le (natToDao a) (natToDao b) :=
  exOut h fun d hd => natLeOfAddEq _ _ _ (eqTrans (eqSymm (addToDao a d)) (eqCongrArg natToDao ((eqIff _ _).mp hd)))
theorem dleFromDao {a b : Nat} (h : Nat.le a b) : DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Exists.rec (motive := fun _ => DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b))
    (fun d hd => exIn (natFromDao d) ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a d)) (eqCongrArg natFromDao hd))))
    (natAddEqOfLe h)

def bdToDao {J : Type u} (sys : DaoliKernelV2Export.sb_BurdenDynamics J) : BurdenDynamics J :=
  match sys with
  | .mk _ e c b d m ca pp =>
    { edge := ⟨e⟩, ceiling := fun j => natToDao (c j), burden := fun j t => natToDao (b j (natFromDao t)), direct := d,
      monotone := fun t j => dleToDao (m (natFromDao t) j),
      causalAttribution := fun t j hLt =>
        let hW := ca (natFromDao t) j (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) _) (natLeftInv _)
          (eqSubst (p := fun y => DaoliKernelV2Export.DLe _ y) (natLeftInv _) (dleFromDao hLt)))
        match (orIff _ _).mp hW with
        | .inl hD => .inl hD
        | .inr hEx => .inr (exOut hEx fun i hi => ⟨i, dleToDao (andL hi), andR hi⟩),
      pressureProgress := fun t j hP =>
        let hPW := (orIff _ _).mpr <| match hP with
          | .inl hD => .inl hD
          | .inr ⟨i, hL, hE⟩ => .inr (exIn i (andIn
              (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) (b i (natFromDao t))) (natLeftInv (c i))
                (eqSubst (p := fun y => DaoliKernelV2Export.DLe (.succ (natFromDao (natToDao (c i)))) y) (natLeftInv (b i (natFromDao t))) (dleFromDao hL))) hE))
        exOut (pp (natFromDao t) j hPW) fun w hw =>
          ⟨natToDao w,
           eqSubst (p := fun x => x < natToDao w) (natRightInv t) (dleToDao (andL hw)),
           eqSubst (p := fun x => natToDao (b j (natFromDao t)) < natToDao (b j x))
             (eqSymm (natLeftInv w)) (dleToDao (andR hw))⟩ }

def bdFromDao {J : Type u} (sys : BurdenDynamics J) : DaoliKernelV2Export.sb_BurdenDynamics J :=
  .mk J sys.edge.edge (fun j => natFromDao (sys.ceiling j))
    (fun j t => natFromDao (sys.burden j (natToDao t))) sys.direct
    (fun t j => dleFromDao (sys.monotone (natToDao t) j))
    (fun t j hLt =>
      let hRes := sys.causalAttribution (natToDao t) j
        (eqSubst (p := fun x => x < _) (natRightInv _)
          (eqSubst (p := fun y => _ < y) (natRightInv _) (dleToDao hLt)))
      (orIff _ _).mpr <| match hRes with
        | .inl hD => .inl hD
        | .inr ⟨i, hL, hE⟩ => .inr (exIn i (andIn (dleFromDao hL) hE)))
    (fun t j hP =>
      let hPD := match (orIff _ _).mp hP with
        | .inl hD => .inl hD
        | .inr hEx => .inr (exOut hEx fun i hi =>
            ⟨i, eqSubst (p := fun x => x < _) (natRightInv _)
                  (eqSubst (p := fun y => _ < y) (natRightInv _) (dleToDao (andL hi))), andR hi⟩)
      match sys.pressureProgress (natToDao t) j hPD with
      | ⟨w, hTw, hLw⟩ =>
        exIn (natFromDao w) (andIn
          (eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x (natFromDao w)) (natLeftInv t) (dleFromDao hTw))
          (eqSubst (p := fun x => DaoliKernelV2Export.DLe _ (natFromDao (sys.burden j x)))
            (eqSymm (natRightInv w)) (dleFromDao hLw))))

theorem airGapNeIff {V : Type u} (E : V → V → Prop) (W : V → Prop) (a : V) :
    DaoliKernelV2Export.sb_Nonempty (DaoliKernelV2Export.sb_AirGapCut V E W a) ↔ Nonempty (AirGapCut ⟨E⟩ W a) :=
  ⟨fun h => DaoliKernelV2Export.sb_Nonempty.rec (motive := fun _ => Nonempty (AirGapCut ⟨E⟩ W a))
     (fun cut => DaoliKernelV2Export.sb_AirGapCut.rec (motive := fun _ => Nonempty (AirGapCut ⟨E⟩ W a))
       (fun sh anc disj bwd => Nonempty.intro (AirGapCut.mk sh anc
         (fun v hW hSh => falseIff.mp (disj v hW hSh)) bwd)) cut) h,
   fun ⟨cut⟩ => .intro _ (.mk V E W a cut.shielded cut.anchorIn
     (fun v hW hSh => falseIff.mpr (cut.policyDisjoint v hW hSh)) cut.backwardClosed)⟩

theorem seedToDaoIff {J : Type u} (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (i : J) :
    DaoliKernelV2Export.sb_seed_pressure J sys i ↔
      ((bdToDao sys).direct i ∨ (bdToDao sys).ceiling i < (bdToDao sys).burden i 0) :=
  match sys with
  | .mk _ _ c b _ _ _ _ =>
    ⟨fun h => match (orIff _ _).mp h with | .inl hD => .inl hD | .inr hL => .inr (dleToDao hL),
     fun h => (orIff _ _).mpr <| match h with
       | .inl hD => .inl hD
       | .inr hL => .inr (eqSubst (p := fun x => DaoliKernelV2Export.DLe (.succ x) _) (natLeftInv (c i))
           (eqSubst (p := fun y => DaoliKernelV2Export.DLe _ y) (natLeftInv (b i .zero)) (dleFromDao hL)))⟩

theorem seedFromDaoIff {J : Type u} (sys : BurdenDynamics J) (i : J) :
    DaoliKernelV2Export.sb_seed_pressure J (bdFromDao sys) i ↔ (sys.direct i ∨ sys.ceiling i < sys.burden i 0) :=
  ⟨fun h => match (orIff _ _).mp h with
     | .inl hD => .inl hD
     | .inr hL => .inr (eqSubst (p := fun x => x < _) (natRightInv (sys.ceiling i))
         (eqSubst (p := fun y => _ < y) (natRightInv (sys.burden i 0)) (dleToDao hL))),
   fun h => (orIff _ _).mpr <| match h with | .inl hD => .inl hD | .inr hL => .inr (dleFromDao hL)⟩

namespace WenEntry
def conclusion.{u1} {J : Type u1} (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : Prop :=
  DaoliKernelV2Export.And
    ((∀ t : DaoliKernelV2Export.Nat,
        DaoliKernelV2Export.DLe (DaoliKernelV2Export.sb_bd_burden J sys j t)
          (DaoliKernelV2Export.sb_bd_ceiling J sys j)) →
     DaoliKernelV2Export.sb_Nonempty
       (DaoliKernelV2Export.sb_AirGapCut J (DaoliKernelV2Export.sb_bd_edge J sys)
         (DaoliKernelV2Export.sb_seed_pressure J sys) j))
    (DaoliKernelV2Export.sb_Nonempty
       (DaoliKernelV2Export.sb_AirGapCut J (DaoliKernelV2Export.sb_bd_edge J sys)
         (DaoliKernelV2Export.sb_seed_pressure J sys) j) →
     ∀ t : DaoliKernelV2Export.Nat,
       DaoliKernelV2Export.DLe (DaoliKernelV2Export.sb_bd_burden J sys j t)
         (DaoliKernelV2Export.sb_bd_ceiling J sys j))
end WenEntry

def WenStatement.{u1} : Prop :=
  ∀ (J : Type u1) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J), WenEntry.conclusion sys j
theorem wenStatementIsExport : WenStatement.{u} :=
  @DaoliKernelV2Export.sb_durable_survival_iff_airgap_cut

namespace DaoEntry
def conclusion {J : Type u} (sys : BurdenDynamics J) (j : J) : Prop :=
  (∀ t, sys.burden j t ≤ sys.ceiling j) ↔
    Nonempty (AirGapCut sys.edge (fun i => sys.direct i ∨ sys.ceiling i < sys.burden i 0) j)
end DaoEntry

def DaoStatement.{u1} : Prop :=
  ∀ {J : Type u1} (sys : BurdenDynamics J) (j : J), DaoEntry.conclusion sys j
theorem daoStatementIsDao : DaoStatement.{u} :=
  @Dao.Alignment.Theory.VortexAndRepair.durableSurvivalIffAirGapCut

section Substitutions
set_option linter.unusedVariables false
def sigmaJ (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : Type u := J
def sigmaSys (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : BurdenDynamics J := bdToDao sys
def sigmaLowerJ (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J) : J := j

theorem conclusionGlue (J : Type u) (sys : DaoliKernelV2Export.sb_BurdenDynamics J) (j : J)
    (hDao : DaoEntry.conclusion (sigmaSys J sys j) (sigmaLowerJ J sys j)) :
    WenEntry.conclusion sys j :=
  match sys, hDao with
  | .mk _ e c b d m ca pp, hD =>
    let sys' := DaoliKernelV2Export.sb_BurdenDynamics.mk J e c b d m ca pp
    let liftCut := fun hNe => match (airGapNeIff e _ j).mp hNe with
      | ⟨cut⟩ => ⟨AirGapCut.mk cut.shielded cut.anchorIn
                    (fun v hS => cut.policyDisjoint v ((seedToDaoIff sys' v).mpr hS))
                    cut.backwardClosed⟩
    let dropCut := fun ⟨cut⟩ => (airGapNeIff e _ j).mpr
      ⟨AirGapCut.mk cut.shielded cut.anchorIn
         (fun v hS => cut.policyDisjoint v ((seedToDaoIff sys' v).mp hS))
         cut.backwardClosed⟩
    andIn
      (fun hSurv => dropCut <| hD.mp fun t => dleToDao (hSurv (natFromDao t)))
      (fun hNe t =>
        let hLe := hD.mpr (liftCut hNe) (natToDao t)
        eqSubst (p := fun x => DaoliKernelV2Export.DLe (b j x) (c j)) (natLeftInv t)
          (eqSubst (p := fun y => DaoliKernelV2Export.DLe (b j (natFromDao (natToDao t))) y) (natLeftInv (c j))
            (eqSubst (p := fun z => DaoliKernelV2Export.DLe z (natFromDao (natToDao (c j))))
              (natLeftInv (b j (natFromDao (natToDao t)))) (dleFromDao hLe))))
end Substitutions

theorem wenFromDao : WenStatement.{u} :=
  fun J sys j => conclusionGlue J sys j
    (@Dao.Alignment.Theory.VortexAndRepair.durableSurvivalIffAirGapCut
      (sigmaJ J sys j) (sigmaSys J sys j) (sigmaLowerJ J sys j))

theorem daoFromWen : DaoStatement.{u} :=
  fun {J} sys j =>
    let sW := bdFromDao sys
    let hW := DaoliKernelV2Export.sb_durable_survival_iff_airgap_cut J sW j
    let liftCut := fun ⟨cut⟩ => (airGapNeIff sys.edge.edge _ j).mpr
      ⟨{ shielded := cut.shielded, anchorIn := cut.anchorIn,
         policyDisjoint := fun v hS => cut.policyDisjoint v ((seedFromDaoIff sys v).mp hS),
         backwardClosed := cut.backwardClosed }⟩
    let dropCut := fun hNe => match (airGapNeIff sys.edge.edge _ j).mp hNe with
      | ⟨cut⟩ => ⟨{ shielded := cut.shielded, anchorIn := cut.anchorIn,
                    policyDisjoint := fun v hS => cut.policyDisjoint v ((seedFromDaoIff sys v).mpr hS),
                    backwardClosed := cut.backwardClosed }⟩
    ⟨fun hSurv => dropCut (andL hW (fun t => dleFromDao (hSurv (natToDao t)))),
     fun hNe t =>
       eqSubst (p := fun x => sys.burden j x ≤ sys.ceiling j) (natRightInv t)
         (eqSubst (p := fun y => sys.burden j (natToDao (natFromDao t)) ≤ y) (natRightInv (sys.ceiling j))
           (eqSubst (p := fun z => z ≤ natToDao (natFromDao (sys.ceiling j)))
             (natRightInv (sys.burden j (natToDao (natFromDao t))))
             (dleToDao (andR hW (liftCut hNe) (natFromDao t)))))⟩

def spec : Guard.Spec where
  id := "sb_durable_survival_iff_airgap_cut"
  wenZh := "长存即有气隔切"
  wenEn := "sb_durable_survival_iff_airgap_cut"
  wenUnit := "DAO-CANON-06-SHENGSHENG-BOUNDARY"
  wenFile := "wen/examples/general/canon/06_shengsheng_boundary.gwen"
  wenThm := ``DaoliKernelV2Export.sb_durable_survival_iff_airgap_cut
  daoThm := ``Dao.Alignment.Theory.VortexAndRepair.durableSurvivalIffAirGapCut
  daoFile := "formal/Dao/Alignment/Theory/VortexAndRepair.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.False, ``False, ``falseIff),
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Or, ``Or, ``orIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.DLe, ``Nat.le, ``dleToDao),
    (``DaoliKernelV2Export.sb_BurdenDynamics, ``BurdenDynamics, ``bdToDao),
    (``DaoliKernelV2Export.sb_Nonempty, ``Nonempty, ``airGapNeIff)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst, ``andIn, ``andL, ``andR, ``exOut, ``exIn,
    ``natAddZero, ``natZeroAdd, ``natSuccAdd, ``natLeOfAddEq, ``natAddEqOfLe, ``natToDao, ``natFromDao,
    ``natRightInv, ``addToDao, ``addFromDao, ``dleFromDao, ``bdFromDao, ``seedToDaoIff, ``seedFromDaoIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional durable-survival AirGapCut duality over Nat/DLe/BurdenDynamics/AirGapCut bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "J" },
    { sort := "carrier", index := 1, name := "sys" },
    { sort := "carrier", index := 2, name := "j" },
    { sort := "conclusion", index := 3, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "J", glue := ``sigmaJ },
    { sort := "carrier", index := 1, name := "sys", glue := ``sigmaSys },
    { sort := "carrier", index := 2, name := "j", glue := ``sigmaLowerJ },
    { sort := "conclusion", index := 3, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.ShengshengBoundary.DurableSurvivalIffAirGapCutBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end DurableSurvivalIffAirGapCutBridge

end WenBridges.General.ShengshengBoundary
