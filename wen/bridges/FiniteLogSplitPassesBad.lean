import WenBridges.Common
import Dao.Core.Kernel.FiniteLog

/-!
# Bridge & Bidirectional Transport (`Chain II`): 《文》 (`闭蕴破证`, `验过坏`, `读出判`) ↔ `Dao.Core.Kernel.FiniteLog`

Closes `Chain II` between the native Wen corpus (`wen/wen-native/01_c1_four_laws.wenz`, units
`C2-HORIZON` and `C2-FIREWALL`) and `Dao.Core.Kernel.FiniteLog` (`formal/Dao/Core/Kernel/FiniteLog.lean`), with
strictly `#[]` axioms:

1. **Registered grade-(c) instance bridge (`finite_log_split_passes_bad`)**:
   `验过坏` (`sound_prefix_monitor_passes_bad`) ← `Dao.Core.Kernel.FiniteLog.splitPassesBad`, substituting
   the two-point tagged carrier `ULift.{u} Bool` (`⟨true⟩`'s prefixes from `tGood`, `⟨false⟩`'s
   prefixes from `tBad`, `D := fun _ => True`, `Safe ⟨b⟩ := if b then TailProp tGood else False` —
   constructing the Boolean unsafe witness `⟨false⟩` directly rather than importing unsafety of the
   original `tBad`, since `验过坏` has no `¬ TailProp tBad` premise). Checked by
   `WenBridges.Guard.run` and recorded in `wen/spec/bridges_ledger.json` (hash-locking
   `formal/Dao/Core/Kernel/FiniteLog.lean`).
2. **Constructive `FiniteLog` theorems transported directly from exported Wen cones** (checked by
   `WenBridges.Guard.checkTransport` and `Guard.reach` to depend on the exported Wen theorems,
   exclude all `Dao.*` theorems while retaining `Dao.*` definitions in the target types, and use
   `#[]` axioms):
   - `splitPassesBadFromWen : DaoStatement` (`Dao.Core.Kernel.FiniteLog.splitPassesBad` from leaf `21` of
     `闭蕴破证` `WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert`);
   - `splitRefutesClosedCertFromWen : DaoSplitRefutesClosedCertStatement`
     (`Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert` from leaf `22` of `闭蕴破证` on `{x // D x}`);
   - `exactCertIffFibersFromWen : DaoExactCertIffFibersStatement`
     (`Dao.Core.Kernel.FiniteLog.exactCertIffFibers` from `读出判`
     `WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers` on `{x // D x}`).

## Honest Scope Note (`exactRange` converse)

The unconditional constructive theorems of `Dao.Core.Kernel.FiniteLog` (`splitPassesBad`,
`splitRefutesClosedCert`, `exactCertIffFibers`, `splitRefutesExactCert`) are covered by the
Wen-native laws `闭蕴破证`, `验过坏`, and `读出判`. The right-to-left converse of
`Dao.Core.Kernel.FiniteLog.exactRange` (`noSplitGivesExactPrefixCert`) is also constructive (`#[]` axioms)
*given* its explicit double-negation stability premise `∀ x, D x → ¬ ¬ Safe x → Safe x` (whereas the
unrestricted converse without that stability premise implies classical double-negation elimination by
`Dao.Core.Kernel.FiniteLog.noSplitConverseIsClassical`), and has no counterpart in the Wen-native corpus.
-/

namespace WenBridges.FiniteLogSplitPassesBad

open WenBridges

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.sound_prefix_monitor_passes_bad.DaoliKernelV2Export renaming
  Bool → WBool, Eq → WEq, Nat → WNat

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

private def toNat (n : WNat) : Nat :=
  WNat.rec (motive := fun _ => Nat) 0 (fun _ acc => Nat.succ acc) n

private def fromNat (n : Nat) : WNat :=
  Nat.rec (motive := fun _ => WNat) WNat.zero (fun _ acc => WNat.succ acc) n

theorem timeBack (n : WNat) : fromNat (toNat n) = n :=
  WNat.rec (motive := fun n => fromNat (toNat n) = n) (Eq.refl (fromNat (toNat WNat.zero)))
    (fun n ih =>
      Eq.rec (motive := fun x _ => WNat.succ (fromNat (toNat n)) = WNat.succ x)
        (Eq.refl (WNat.succ (fromNat (toNat n)))) ih)
    n

private theorem untime {p : WNat → Prop} (t₀ : WNat) (h : p t₀) : p (fromNat (toNat t₀)) :=
  Eq.rec (motive := fun t _ => p t → p (fromNat (toNat t₀))) (fun x => x) (timeBack t₀) h

private def toBool (b : WBool) : Bool :=
  WBool.rec (motive := fun _ => Bool) true false b

theorem falseVerdict (b : WBool) : WEq WBool b WBool.false ↔ toBool b = false :=
  ⟨fun e =>
     Eq.rec (motive := fun y _ => toBool b = toBool y) (Eq.refl (toBool b)) ((eqIff _ _).mp e),
   WBool.rec (motive := fun x => toBool x = false → WEq WBool x WBool.false)
     (fun h =>
       False.rec (motive := fun _ => WEq WBool WBool.true WBool.false)
         (Eq.rec (motive := fun y _ => Bool.rec (motive := fun _ => Prop) False True y)
           True.intro h))
     (fun _ => WEq.refl WBool WBool.false) b⟩

/-! ## 1. Registered Grade-(c) Instance Bridge: `验过坏` ← `Dao.Core.Kernel.FiniteLog.splitPassesBad` -/

namespace WenEntry

def hAgree (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (tGood : Tr)
    (tBad : Tr) : Prop :=
  WEq Q (prefixOf T tGood) (prefixOf T tBad)

def hYes (Tr : Type u) (TailProp : Tr → Prop) (tGood : Tr) : Prop :=
  TailProp tGood

def hSound (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (refutes : Q → WBool) : Prop :=
  ∀ t, TailProp t → WEq WBool (refutes (prefixOf T t)) WBool.false

def conclusion (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (tBad : Tr)
    (refutes : Q → WBool) : Prop :=
  WEq WBool (refutes (prefixOf T tBad)) WBool.false

end WenEntry

def WenStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes),
    WenEntry.conclusion Tr Q prefixOf T tBad refutes

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.sound_prefix_monitor_passes_bad.DaoliKernelV2Export.sound_prefix_monitor_passes_bad

namespace DaoEntry

def hSplit (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop)
    (T : Nat) : Prop :=
  Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D Safe T

def hSound (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (alarm : Q → Bool) : Prop :=
  Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D Safe T alarm

def conclusion (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (alarm : Q → Bool) : Prop :=
  ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (hSplit : DaoEntry.hSplit Tr Q prefixOf D Safe T) (alarm : Q → Bool)
    (hSound : DaoEntry.hSound Tr Q prefixOf D Safe T alarm),
    DaoEntry.conclusion Tr Q prefixOf D Safe T alarm

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.FiniteLog.splitPassesBad

/-! ### Substitutions and glue over the Wen telescope -/

def σTr (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Type u :=
  ULift.{u} Bool

def σQ (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Type v :=
  Q

def σprefixOf (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat)
    (TailProp : Tr → Prop) (tGood : Tr) (tBad : Tr)
    (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Nat → ULift.{u} Bool → Q :=
  fun n x =>
    Bool.rec (motive := fun _ => Q)
      (prefixOf (fromNat n) tBad) (prefixOf (fromNat n) tGood) x.down

def σD (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : ULift.{u} Bool → Prop :=
  fun _ => True

def σSafe (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : ULift.{u} Bool → Prop :=
  fun x => Bool.rec (motive := fun _ => Prop) False (TailProp tGood) x.down

def σT (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Nat :=
  toNat T

def σalarm (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr) (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Q → Bool :=
  fun q => toBool (refutes q)

theorem hSplitGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat)
    (TailProp : Tr → Prop) (tGood : Tr) (tBad : Tr)
    (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) :
    DaoEntry.hSplit
      (σTr Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σQ Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σprefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σD Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σSafe Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound) :=
  ⟨ULift.up true, ULift.up false, True.intro, True.intro,
   untime (p := fun n => prefixOf n tGood = prefixOf n tBad) T ((eqIff _ _).mp hAgree),
   hYes, fun hFalse => hFalse⟩

theorem hSoundGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat)
    (TailProp : Tr → Prop) (tGood : Tr) (tBad : Tr)
    (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) :
    DaoEntry.hSound
      (σTr Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σQ Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σprefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σD Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σSafe Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σalarm Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound) :=
  fun x _ =>
    Bool.rec
      (motive := fun bit =>
        Bool.rec (motive := fun _ => Prop) False (TailProp tGood) bit →
        toBool (refutes (Bool.rec (motive := fun _ => Q)
          (prefixOf (fromNat (toNat T)) tBad) (prefixOf (fromNat (toNat T)) tGood) bit)) = false)
      (fun hFalse =>
        False.rec
          (motive := fun _ => toBool (refutes (prefixOf (fromNat (toNat T)) tBad)) = false) hFalse)
      (fun hGood =>
        untime (p := fun n => toBool (refutes (prefixOf n tGood)) = false) T
          ((falseVerdict _).mp (hSound tGood hGood)))
      x.down

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat)
    (TailProp : Tr → Prop) (tGood : Tr) (tBad : Tr)
    (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes)
    (h : DaoEntry.conclusion
      (σTr Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σQ Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σprefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σD Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σSafe Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
      (σalarm Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)) :
    WenEntry.conclusion Tr Q prefixOf T tBad refutes :=
  Exists.rec (motive := fun _ => WenEntry.conclusion Tr Q prefixOf T tBad refutes)
    (fun b hb =>
      Bool.rec
        (motive := fun bit =>
          (¬ Bool.rec (motive := fun _ => Prop) False (TailProp tGood) bit) →
          toBool (refutes (Bool.rec (motive := fun _ => Q)
            (prefixOf (fromNat (toNat T)) tBad) (prefixOf (fromNat (toNat T)) tGood) bit)) = false →
          WenEntry.conclusion Tr Q prefixOf T tBad refutes)
        (fun _ hAlarm =>
          (falseVerdict _).mpr
            (Eq.rec (motive := fun n _ => toBool (refutes (prefixOf n tBad)) = false)
              hAlarm (timeBack T)))
        (fun hNotGood _ =>
          False.rec (motive := fun _ => WenEntry.conclusion Tr Q prefixOf T tBad refutes)
            (hNotGood hYes))
        b.down hb.2.1 hb.2.2)
    h

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound =>
    conclusionGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
      (@Dao.Core.Kernel.FiniteLog.splitPassesBad
        (σTr Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (σQ Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (σprefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (σD Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (σSafe Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (σT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (hSplitGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (σalarm Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
        (hSoundGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound))

open WenBridges.Guard in
def spec : Spec where
  id := "finite_log_split_passes_bad"
  wenZh := "验过坏"
  wenEn := "sound_prefix_monitor_passes_bad"
  wenUnit := "C2-FIREWALL"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/FiniteLog.lean"
  wenThm := ``WenCone.sound_prefix_monitor_passes_bad.DaoliKernelV2Export.sound_prefix_monitor_passes_bad
  daoThm := ``Dao.Core.Kernel.FiniteLog.splitPassesBad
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
  specialised := "Two-point tagged trajectory carrier ULift Bool (true ↦ tGood, false ↦ tBad) with D := True and Safe true := TailProp tGood, Safe false := False, converting time and Boolean alarm verdict by constructors."
  entries := []
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "T" },
    { sort := "carrier", index := 4, name := "TailProp" },
    { sort := "carrier", index := 5, name := "tGood" },
    { sort := "carrier", index := 6, name := "tBad" },
    { sort := "premise", index := 7, name := "hAgree", entry := ``WenEntry.hAgree },
    { sort := "premise", index := 8, name := "hYes", entry := ``WenEntry.hYes },
    { sort := "carrier", index := 9, name := "refutes" },
    { sort := "premise", index := 10, name := "hSound", entry := ``WenEntry.hSound },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``σTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``σQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``σprefixOf },
    { sort := "carrier", index := 3, name := "D", glue := ``σD },
    { sort := "carrier", index := 4, name := "Safe", glue := ``σSafe },
    { sort := "carrier", index := 5, name := "T", glue := ``σT },
    { sort := "premise", index := 6, name := "hSplit", entry := ``DaoEntry.hSplit, glue := ``hSplitGlue },
    { sort := "carrier", index := 7, name := "alarm", glue := ``σalarm },
    { sort := "premise", index := 8, name := "hSound", entry := ``DaoEntry.hSound, glue := ``hSoundGlue },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``DaoEntry.conclusion,
      glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WNat, ``Nat, ``timeBack),
    (``WBool, ``Bool, ``falseVerdict)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.FiniteLogSplitPassesBad

/-! ## 2. Reverse Transports: Constructive `Dao.Core.Kernel.FiniteLog` Directly From Exported Wen Cones

Analogue of `GfpFixed.daoFromWenPair` and `RepairFromWen`: derives the constructive core of
`Dao.Core.Kernel.FiniteLog` (`splitPassesBad`, `splitRefutesClosedCert`, `exactCertIffFibers`) directly
from the exported Wen laws `闭蕴破证` (`agree_refutes_closed_cert`) and `读出判`
(`reads_off_iff_fibers`), using zero `Dao.*` theorems and `#[]` axioms. -/

/-- `Dao.Core.Kernel.FiniteLog.splitPassesBad` transported directly from leaf `21` (second conjunct) of
the exported Wen law `闭蕴破证` (`agree_refutes_closed_cert`), at `PropU x := D x ∧ Safe x` and
`cert x := alarm (prefixOf T x) = false`. -/
theorem splitPassesBadFromWen : DaoStatement.{u, v} :=
  fun Tr Q prefixOf D Safe T hSplit alarm hSound =>
    match hSplit with
    | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ =>
      let Agree : Tr → Tr → Prop := fun x y => prefixOf T x = prefixOf T y
      let PropU : Tr → Prop := fun x => D x ∧ Safe x
      let cert : Tr → Prop := fun x => alarm (prefixOf T x) = false
      let hNoW := (C1ObsP1.notIff (PropU b)).mpr (fun hp => hBad hp.2)
      let hClosedW := (C1ObsP1.closedIff Agree cert).mpr
        (fun x hx y hxy => Eq.rec (motive := fun q _ => alarm q = false) hx hxy)
      let hWen :=
        WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert
          Tr Agree PropU g b hEq ⟨hg, hSafe⟩ hNoW cert hClosedW
      let hTail := ((C1ObsP1.andIff _ _).mp hWen).2
      let hLeaf21 := ((C1ObsP1.andIff _ _).mp hTail).1
      ⟨b, hb, hBad, hLeaf21 (fun w hw => hSound w hw.1 hw.2)⟩

def DaoSplitRefutesClosedCertStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (hSplit : Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D Safe T) (cert : Tr → Prop)
    (hClosed : Dao.Core.Kernel.Observation.Closed (fun a b => prefixOf T a = prefixOf T b) cert),
    ¬ ((∀ x, D x → Safe x → cert x) ∧ (∀ x, D x → cert x → Safe x))

theorem daoSplitRefutesClosedCertIsDao : DaoSplitRefutesClosedCertStatement.{u, v} :=
  @Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert

/-- `Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert` transported directly from leaf `22` (third conjunct)
of the exported Wen law `闭蕴破证` (`agree_refutes_closed_cert`) on the admitted subtype `{x // D x}`. -/
theorem splitRefutesClosedCertFromWen : DaoSplitRefutesClosedCertStatement.{u, v} :=
  fun Tr Q prefixOf D Safe T hSplit cert hClosed =>
    match hSplit with
    | ⟨g, b, hg, hb, hEq, hSafe, hBad⟩ =>
      let Sub : Type u := {x : Tr // D x}
      let AgreeSub : Sub → Sub → Prop := fun s1 s2 => prefixOf T s1.1 = prefixOf T s2.1
      let PropSub : Sub → Prop := fun s => Safe s.1
      let certSub : Sub → Prop := fun s => cert s.1
      let u1 : Sub := ⟨g, hg⟩
      let u2 : Sub := ⟨b, hb⟩
      let hNoSub := (C1ObsP1.notIff (PropSub u2)).mpr hBad
      let hClosedSub := (C1ObsP1.closedIff AgreeSub certSub).mpr
        (fun s1 hs1 s2 hs12 => hClosed s1.1 hs1 s2.1 hs12)
      let hWen :=
        WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert
          Sub AgreeSub PropSub u1 u2 hEq hSafe hNoSub certSub hClosedSub
      let hTail := ((C1ObsP1.andIff _ _).mp hWen).2
      let hLeaf22 := (C1ObsP1.notIff _).mp (((C1ObsP1.andIff _ _).mp hTail).2)
      fun ⟨hComp, hSound⟩ =>
        hLeaf22 ((C1ObsP1.andIff _ _).mpr
          ⟨fun s hs => hComp s.1 s.2 hs, fun s hc => hSound s.1 s.2 hc⟩)

private theorem roEqIff {α : Type w} (x y : α) :
    WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Eq α x y ↔ x = y :=
  ⟨fun h =>
     WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Eq.rec
       (motive := fun z _ => x = z) (Eq.refl x) h,
   fun h =>
     Eq.rec
       (motive := fun z _ => WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Eq α x z)
       (WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Eq.refl α x) h⟩

private theorem roExistsIff {α : Type u} {p q : α → Prop} (e : ∀ x, p x ↔ q x) :
    WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Exists α p ↔ ∃ x, q x :=
  ⟨fun h =>
     WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Exists.rec
       (motive := fun _ => ∃ x, q x) (fun x hx => ⟨x, (e x).mp hx⟩) h,
   fun ⟨x, hx⟩ =>
     WenCone.reads_off_iff_fibers.DaoliKernelV2Export.Exists.intro α p x ((e x).mpr hx)⟩

private theorem roBiIff {a b c d : Prop} (ac : a ↔ c) (bd : b ↔ d) :
    WenCone.reads_off_iff_fibers.DaoliKernelV2Export.And (a → b) (b → a) ↔ (c ↔ d) :=
  ⟨fun h =>
     WenCone.reads_off_iff_fibers.DaoliKernelV2Export.And.rec
       (motive := fun _ => c ↔ d)
       (fun f g => ⟨fun x => bd.mp (f (ac.mpr x)), fun y => ac.mp (g (bd.mpr y))⟩) h,
   fun h =>
     WenCone.reads_off_iff_fibers.DaoliKernelV2Export.And.intro _ _
       (fun x => bd.mpr (h.mp (ac.mp x))) (fun y => ac.mpr (h.mpr (bd.mp y)))⟩

def DaoExactCertIffFibersStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat),
    Dao.Core.Kernel.FiniteLog.ExactPrefixCert prefixOf D Safe T ↔
      ∀ x y, D x → D y → prefixOf T x = prefixOf T y → (Safe x ↔ Safe y)

theorem daoExactCertIffFibersIsDao : DaoExactCertIffFibersStatement.{u, v} :=
  @Dao.Core.Kernel.FiniteLog.exactCertIffFibers

/-- `Dao.Core.Kernel.FiniteLog.exactCertIffFibers` transported directly from the exported Wen law `读出判`
(`reads_off_iff_fibers`) on the admitted subtype `{x // D x}`. -/
theorem exactCertIffFibersFromWen : DaoExactCertIffFibersStatement.{u, v} :=
  fun Tr Q prefixOf D Safe T =>
    let Sub : Type u := {x : Tr // D x}
    let q : Sub → Q := fun s => prefixOf T s.1
    let P : Sub → Prop := fun s => Safe s.1
    let hWenIff :
        (∃ d : Q → Prop, ∀ s : Sub, P s ↔ d (q s)) ↔
          (∀ s t : Sub, q s = q t → (P s ↔ P t)) :=
      (roBiIff
        (roExistsIff (α := Q → Prop) fun (d : Q → Prop) =>
          forallCongr (α := Sub) fun (s : Sub) => roBiIff (iffRefl (P s)) (iffRefl (d (q s))))
        (forallCongr (α := Sub) fun (s : Sub) => forallCongr (α := Sub) fun (t : Sub) =>
          impCongr (roEqIff (q s) (q t)) (roBiIff (iffRefl (P s)) (iffRefl (P t))))).mp
        (@WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers Sub Q q P)
    ⟨fun ⟨clf, hClf⟩ x y hx hy hEq =>
       hWenIff.mp ⟨clf, fun s => hClf s.1 s.2⟩ ⟨x, hx⟩ ⟨y, hy⟩ hEq,
     fun hFib =>
       match hWenIff.mpr (fun s t hEq => hFib s.1 t.1 s.2 t.2 hEq) with
       | ⟨d, hd⟩ => ⟨d, fun x hx => hd ⟨x, hx⟩⟩⟩

#eval WenBridges.Guard.checkTransport ``splitPassesBadFromWen ``DaoStatement
  ``Dao.Core.Kernel.FiniteLog.splitPassesBad
  [``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert]

#eval WenBridges.Guard.checkTransport ``splitRefutesClosedCertFromWen
  ``DaoSplitRefutesClosedCertStatement ``Dao.Core.Kernel.FiniteLog.splitRefutesClosedCert
  [``WenCone.agree_refutes_closed_cert.DaoliKernelV2Export.agree_refutes_closed_cert]

#eval WenBridges.Guard.checkTransport ``exactCertIffFibersFromWen
  ``DaoExactCertIffFibersStatement ``Dao.Core.Kernel.FiniteLog.exactCertIffFibers
  [``WenCone.reads_off_iff_fibers.DaoliKernelV2Export.reads_off_iff_fibers]

open Lean in
run_cmd do
  let env ← getEnv
  for n in [``splitPassesBadFromWen, ``splitRefutesClosedCertFromWen, ``exactCertIffFibersFromWen] do
    for c in Guard.reach env n do
      if (`Dao).isPrefixOf c then
        if let some (.thmInfo _) := env.find? c then
          throwError "reverse transport {n} cites Dao theorem {c}"

#print axioms eqIff
#print axioms timeBack
#print axioms falseVerdict
#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hSplitGlue
#print axioms hSoundGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms splitPassesBadFromWen
#print axioms daoSplitRefutesClosedCertIsDao
#print axioms splitRefutesClosedCertFromWen
#print axioms daoExactCertIffFibersIsDao
#print axioms exactCertIffFibersFromWen

end

end WenBridges.FiniteLogSplitPassesBad
