import WenBridges.Common
import Dao.Core.Kernel.Boundaries

/-!
验过坏 and `Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad`. Convert the time and the two Boolean
verdicts by their constructors. The soundness premise and the final negative verdict use the
same time.
-/

namespace WenBridges.SoundPrefixMonitorPassesBad

open WenBridges
open Dao.Core.Kernel.Boundaries

noncomputable section
universe u v w
set_option linter.unusedVariables false

open WenCone.sound_prefix_monitor_passes_bad.DaoliKernelV2Export renaming
  Bool → WBool, Eq → WEq, Nat → WNat

theorem eqIff {α : Type w} (x y : α) : WEq α x y ↔ x = y :=
  ⟨fun h => WEq.rec (motive := fun z _ => x = z) rfl h,
   fun h => Eq.rec (motive := fun z _ => WEq α x z) (WEq.refl α x) h⟩

private def toNat (n : WNat) : Nat :=
  WNat.rec (motive := fun _ => Nat) 0 (fun _ acc => Nat.succ acc) n

private def fromNat (n : Nat) : WNat :=
  Nat.rec (motive := fun _ => WNat) WNat.zero (fun _ acc => WNat.succ acc) n

theorem timeBack (n : WNat) : fromNat (toNat n) = n :=
  WNat.rec (motive := fun n => fromNat (toNat n) = n) rfl
    (fun n ih => Eq.rec (motive := fun x _ => WNat.succ (fromNat (toNat n)) = WNat.succ x) rfl ih) n

private theorem untime {p : WNat → Prop} (t₀ : WNat) (h : p t₀) : p (fromNat (toNat t₀)) :=
  Eq.rec (motive := fun t _ => p t → p (fromNat (toNat t₀))) (fun x => x) (timeBack t₀) h

private def toBool (b : WBool) : Bool :=
  WBool.rec (motive := fun _ => Bool) true false b

theorem falseVerdict (b : WBool) : WEq WBool b WBool.false ↔ toBool b = false := by
  constructor
  · intro e
    exact Eq.rec (motive := fun y _ => toBool b = toBool y) rfl ((eqIff _ _).mp e)
  · exact WBool.rec (motive := fun x => toBool x = false → WEq WBool x WBool.false)
      (fun h => False.elim (Eq.rec (motive := fun y _ => Bool.rec (motive := fun _ => Prop) False True y)
        True.intro h))
      (fun _ => WEq.refl WBool WBool.false) b

namespace WenEntry

def hAgree (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (tGood : Tr) (tBad : Tr) : Prop :=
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
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes),
    WenEntry.conclusion Tr Q prefixOf T tBad refutes

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @WenCone.sound_prefix_monitor_passes_bad.DaoliKernelV2Export.sound_prefix_monitor_passes_bad

namespace DaoEntry

def hAgree (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (T : Nat) (tGood : Tr) (tBad : Tr) : Prop :=
  prefixOf T tGood = prefixOf T tBad

def hYes (Tr : Type u) (TailProp : Tr → Prop) (tGood : Tr) : Prop :=
  TailProp tGood

def hSound (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (T : Nat) (TailProp : Tr → Prop)
    (refutes : Q → Bool) : Prop :=
  ∀ t, TailProp t → refutes (prefixOf T t) = false

def conclusion (Tr : Type u) (Q : Type v) (prefixOf : Nat → Tr → Q) (T : Nat) (tBad : Tr)
    (refutes : Q → Bool) : Prop :=
  refutes (prefixOf T tBad) = false

end DaoEntry

def DaoStatement.{i, j} : Prop :=
  ∀ (Tr : Type i) (Q : Type j) (prefixOf : Nat → Tr → Q) (T : Nat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : DaoEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : DaoEntry.hYes Tr TailProp tGood) (refutes : Q → Bool)
    (hSound : DaoEntry.hSound Tr Q prefixOf T TailProp refutes),
    DaoEntry.conclusion Tr Q prefixOf T tBad refutes

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad

/-! The substitutions and glue take the full Wen telescope. -/

def σTr (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Type u := Tr

def σQ (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Type v := Q

def σprefixOf (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Nat → Tr → Q := fun n => prefixOf (fromNat n)

def σT (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Nat := toNat T

def σTailProp (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Tr → Prop := TailProp

def σtGood (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Tr := tGood

def σtBad (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Tr := tBad

def σrefutes (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop) (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : Q → Bool := fun x => toBool (refutes x)

theorem hAgreeGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : DaoEntry.hAgree Tr Q (fun n => prefixOf (fromNat n)) (toNat T) tGood tBad :=
  untime (p := fun n => prefixOf n tGood = prefixOf n tBad) T ((eqIff _ _).mp hAgree)

theorem hYesGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : DaoEntry.hYes Tr TailProp tGood :=
  hYes

theorem hSoundGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes) : DaoEntry.hSound Tr Q (fun n => prefixOf (fromNat n)) (toNat T) TailProp (fun x => toBool (refutes x)) :=
  fun t ht => untime (p := fun n => toBool (refutes (prefixOf n t)) = false) T ((falseVerdict _).mp (hSound t ht))

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : WNat → Tr → Q) (T : WNat) (TailProp : Tr → Prop)
    (tGood : Tr)
    (tBad : Tr) (hAgree : WenEntry.hAgree Tr Q prefixOf T tGood tBad)
    (hYes : WenEntry.hYes Tr TailProp tGood) (refutes : Q → WBool)
    (hSound : WenEntry.hSound Tr Q prefixOf T TailProp refutes)
    (h : DaoEntry.conclusion Tr Q (fun n => prefixOf (fromNat n)) (toNat T) tBad (fun x => toBool (refutes x))) :
    WenEntry.conclusion Tr Q prefixOf T tBad refutes := (falseVerdict _).mpr (Eq.rec (motive := fun n _ => toBool (refutes (prefixOf n tBad)) = false) h (timeBack T))

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound => conclusionGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
    (@Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad (σTr Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σQ Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σprefixOf Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σT Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σTailProp Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σtGood Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σtBad Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (hAgreeGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (hYesGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (σrefutes Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound)
    (hSoundGlue Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound))

open WenBridges.Guard in
def spec : Spec where
  id := "sound_prefix_monitor_passes_bad"
  wenZh := "验过坏"
  wenEn := "sound_prefix_monitor_passes_bad"
  wenUnit := "C2-FIREWALL"
  wenFile := "wen/wen-native/01_c1_four_laws.wenz"
  wenCoreFile := "wen/wen-core/01_c1_four_laws.wenc"
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenThm := ``WenCone.sound_prefix_monitor_passes_bad.DaoliKernelV2Export.sound_prefix_monitor_passes_bad
  daoThm := ``Dao.Core.Kernel.Boundaries.soundPrefixMonitorPassesBad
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
  specialised := "Convert the time and the two Boolean verdicts by their constructors. The soundness premise and the final negative verdict use the same time."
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
    { sort := "carrier", index := 3, name := "T", glue := ``σT },
    { sort := "carrier", index := 4, name := "TailProp", glue := ``σTailProp },
    { sort := "carrier", index := 5, name := "tGood", glue := ``σtGood },
    { sort := "carrier", index := 6, name := "tBad", glue := ``σtBad },
    { sort := "premise", index := 7, name := "hAgree", entry := ``DaoEntry.hAgree, glue := ``hAgreeGlue },
    { sort := "premise", index := 8, name := "hYes", entry := ``DaoEntry.hYes, glue := ``hYesGlue },
    { sort := "carrier", index := 9, name := "refutes", glue := ``σrefutes },
    { sort := "premise", index := 10, name := "hSound", entry := ``DaoEntry.hSound, glue := ``hSoundGlue },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]
  daoFromWen := .anonymous
  wenFromDao := ``wenFromDao
  dataBridges := [
    (``WEq, ``Eq, ``eqIff),
    (``WNat, ``Nat, ``timeBack),
    (``WBool, ``Bool, ``falseVerdict)]
  helpers := []

#eval WenBridges.Guard.run spec `WenBridges.SoundPrefixMonitorPassesBad

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao

end

end WenBridges.SoundPrefixMonitorPassesBad
