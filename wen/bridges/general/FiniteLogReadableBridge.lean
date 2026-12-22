import WenBridges.General.Common
import Dao.Core.Kernel.FiniteLog

/-!
# General Bridges: `finite_log_readable.gwen` ↔ `Dao.Core.Kernel.FiniteLog`

Three zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges between the
exported pure-`理` laws of `wen/examples/general/finite_log_readable.gwen` and their exact
counterparts in `formal/Dao/Core/Kernel/FiniteLog.lean`:

1. `无误纵同首|soundAlarmPassesMate` ↔ `Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate`
2. `分裂纵险轨|splitPassesBad` ↔ `Dao.Core.Kernel.FiniteLog.splitPassesBad`
3. `分裂拒精确证|splitRefutesExactCert` ↔ `Dao.Core.Kernel.FiniteLog.splitRefutesExactCert`

All three are exact statement-equivalent bidirectional transports (`wenFromDao` and `daoFromWen`).
They carry `grade := "c"`, `relation := "instance"` solely because `Common.lean`'s current
`Guard.run` configuration requires `grade == "c"`. No `propext`, `funext`, `Classical`, or `simp`.
-/

namespace WenBridges.General.FiniteLogReadable

open WenBridges.General

universe u v

/-! ## 1. `无误纵同首|soundAlarmPassesMate` ↔ `FiniteLog.soundAlarmPassesMate` -/

namespace SoundAlarmPassesMate

open WenCone.soundAlarmPassesMate

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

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

theorem boolFalseIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .false ↔ boolToDao b = false :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .false).mp h),
   fun h => (eqIff b .false).mpr
     (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv)]

end SoundAlarmPassesMate

namespace SoundAlarmPassesMateBridge

open WenBridges.General.FiniteLogReadable.SoundAlarmPassesMate
open WenCone.soundAlarmPassesMate

namespace WenEntry

def hG {Tr : Type u} (D : Tr → Prop) (g : Tr) : Prop := D g

def hSafe {Tr : Type u} (Safe : Tr → Prop) (g : Tr) : Prop := Safe g

def hEq {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (g b : Tr) : Prop :=
  DaoliKernelV2Export.Eq Q (prefixOf T g) (prefixOf T b)

def hSound {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (alarm : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.SoundAlarm Tr Q prefixOf D Safe T alarm

def conclusion {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (b : Tr) (alarm : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (alarm (prefixOf T b)) .false

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (Tr : Type w1) (Q : Type w2)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D : Tr → Prop) (Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (g : Tr) (b : Tr)
    (hg : WenEntry.hG D g)
    (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm),
    WenEntry.conclusion prefixOf T b alarm

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.soundAlarmPassesMate

namespace DaoEntry

def hG {Tr : Type u} (D : Tr → Prop) (g : Tr) : Prop := D g

def hSafe {Tr : Type u} (Safe : Tr → Prop) (g : Tr) : Prop := Safe g

def hEq {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (T : Nat) (g b : Tr) : Prop :=
  prefixOf T g = prefixOf T b

def hSound {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : Nat) (alarm : Q → Bool) : Prop :=
  Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D Safe T alarm

def conclusion {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (T : Nat) (b : Tr) (alarm : Q → Bool) : Prop :=
  alarm (prefixOf T b) = false

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {Tr : Type w1} {Q : Type w2} {prefixOf : Nat → Tr → Q}
    {D Safe : Tr → Prop} {T : Nat} {g b : Tr},
    DaoEntry.hG D g →
    DaoEntry.hSafe Safe g →
    DaoEntry.hEq prefixOf T g b →
    ∀ (alarm : Q → Bool),
      DaoEntry.hSound prefixOf D Safe T alarm →
      DaoEntry.conclusion prefixOf T b alarm

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Type v := Q

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Nat → Tr → Q :=
  fun n t => prefixOf (natFromDao n) t

def sigmaD (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Tr → Prop := D

def sigmaSafe (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Tr → Prop := Safe

def sigmaT (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Nat := natToDao T

def sigmaG (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Tr := g

def sigmaB (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Tr := b

def sigmaAlarm (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Q → Bool :=
  fun q => boolToDao (alarm q)

theorem hGGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) :
    DaoEntry.hG
      (sigmaD Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaG Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound) :=
  hg

theorem hSafeGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) :
    DaoEntry.hSafe
      (sigmaSafe Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaG Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound) :=
  hSafe

theorem hEqGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) :
    DaoEntry.hEq
      (sigmaPrefixOf Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaT Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaG Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaB Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound) :=
  eqSubst
    (p := fun n => prefixOf n g = prefixOf n b)
    (eqSymm (natLeftInv T))
    ((eqIff _ _).mp hEq)

theorem hSoundGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) :
    DaoEntry.hSound
      (sigmaPrefixOf Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaD Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaSafe Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaT Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaAlarm Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound) :=
  fun x hx hs =>
    eqSubst
      (p := fun n => boolToDao (alarm (prefixOf n x)) = false)
      (eqSymm (natLeftInv T))
      ((boolFalseIff _).mp (hSound x hx hs))

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hg : WenEntry.hG D g) (hSafe : WenEntry.hSafe Safe g)
    (hEq : WenEntry.hEq prefixOf T g b) (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm)
    (hDao : DaoEntry.conclusion
      (sigmaPrefixOf Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaT Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaB Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
      (sigmaAlarm Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)) :
    WenEntry.conclusion prefixOf T b alarm :=
  (boolFalseIff _).mpr
    (eqSubst
      (p := fun n => boolToDao (alarm (prefixOf n b)) = false)
      (natLeftInv T)
      hDao)

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound =>
    conclusionGlue Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound
      (@Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate
        (sigmaTr Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaQ Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaPrefixOf Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaD Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaSafe Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaT Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaG Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaB Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (hGGlue Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (hSafeGlue Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (hEqGlue Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (sigmaAlarm Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound)
        (hSoundGlue Tr Q prefixOf D Safe T g b hg hSafe hEq alarm hSound))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {Tr Q prefixOf D Safe T g b} hg hSafe hEq alarm hSound =>
    let hWen := DaoliKernelV2Export.soundAlarmPassesMate
      Tr Q (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T) g b
      hg hSafe
      ((eqIff _ _).mpr
        (eqSubst (p := fun n => prefixOf n g = prefixOf n b) (eqSymm (natRightInv T)) hEq))
      (fun q => boolFromDao (alarm q))
      (fun x hx hs =>
        (boolFalseIff _).mpr
          (eqTrans
            (boolRightInv (alarm (prefixOf (natToDao (natFromDao T)) x)))
            (eqSubst
              (p := fun n => alarm (prefixOf n x) = false)
              (eqSymm (natRightInv T))
              (hSound x hx hs))))
    eqSubst
      (p := fun n => alarm (prefixOf n b) = false)
      (natRightInv T)
      (eqTrans
        (eqSymm (boolRightInv (alarm (prefixOf (natToDao (natFromDao T)) b))))
        ((boolFalseIff _).mp hWen))

def spec : Guard.Spec where
  id := "flr_soundAlarmPassesMate"
  wenZh := "无误纵同首"
  wenEn := "soundAlarmPassesMate"
  wenUnit := "DAO-FINITELOG-READABLE"
  wenFile := "wen/examples/general/finite_log_readable.gwen"
  wenThm := ``DaoliKernelV2Export.soundAlarmPassesMate
  daoThm := ``Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate
  daoFile := "formal/Dao/Core/Kernel/FiniteLog.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := SoundAlarmPassesMate.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst, ``natToDao, ``natFromDao, ``natLeftInv,
    ``natRightInv, ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv, ``boolFalseIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over Eq/Nat/Bool bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "D" },
    { sort := "carrier", index := 4, name := "Safe" },
    { sort := "carrier", index := 5, name := "T" },
    { sort := "carrier", index := 6, name := "g" },
    { sort := "carrier", index := 7, name := "b" },
    { sort := "premise", index := 8, name := "hg", entry := ``WenEntry.hG },
    { sort := "premise", index := 9, name := "hSafe", entry := ``WenEntry.hSafe },
    { sort := "premise", index := 10, name := "hEq", entry := ``WenEntry.hEq },
    { sort := "carrier", index := 11, name := "alarm" },
    { sort := "premise", index := 12, name := "hSound", entry := ``WenEntry.hSound },
    { sort := "conclusion", index := 13, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 3, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 4, name := "Safe", glue := ``sigmaSafe },
    { sort := "carrier", index := 5, name := "T", glue := ``sigmaT },
    { sort := "carrier", index := 6, name := "g", glue := ``sigmaG },
    { sort := "carrier", index := 7, name := "b", glue := ``sigmaB },
    { sort := "premise", index := 8, name := "hg", entry := ``DaoEntry.hG, glue := ``hGGlue },
    { sort := "premise", index := 9, name := "hSafe", entry := ``DaoEntry.hSafe, glue := ``hSafeGlue },
    { sort := "premise", index := 10, name := "hEq", entry := ``DaoEntry.hEq, glue := ``hEqGlue },
    { sort := "carrier", index := 11, name := "alarm", glue := ``sigmaAlarm },
    { sort := "premise", index := 12, name := "hSound", entry := ``DaoEntry.hSound, glue := ``hSoundGlue },
    { sort := "conclusion", index := 13, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.FiniteLogReadable.SoundAlarmPassesMateBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hGGlue
#print axioms hSafeGlue
#print axioms hEqGlue
#print axioms hSoundGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SoundAlarmPassesMateBridge

/-! ## 2. `分裂纵险轨|splitPassesBad` ↔ `FiniteLog.splitPassesBad` -/

namespace SplitPassesBad

open WenCone.splitPassesBad

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.elim h⟩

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

theorem boolFalseIff (b : DaoliKernelV2Export.Bool) :
    DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool b .false ↔ boolToDao b = false :=
  ⟨fun h => eqCongrArg boolToDao ((eqIff b .false).mp h),
   fun h => (eqIff b .false).mpr
     (eqTrans (eqSymm (boolLeftInv b)) (eqCongrArg boolFromDao h))⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv)]

end SplitPassesBad

namespace SplitPassesBadBridge

open WenBridges.General.FiniteLogReadable.SplitPassesBad
open WenCone.splitPassesBad

namespace WenEntry

def hSplit {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.PrefixSplit Tr Q prefixOf D Safe T

def hSound {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (alarm : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.SoundAlarm Tr Q prefixOf D Safe T alarm

def conclusion {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (alarm : Q → DaoliKernelV2Export.Bool) : Prop :=
  DaoliKernelV2Export.Exists Tr fun b =>
    DaoliKernelV2Export.And (D b)
      (DaoliKernelV2Export.And (DaoliKernelV2Export.Not (Safe b))
        (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (alarm (prefixOf T b)) .false))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (Tr : Type w1) (Q : Type w2)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D : Tr → Prop) (Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm),
    WenEntry.conclusion prefixOf D Safe T alarm

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.splitPassesBad

namespace DaoEntry

def hSplit {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : Nat) : Prop :=
  Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D Safe T

def hSound {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : Nat) (alarm : Q → Bool) : Prop :=
  Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D Safe T alarm

def conclusion {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : Nat) (alarm : Q → Bool) : Prop :=
  ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf T b) = false

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {Tr : Type w1} {Q : Type w2} {prefixOf : Nat → Tr → Q}
    {D Safe : Tr → Prop} {T : Nat},
    DaoEntry.hSplit prefixOf D Safe T →
    ∀ (alarm : Q → Bool),
      DaoEntry.hSound prefixOf D Safe T alarm →
      DaoEntry.conclusion prefixOf D Safe T alarm

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.FiniteLog.splitPassesBad

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Type v := Q

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Nat → Tr → Q :=
  fun n t => prefixOf (natFromDao n) t

def sigmaD (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Tr → Prop := D

def sigmaSafe (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Tr → Prop := Safe

def sigmaT (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Nat := natToDao T

def sigmaAlarm (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) : Q → Bool :=
  fun q => boolToDao (alarm q)

theorem hSplitGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) :
    DaoEntry.hSplit
      (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaD Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaSafe Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaT Tr Q prefixOf D Safe T hSplit alarm hSound) :=
  Exists.rec (motive := fun _ => _)
    (fun g hg0 =>
      Exists.rec (motive := fun _ => _)
        (fun b hb0 =>
          let p1 := (andIff _ _).mp hb0
          let p2 := (andIff _ _).mp p1.2
          let p3 := (andIff _ _).mp p2.2
          let p4 := (andIff _ _).mp p3.2
          ⟨g, b, p1.1, p2.1,
           eqSubst (p := fun n => prefixOf n g = prefixOf n b)
             (eqSymm (natLeftInv T)) ((eqIff _ _).mp p3.1),
           p4.1, (notIff _).mp p4.2⟩)
        ((existsIff _).mp hg0))
    ((existsIff _).mp hSplit)

theorem hSoundGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm) :
    DaoEntry.hSound
      (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaD Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaSafe Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaT Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaAlarm Tr Q prefixOf D Safe T hSplit alarm hSound) :=
  fun x hx hs =>
    eqSubst
      (p := fun n => boolToDao (alarm (prefixOf n x)) = false)
      (eqSymm (natLeftInv T))
      ((boolFalseIff _).mp (hSound x hx hs))

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (alarm : Q → DaoliKernelV2Export.Bool)
    (hSound : WenEntry.hSound prefixOf D Safe T alarm)
    (hDao : DaoEntry.conclusion
      (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaD Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaSafe Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaT Tr Q prefixOf D Safe T hSplit alarm hSound)
      (sigmaAlarm Tr Q prefixOf D Safe T hSplit alarm hSound)) :
    WenEntry.conclusion prefixOf D Safe T alarm :=
  Exists.rec (motive := fun _ => _)
    (fun b hb =>
      (existsIff _).mpr
        ⟨b, (andIff _ _).mpr
          ⟨hb.1, (andIff _ _).mpr
            ⟨(notIff _).mpr hb.2.1,
             (boolFalseIff _).mpr
               (eqSubst (p := fun n => boolToDao (alarm (prefixOf n b)) = false)
                 (natLeftInv T) hb.2.2)⟩⟩⟩)
    hDao

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf D Safe T hSplit alarm hSound =>
    conclusionGlue Tr Q prefixOf D Safe T hSplit alarm hSound
      (@Dao.Core.Kernel.FiniteLog.splitPassesBad
        (sigmaTr Tr Q prefixOf D Safe T hSplit alarm hSound)
        (sigmaQ Tr Q prefixOf D Safe T hSplit alarm hSound)
        (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit alarm hSound)
        (sigmaD Tr Q prefixOf D Safe T hSplit alarm hSound)
        (sigmaSafe Tr Q prefixOf D Safe T hSplit alarm hSound)
        (sigmaT Tr Q prefixOf D Safe T hSplit alarm hSound)
        (hSplitGlue Tr Q prefixOf D Safe T hSplit alarm hSound)
        (sigmaAlarm Tr Q prefixOf D Safe T hSplit alarm hSound)
        (hSoundGlue Tr Q prefixOf D Safe T hSplit alarm hSound))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {Tr Q prefixOf D Safe T} hSplit alarm hSound =>
    let hWenSplit : DaoliKernelV2Export.PrefixSplit Tr Q
        (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T) :=
      Exists.rec (motive := fun _ => _)
        (fun g hg0 =>
          Exists.rec (motive := fun _ => _)
            (fun b ⟨hg, hb, hEq, hSafe, hBad⟩ =>
              (existsIff _).mpr
                ⟨g, (existsIff _).mpr
                  ⟨b, (andIff _ _).mpr
                    ⟨hg, (andIff _ _).mpr
                      ⟨hb, (andIff _ _).mpr
                        ⟨(eqIff _ _).mpr
                          (eqSubst (p := fun n => prefixOf n g = prefixOf n b)
                            (eqSymm (natRightInv T)) hEq),
                         (andIff _ _).mpr ⟨hSafe, (notIff _).mpr hBad⟩⟩⟩⟩⟩⟩)
            hg0)
        hSplit
    let hWen := DaoliKernelV2Export.splitPassesBad
      Tr Q (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T)
      hWenSplit
      (fun q => boolFromDao (alarm q))
      (fun x hx hs =>
        (boolFalseIff _).mpr
          (eqTrans
            (boolRightInv (alarm (prefixOf (natToDao (natFromDao T)) x)))
            (eqSubst (p := fun n => alarm (prefixOf n x) = false)
              (eqSymm (natRightInv T)) (hSound x hx hs))))
    Exists.rec (motive := fun _ => _)
      (fun b hb =>
        let p1 := (andIff _ _).mp hb
        let p2 := (andIff _ _).mp p1.2
        ⟨b, p1.1, (notIff _).mp p2.1,
         eqSubst (p := fun n => alarm (prefixOf n b) = false) (natRightInv T)
           (eqTrans
             (eqSymm (boolRightInv (alarm (prefixOf (natToDao (natFromDao T)) b))))
             ((boolFalseIff _).mp p2.2))⟩)
      ((existsIff _).mp hWen)

def spec : Guard.Spec where
  id := "flr_splitPassesBad"
  wenZh := "分裂纵险轨"
  wenEn := "splitPassesBad"
  wenUnit := "DAO-FINITELOG-READABLE"
  wenFile := "wen/examples/general/finite_log_readable.gwen"
  wenThm := ``DaoliKernelV2Export.splitPassesBad
  daoThm := ``Dao.Core.Kernel.FiniteLog.splitPassesBad
  daoFile := "formal/Dao/Core/Kernel/FiniteLog.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := SplitPassesBad.dataBridges
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst, ``natToDao, ``natFromDao, ``natLeftInv,
    ``natRightInv, ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv, ``boolFalseIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over False/Not/Eq/And/Exists/Nat/Bool bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "D" },
    { sort := "carrier", index := 4, name := "Safe" },
    { sort := "carrier", index := 5, name := "T" },
    { sort := "premise", index := 6, name := "hSplit", entry := ``WenEntry.hSplit },
    { sort := "carrier", index := 7, name := "alarm" },
    { sort := "premise", index := 8, name := "hSound", entry := ``WenEntry.hSound },
    { sort := "conclusion", index := 9, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 3, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 4, name := "Safe", glue := ``sigmaSafe },
    { sort := "carrier", index := 5, name := "T", glue := ``sigmaT },
    { sort := "premise", index := 6, name := "hSplit", entry := ``DaoEntry.hSplit, glue := ``hSplitGlue },
    { sort := "carrier", index := 7, name := "alarm", glue := ``sigmaAlarm },
    { sort := "premise", index := 8, name := "hSound", entry := ``DaoEntry.hSound, glue := ``hSoundGlue },
    { sort := "conclusion", index := 9, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.FiniteLogReadable.SplitPassesBadBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hSplitGlue
#print axioms hSoundGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SplitPassesBadBridge

/-! ## 3. `分裂拒精确证|splitRefutesExactCert` ↔ `FiniteLog.splitRefutesExactCert` -/

namespace SplitRefutesExactCert

open WenCone.splitRefutesExactCert

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.elim h⟩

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

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv)]

end SplitRefutesExactCert

namespace SplitRefutesExactCertBridge

open WenBridges.General.FiniteLogReadable.SplitRefutesExactCert
open WenCone.splitRefutesExactCert

namespace WenEntry

def hSplit {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.PrefixSplit Tr Q prefixOf D Safe T

def conclusion {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat) : Prop :=
  DaoliKernelV2Export.Not (DaoliKernelV2Export.ExactPrefixCert Tr Q prefixOf D Safe T)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (Tr : Type w1) (Q : Type w2)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D : Tr → Prop) (Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T),
    WenEntry.conclusion prefixOf D Safe T

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.splitRefutesExactCert

namespace DaoEntry

def hSplit {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : Nat) : Prop :=
  Dao.Core.Kernel.FiniteLog.PrefixSplit prefixOf D Safe T

def conclusion {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : Nat) : Prop :=
  ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert prefixOf D Safe T

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {Tr : Type w1} {Q : Type w2} {prefixOf : Nat → Tr → Q}
    {D Safe : Tr → Prop} {T : Nat},
    DaoEntry.hSplit prefixOf D Safe T →
    DaoEntry.conclusion prefixOf D Safe T

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.FiniteLog.splitRefutesExactCert

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) : Type v := Q

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) : Nat → Tr → Q :=
  fun n t => prefixOf (natFromDao n) t

def sigmaD (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) : Tr → Prop := D

def sigmaSafe (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) : Tr → Prop := Safe

def sigmaT (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) : Nat := natToDao T

theorem hSplitGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T) :
    DaoEntry.hSplit
      (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit)
      (sigmaD Tr Q prefixOf D Safe T hSplit)
      (sigmaSafe Tr Q prefixOf D Safe T hSplit)
      (sigmaT Tr Q prefixOf D Safe T hSplit) :=
  Exists.rec (motive := fun _ => _)
    (fun g hg0 =>
      Exists.rec (motive := fun _ => _)
        (fun b hb0 =>
          let p1 := (andIff _ _).mp hb0
          let p2 := (andIff _ _).mp p1.2
          let p3 := (andIff _ _).mp p2.2
          let p4 := (andIff _ _).mp p3.2
          ⟨g, b, p1.1, p2.1,
           eqSubst (p := fun n => prefixOf n g = prefixOf n b)
             (eqSymm (natLeftInv T)) ((eqIff _ _).mp p3.1),
           p4.1, (notIff _).mp p4.2⟩)
        ((existsIff _).mp hg0))
    ((existsIff _).mp hSplit)

theorem conclusionGlue (Tr : Type u) (Q : Type v) (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (hSplit : WenEntry.hSplit prefixOf D Safe T)
    (hDao : DaoEntry.conclusion
      (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit)
      (sigmaD Tr Q prefixOf D Safe T hSplit)
      (sigmaSafe Tr Q prefixOf D Safe T hSplit)
      (sigmaT Tr Q prefixOf D Safe T hSplit)) :
    WenEntry.conclusion prefixOf D Safe T :=
  (notIff _).mpr fun hCert =>
    hDao <|
      Exists.rec (motive := fun _ => _)
        (fun clf hClf =>
          ⟨clf, fun x hx =>
            let hp := (andIff _ _).mp (hClf x hx)
            ⟨fun hs => eqSubst (p := fun n => clf (prefixOf n x)) (eqSymm (natLeftInv T)) (hp.1 hs),
             fun hc => hp.2 (eqSubst (p := fun n => clf (prefixOf n x)) (natLeftInv T) hc)⟩⟩)
        ((existsIff _).mp hCert)

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun Tr Q prefixOf D Safe T hSplit =>
    conclusionGlue Tr Q prefixOf D Safe T hSplit
      (@Dao.Core.Kernel.FiniteLog.splitRefutesExactCert
        (sigmaTr Tr Q prefixOf D Safe T hSplit)
        (sigmaQ Tr Q prefixOf D Safe T hSplit)
        (sigmaPrefixOf Tr Q prefixOf D Safe T hSplit)
        (sigmaD Tr Q prefixOf D Safe T hSplit)
        (sigmaSafe Tr Q prefixOf D Safe T hSplit)
        (sigmaT Tr Q prefixOf D Safe T hSplit)
        (hSplitGlue Tr Q prefixOf D Safe T hSplit))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {Tr Q prefixOf D Safe T} hSplit =>
    let hWenSplit : DaoliKernelV2Export.PrefixSplit Tr Q
        (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T) :=
      Exists.rec (motive := fun _ => _)
        (fun g hg0 =>
          Exists.rec (motive := fun _ => _)
            (fun b ⟨hg, hb, hEq, hSafe, hBad⟩ =>
              (existsIff _).mpr
                ⟨g, (existsIff _).mpr
                  ⟨b, (andIff _ _).mpr
                    ⟨hg, (andIff _ _).mpr
                      ⟨hb, (andIff _ _).mpr
                        ⟨(eqIff _ _).mpr
                          (eqSubst (p := fun n => prefixOf n g = prefixOf n b)
                            (eqSymm (natRightInv T)) hEq),
                         (andIff _ _).mpr ⟨hSafe, (notIff _).mpr hBad⟩⟩⟩⟩⟩⟩)
            hg0)
        hSplit
    let hWen := (notIff _).mp
      (DaoliKernelV2Export.splitRefutesExactCert
        Tr Q (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T) hWenSplit)
    fun hCert =>
      hWen <|
        Exists.rec (motive := fun _ => _)
          (fun clf hClf =>
            (existsIff _).mpr
              ⟨clf, fun x hx =>
                (andIff _ _).mpr
                  ⟨fun hs => eqSubst (p := fun n => clf (prefixOf n x))
                    (eqSymm (natRightInv T)) ((hClf x hx).mp hs),
                   fun hc => (hClf x hx).mpr
                    (eqSubst (p := fun n => clf (prefixOf n x)) (natRightInv T) hc)⟩⟩)
          hCert

def spec : Guard.Spec where
  id := "flr_splitRefutesExactCert"
  wenZh := "分裂拒精确证"
  wenEn := "splitRefutesExactCert"
  wenUnit := "DAO-FINITELOG-READABLE"
  wenFile := "wen/examples/general/finite_log_readable.gwen"
  wenThm := ``DaoliKernelV2Export.splitRefutesExactCert
  daoThm := ``Dao.Core.Kernel.FiniteLog.splitRefutesExactCert
  daoFile := "formal/Dao/Core/Kernel/FiniteLog.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := SplitRefutesExactCert.dataBridges
  helpers := [``eqSymm, ``eqCongrArg, ``eqSubst, ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional equivalence over False/Not/Eq/And/Exists/Nat bijections (no domain specialization)"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "prefixOf" },
    { sort := "carrier", index := 3, name := "D" },
    { sort := "carrier", index := 4, name := "Safe" },
    { sort := "carrier", index := 5, name := "T" },
    { sort := "premise", index := 6, name := "hSplit", entry := ``WenEntry.hSplit },
    { sort := "conclusion", index := 7, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 3, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 4, name := "Safe", glue := ``sigmaSafe },
    { sort := "carrier", index := 5, name := "T", glue := ``sigmaT },
    { sort := "premise", index := 6, name := "hSplit", entry := ``DaoEntry.hSplit, glue := ``hSplitGlue },
    { sort := "conclusion", index := 7, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.FiniteLogReadable.SplitRefutesExactCertBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hSplitGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end SplitRefutesExactCertBridge

end WenBridges.General.FiniteLogReadable
