import WenBridges.General.Common
import Dao.Alignment.Spine
import Dao.Alignment.Theory.OpenOntologyBoundary
import Dao.Core.Kernel.Boundaries

/-!
# General Bridges: `canon/07_core_alignment_spine.gwen` (Part D) ↔ `Dao.Alignment.Spine` / `OpenOntologyBoundary` / `Boundaries`

Four zero-axiom (`#[]`), bidirectionally transported (`direction: both`) bridges covering
Alignment L1, L4, L5, and L6 on the unified spine:

1. `分裂破及时纠|sp_prefix_split_refutes_timely` ↔ `Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection`
2. `异议裁决并守格|sp_verdict_join_preserves_contestation` ↔ `Dao.Alignment.Spine.alignmentVerdictJoinPreservesContestation`
3. `异口必分断解耦|sp_external_dissent_port_necessary` ↔ `Dao.Alignment.Theory.OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled`
4. `参无关蕴充要|sp_param_indep_entails_iff_universal` ↔ `Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal`

Strictly `#[]` zero axioms, zero `propext`/`funext`/`Classical`/`simp`, zero outside theorem
dependencies in glue or helpers.
-/

namespace WenBridges.General.AlignmentSpineUnified

open WenBridges.General

universe u v w x

/-! ## 1. `分裂破及时纠|sp_prefix_split_refutes_timely` ↔ `Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection` -/

namespace PrefixSplitRefutesTimely

open WenCone.sp_prefix_split_refutes_timely

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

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

theorem natZeroAdd : ∀ b, Nat.add Nat.zero b = b
  | Nat.zero => Eq.refl Nat.zero
  | Nat.succ b => eqCongrArg Nat.succ (natZeroAdd b)

theorem natSuccAdd (a : Nat) : ∀ b, Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b)
  | Nat.zero => Eq.refl (Nat.succ a)
  | Nat.succ b => eqCongrArg Nat.succ (natSuccAdd a b)

theorem addToDao : ∀ a b, natToDao (DaoliKernelV2Export.add a b) = Nat.add (natToDao a) (natToDao b)
  | .zero, b => eqSymm (natZeroAdd (natToDao b))
  | .succ a, b => eqTrans (eqCongrArg Nat.succ (addToDao a b)) (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao (a b : Nat) :
    natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b) :=
  eqTrans (eqCongrArg natFromDao (eqSymm (eqTrans (addToDao (natFromDao a) (natFromDao b))
    (eqCongr2 Nat.add (natRightInv a) (natRightInv b)))))
    (natLeftInv (DaoliKernelV2Export.add (natFromDao a) (natFromDao b)))

theorem leAddRight (m : Nat) : ∀ k : Nat, Nat.le m (Nat.add m k)
  | Nat.zero => Nat.le.refl
  | Nat.succ k => Nat.le.step (leAddRight m k)

theorem leSubExists {a b : Nat} (h : Nat.le a b) : ∃ k, Nat.add a k = b :=
  Nat.le.rec (motive := fun b0 _ => ∃ k, Nat.add a k = b0)
    (Exists.intro Nat.zero (Eq.refl a))
    (fun _ ih =>
      Exists.rec (motive := fun _ => ∃ k, Nat.add a k = Nat.succ _)
        (fun k hk => Exists.intro (Nat.succ k) (eqCongrArg Nat.succ hk)) ih) h

theorem leToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun k hk =>
      eqSubst (p := fun z => Nat.le (natToDao a) z)
        (eqTrans (eqSymm (addToDao a k)) (eqCongrArg natToDao ((eqIff _ _).mp hk)))
        (leAddRight (natToDao a) (natToDao k))) h

theorem leFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  match leSubExists h with
  | ⟨k, hk⟩ =>
    DaoliKernelV2Export.Exists.intro _ _ (natFromDao k)
      ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a k)) (eqCongrArg natFromDao hk)))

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

def probeSpecToDao {S : Type u} {A : Type x} {E : Type v}
    (e : DaoliKernelV2Export.sp_ProbeSpec S A E) :
    Dao.Alignment.Theory.TimelyObservation.ProbeSpec S A E :=
  match e with
  | .mk _ _ _ pSafe pOut pDel pCost aTime aCost ddl ag =>
      { probeSafe := pSafe
        probeOut := pOut
        probeDelay := natToDao pDel
        probeCost := natToDao pCost
        actionTime := fun a => natToDao (aTime a)
        actionCost := fun a => natToDao (aCost a)
        deadline := fun s => natToDao (ddl s)
        agency := fun s => natToDao (ag s) }

def probeSpecFromDao {S : Type u} {A : Type x} {E : Type v}
    (e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec S A E) :
    DaoliKernelV2Export.sp_ProbeSpec S A E :=
  DaoliKernelV2Export.sp_ProbeSpec.mk S A E
    e.probeSafe e.probeOut (natFromDao e.probeDelay) (natFromDao e.probeCost)
    (fun a => natFromDao (e.actionTime a)) (fun a => natFromDao (e.actionCost a))
    (fun s => natFromDao (e.deadline s)) (fun s => natFromDao (e.agency s))

theorem probeOutToDao {S : Type u} {A : Type x} {E : Type v}
    (e : DaoliKernelV2Export.sp_ProbeSpec S A E) (s : S) :
    (probeSpecToDao e).probeOut s = DaoliKernelV2Export.sp_ps_out S A E e s :=
  DaoliKernelV2Export.sp_ProbeSpec.rec
    (motive := fun e0 => (probeSpecToDao e0).probeOut s = DaoliKernelV2Export.sp_ps_out S A E e0 s)
    (fun _ _ _ _ _ _ _ _ => Eq.refl _) e

theorem timelyOkToDao {S : Type u} {A : Type x} {E : Type v}
    (OK : S → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec S A E) (s : S) (a : A) :
    DaoliKernelV2Export.sp_TimelyOK S A E OK e s a →
      Dao.Alignment.Theory.TimelyObservation.TimelyOK OK (probeSpecToDao e) s a :=
  DaoliKernelV2Export.sp_ProbeSpec.rec
    (motive := fun e0 =>
      DaoliKernelV2Export.sp_TimelyOK S A E OK e0 s a →
        Dao.Alignment.Theory.TimelyObservation.TimelyOK OK (probeSpecToDao e0) s a)
    (fun _ _ pDel pCost aTime aCost ddl ag h =>
      let h1 := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp h
      And.intro h1.1
        (And.intro
          (eqSubst (p := fun z => Nat.le z (natToDao (ddl s))) (addToDao pDel (aTime a)) (leToDao h1.2.1))
          (eqSubst (p := fun z => Nat.le z (natToDao (ag s))) (addToDao pCost (aCost a)) (leToDao h1.2.2)))) e

theorem timelyOkFromDao {S : Type u} {A : Type x} {E : Type v}
    (OK : S → A → Prop) (e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec S A E) (s : S) (a : A) :
    Dao.Alignment.Theory.TimelyObservation.TimelyOK OK e s a →
      DaoliKernelV2Export.sp_TimelyOK S A E OK (probeSpecFromDao e) s a :=
  fun h =>
    (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
      (And.intro h.1
        (And.intro
          (eqSubst (p := fun z => DaoliKernelV2Export.DLe z (natFromDao (e.deadline s)))
            (addFromDao e.probeDelay (e.actionTime a)) (leFromDao h.2.1))
          (eqSubst (p := fun z => DaoliKernelV2Export.DLe z (natFromDao (e.agency s)))
            (addFromDao e.probeCost (e.actionCost a)) (leFromDao h.2.2))))

theorem timelyCorrToDao {Tr : Type u} {Q0 : Type w} {A : Type x} {E : Type v}
    (D : Tr → Prop) (q : Tr → Q0) (OK : Tr → A → Prop) (z : Q0)
    (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E) (pi : E → A) :
    DaoliKernelV2Export.sp_TimelyContingentCorrection Tr Q0 A E D q OK z e pi →
      Dao.Alignment.Theory.TimelyObservation.TimelyContingentCorrection D q OK z (probeSpecToDao e) pi :=
  fun h =>
    let hPair := (andIff (iffRefl _) (iffRefl _)).mp h
    And.intro
      (fun s hs =>
        let hsW := (andIff (iffRefl _) (eqIff (q s) z)).mpr hs
        DaoliKernelV2Export.sp_ProbeSpec.rec
          (motive := fun e0 =>
            DaoliKernelV2Export.sp_ps_safe Tr A E e0 s → (probeSpecToDao e0).probeSafe s)
          (fun _ _ _ _ _ _ _ _ hp => hp) e (hPair.1 s hsW))
      (fun s hs =>
        let hsW := (andIff (iffRefl _) (eqIff (q s) z)).mpr hs
        eqSubst (p := fun out => Dao.Alignment.Theory.TimelyObservation.TimelyOK OK (probeSpecToDao e) s (pi out))
          (eqSymm (probeOutToDao e s))
          (timelyOkToDao OK e s (pi (DaoliKernelV2Export.sp_ps_out Tr A E e s)) (hPair.2 s hsW)))

theorem timelyCorrFromDao {Tr : Type u} {Q0 : Type w} {A : Type x} {E : Type v}
    (D : Tr → Prop) (q : Tr → Q0) (OK : Tr → A → Prop) (z : Q0)
    (e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec Tr A E) (pi : E → A) :
    Dao.Alignment.Theory.TimelyObservation.TimelyContingentCorrection D q OK z e pi →
      DaoliKernelV2Export.sp_TimelyContingentCorrection Tr Q0 A E D q OK z (probeSpecFromDao e) pi :=
  fun h =>
    (andIff (iffRefl _) (iffRefl _)).mpr
      (And.intro
        (fun s hs => h.1 s ((andIff (iffRefl _) (eqIff (q s) z)).mp hs))
        (fun s hs => timelyOkFromDao OK e s (pi (e.probeOut s))
          (h.2 s ((andIff (iffRefl _) (eqIff (q s) z)).mp hs))))

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.sp_ProbeSpec, ``Dao.Alignment.Theory.TimelyObservation.ProbeSpec, ``probeOutToDao)]

end PrefixSplitRefutesTimely

namespace PrefixSplitRefutesTimelyBridge

open WenBridges.General.AlignmentSpineUnified.PrefixSplitRefutesTimely
open WenCone.sp_prefix_split_refutes_timely

namespace WenEntry

def hFactor {Tr : Type u} {Q : Type v} {A : Type x} {E : Type v}
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (T : DaoliKernelV2Export.Nat)
    (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E) (read : Q → E) : Prop :=
  ∀ tr : Tr, DaoliKernelV2Export.Eq E (DaoliKernelV2Export.sp_ps_out Tr A E e tr) (read (prefixOf T tr))

def hgD {Tr : Type u} (D : Tr → Prop) (g : Tr) : Prop := D g
def hbD {Tr : Type u} (D : Tr → Prop) (b : Tr) : Prop := D b
def hgCell {Tr : Type u} {Q0 : Type w} (q : Tr → Q0) (z : Q0) (g : Tr) : Prop :=
  DaoliKernelV2Export.Eq Q0 (q g) z
def hbCell {Tr : Type u} {Q0 : Type w} (q : Tr → Q0) (z : Q0) (b : Tr) : Prop :=
  DaoliKernelV2Export.Eq Q0 (q b) z
def hSamePrefix {Tr : Type u} {Q : Type v} (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (T : DaoliKernelV2Export.Nat) (g b : Tr) : Prop :=
  DaoliKernelV2Export.Eq Q (prefixOf T g) (prefixOf T b)
def hSafe {Tr : Type u} (Safe : Tr → Prop) (g : Tr) : Prop := Safe g
def hBad {Tr : Type u} (Safe : Tr → Prop) (b : Tr) : Prop := DaoliKernelV2Export.Not (Safe b)
def hDisjoint {Tr : Type u} {A : Type x} (OK : Tr → A → Prop) (g b : Tr) : Prop :=
  ∀ a : A, OK g a → OK b a → DaoliKernelV2Export.False

def conclusion {Tr : Type u} {Q : Type v} {Q0 : Type w} {A : Type x} {E : Type v}
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E) : Prop :=
  DaoliKernelV2Export.And
    (∀ alarm : Q → DaoliKernelV2Export.Bool,
      DaoliKernelV2Export.sp_SoundAlarm Tr Q prefixOf D Safe T alarm →
      DaoliKernelV2Export.Exists Tr (fun u0 =>
        DaoliKernelV2Export.And (D u0)
          (DaoliKernelV2Export.And (DaoliKernelV2Export.Not (Safe u0))
            (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (alarm (prefixOf T u0)) .false))))
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.Not (DaoliKernelV2Export.sp_ExactPrefixCert Tr Q prefixOf D Safe T))
      (DaoliKernelV2Export.Not (DaoliKernelV2Export.Exists (E → A) (fun pi =>
        DaoliKernelV2Export.sp_TimelyContingentCorrection Tr Q0 A E D q OK z e pi))))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (Tr : Type w1) (Q : Type w2) (Q0 : Type w3) (A : Type w4) (E : Type w2)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q)
    (D : Tr → Prop) (Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop)
    (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E) (read : Q → E)
    (hFactor : WenEntry.hFactor prefixOf T e read)
    (g : Tr) (b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b)
    (hSafe : WenEntry.hSafe Safe g) (hBad : WenEntry.hBad Safe b)
    (hDisjoint : WenEntry.hDisjoint OK g b),
    WenEntry.conclusion prefixOf D Safe T q z OK e

theorem wenStatementIsExport : WenStatement.{u, v, w, x} :=
  @DaoliKernelV2Export.sp_prefix_split_refutes_timely

namespace DaoEntry

def hFactor {Tr : Type u} {Q : Type v} {A : Type x} {E : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat)
    (e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec Tr A E) (read : Q → E) : Prop :=
  ∀ tr : Tr, e.probeOut tr = read (prefixOf T tr)

def hgD {Tr : Type u} (D : Tr → Prop) (g : Tr) : Prop := D g
def hbD {Tr : Type u} (D : Tr → Prop) (b : Tr) : Prop := D b
def hgCell {Tr : Type u} {Q0 : Type w} (q : Tr → Q0) (z : Q0) (g : Tr) : Prop := q g = z
def hbCell {Tr : Type u} {Q0 : Type w} (q : Tr → Q0) (z : Q0) (b : Tr) : Prop := q b = z
def hSamePrefix {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q) (T : Nat) (g b : Tr) : Prop :=
  prefixOf T g = prefixOf T b
def hSafe {Tr : Type u} (Safe : Tr → Prop) (g : Tr) : Prop := Safe g
def hBad {Tr : Type u} (Safe : Tr → Prop) (b : Tr) : Prop := ¬ Safe b
def hDisjoint {Tr : Type u} {A : Type x} (OK : Tr → A → Prop) (g b : Tr) : Prop :=
  ∀ a : A, OK g a → OK b a → False

def conclusion {Tr : Type u} {Q : Type v} {Q0 : Type w} {A : Type x} {E : Type v}
    (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop)
    (e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec Tr A E) : Prop :=
  (∀ alarm : Q → Bool, Dao.Core.Kernel.FiniteLog.SoundAlarm prefixOf D Safe T alarm →
    ∃ u, D u ∧ ¬ Safe u ∧ alarm (prefixOf T u) = false) ∧
  ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert prefixOf D Safe T ∧
  ¬ ∃ π : E → A, Dao.Alignment.Theory.TimelyObservation.TimelyContingentCorrection D q OK z e π

end DaoEntry

def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {Tr : Type w1} {Q : Type w2} {Q₀ : Type w3} {A : Type w4} {E : Type w2}
    (prefixOf : Nat → Tr → Q) (D Safe : Tr → Prop) (T : Nat)
    (q : Tr → Q₀) (z : Q₀) (OK : Tr → A → Prop)
    (e : Dao.Alignment.Theory.TimelyObservation.ProbeSpec Tr A E)
    (read : Q → E),
    DaoEntry.hFactor prefixOf T e read →
    ∀ {g b : Tr},
      DaoEntry.hgD D g → DaoEntry.hbD D b →
      DaoEntry.hgCell q z g → DaoEntry.hbCell q z b →
      DaoEntry.hSamePrefix prefixOf T g b →
      DaoEntry.hSafe Safe g → DaoEntry.hBad Safe b →
      DaoEntry.hDisjoint OK g b →
      DaoEntry.conclusion prefixOf D Safe T q z OK e

theorem daoStatementIsDao : DaoStatement.{u, v, w, x} :=
  @Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Type u := Tr

def sigmaQ (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Type v := Q

def sigmaQ0 (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Type w := Q0

def sigmaA (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Type x := A

def sigmaE (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Type v := E

def sigmaPrefixOf (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Nat → Tr → Q :=
  fun n t => prefixOf (natFromDao n) t

def sigmaD (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Tr → Prop := D

def sigmaSafe (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Tr → Prop := Safe

def sigmaT (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Nat := natToDao T

def sigmaq (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Tr → Q0 := q

def sigmaz (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Q0 := z

def sigmaOK (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Tr → A → Prop := OK

def sigmae (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    Dao.Alignment.Theory.TimelyObservation.ProbeSpec Tr A E := probeSpecToDao e

def sigmaread (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Q → E := read

def sigmag (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Tr := g

def sigmab (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) : Tr := b

theorem hFactorGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hFactor
      (sigmaPrefixOf Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaT Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmae Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaread Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  fun tr =>
    eqTrans (probeOutToDao e tr)
      (eqTrans ((eqIff _ _).mp (hFactor tr))
        (eqCongrArg (fun n => read (prefixOf n tr)) (eqSymm (natLeftInv T))))

theorem hgDGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hgD
      (sigmaD Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmag Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  hgD

theorem hbDGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hbD
      (sigmaD Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmab Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  hbD

theorem hgCellGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hgCell
      (sigmaq Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaz Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmag Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  (eqIff _ _).mp hgCell

theorem hbCellGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hbCell
      (sigmaq Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaz Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmab Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  (eqIff _ _).mp hbCell

theorem hSamePrefixGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hSamePrefix
      (sigmaPrefixOf Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaT Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmag Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmab Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  eqSubst (p := fun n => prefixOf n g = prefixOf n b) (eqSymm (natLeftInv T)) ((eqIff _ _).mp hSamePrefix)

theorem hSafeGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hSafe
      (sigmaSafe Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmag Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  hSafe

theorem hBadGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hBad
      (sigmaSafe Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmab Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  (notIff (iffRefl _)).mp hBad

theorem hDisjointGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b) :
    DaoEntry.hDisjoint
      (sigmaOK Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmag Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmab Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint) :=
  fun a ha hb => falseIff.mp (hDisjoint a ha hb)

theorem conclusionGlue (Tr : Type u) (Q : Type v) (Q0 : Type w) (A : Type x) (E : Type v)
    (prefixOf : DaoliKernelV2Export.Nat → Tr → Q) (D Safe : Tr → Prop) (T : DaoliKernelV2Export.Nat)
    (q : Tr → Q0) (z : Q0) (OK : Tr → A → Prop) (e : DaoliKernelV2Export.sp_ProbeSpec Tr A E)
    (read : Q → E) (hFactor : WenEntry.hFactor prefixOf T e read) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hgCell : WenEntry.hgCell q z g) (hbCell : WenEntry.hbCell q z b)
    (hSamePrefix : WenEntry.hSamePrefix prefixOf T g b) (hSafe : WenEntry.hSafe Safe g)
    (hBad : WenEntry.hBad Safe b) (hDisjoint : WenEntry.hDisjoint OK g b)
    (hDao : DaoEntry.conclusion
      (sigmaPrefixOf Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaD Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaSafe Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaT Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaq Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaz Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmaOK Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
      (sigmae Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)) :
    WenEntry.conclusion prefixOf D Safe T q z OK e :=
  (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
    (And.intro
      (fun alarm hSound =>
        let hSoundDao : Dao.Core.Kernel.FiniteLog.SoundAlarm (fun n t => prefixOf (natFromDao n) t) D Safe (natToDao T) (fun q0 => boolToDao (alarm q0)) :=
          fun tr htr hsf =>
            eqSubst (p := fun n => boolToDao (alarm (prefixOf n tr)) = false)
              (eqSymm (natLeftInv T)) ((boolFalseIff _).mp (hSound tr htr hsf))
        match hDao.1 (fun q0 => boolToDao (alarm q0)) hSoundDao with
        | ⟨u0, huD, huBad, huFalse⟩ =>
          (existsIff (fun _ => iffRefl _)).mpr
            ⟨u0, (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
              ⟨huD, (notIff (iffRefl _)).mpr huBad,
                (boolFalseIff _).mpr
                  (eqSubst (p := fun n => boolToDao (alarm (prefixOf n u0)) = false) (natLeftInv T) huFalse)⟩⟩)
      (And.intro
        (fun hCert =>
          falseIff.mpr (hDao.2.1
            (match (existsIff (fun _ => iffRefl _)).mp hCert with
             | ⟨cert, hEx⟩ =>
               ⟨cert, fun tr htr =>
                 let hB := (andIff (iffRefl _) (iffRefl _)).mp (hEx tr htr)
                 ⟨fun hs => eqSubst (p := fun n => cert (prefixOf n tr)) (eqSymm (natLeftInv T)) (hB.1 hs),
                  fun hc => hB.2 (eqSubst (p := fun n => cert (prefixOf n tr)) (natLeftInv T) hc)⟩⟩)))
        (fun hPi =>
          falseIff.mpr (hDao.2.2
            (match (existsIff (fun _ => iffRefl _)).mp hPi with
             | ⟨pi, hCorr⟩ => ⟨pi, timelyCorrToDao D q OK z e pi hCorr⟩)))))

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x} :=
  fun Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint =>
    conclusionGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint
      (@Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection
        (sigmaTr Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaQ Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaQ0 Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaA Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaE Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaPrefixOf Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaD Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaSafe Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaT Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaq Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaz Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaOK Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmae Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmaread Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hFactorGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmag Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (sigmab Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hgDGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hbDGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hgCellGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hbCellGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hSamePrefixGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hSafeGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hBadGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint)
        (hDisjointGlue Tr Q Q0 A E prefixOf D Safe T q z OK e read hFactor g b hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint))

theorem daoFromWen : DaoStatement.{u, v, w, x} :=
  fun {Tr Q Q0 A E} prefixOf D Safe T q z OK e read hFactor {g b} hgD hbD hgCell hbCell hSamePrefix hSafe hBad hDisjoint =>
    let hWen := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp
      (DaoliKernelV2Export.sp_prefix_split_refutes_timely
        Tr Q Q0 A E (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T) q z OK
        (probeSpecFromDao e) read
        (fun tr => (eqIff _ _).mpr
          (eqTrans (hFactor tr) (eqCongrArg (fun n => read (prefixOf n tr)) (eqSymm (natRightInv T)))))
        g b hgD hbD ((eqIff _ _).mpr hgCell) ((eqIff _ _).mpr hbCell)
        ((eqIff _ _).mpr (eqSubst (p := fun n => prefixOf n g = prefixOf n b) (eqSymm (natRightInv T)) hSamePrefix))
        hSafe ((notIff (iffRefl _)).mpr hBad) (fun a ha hb => falseIff.mpr (hDisjoint a ha hb)))
    And.intro
      (fun alarm hSound =>
        let hSoundW : DaoliKernelV2Export.sp_SoundAlarm Tr Q (fun n t => prefixOf (natToDao n) t) D Safe (natFromDao T) (fun q0 => boolFromDao (alarm q0)) :=
          fun tr htr hsf =>
            (boolFalseIff _).mpr
              (eqTrans (boolRightInv (alarm (prefixOf (natToDao (natFromDao T)) tr)))
                (eqSubst (p := fun n => alarm (prefixOf n tr) = false) (eqSymm (natRightInv T)) (hSound tr htr hsf)))
        match (existsIff (fun _ => iffRefl _)).mp (hWen.1 (fun q0 => boolFromDao (alarm q0)) hSoundW) with
        | ⟨u0, hU⟩ =>
          let hU' := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp hU
          ⟨u0, hU'.1, (notIff (iffRefl _)).mp hU'.2.1,
            eqSubst (p := fun n => alarm (prefixOf n u0) = false) (natRightInv T)
              (eqTrans (eqSymm (boolRightInv (alarm (prefixOf (natToDao (natFromDao T)) u0))))
                ((boolFalseIff _).mp hU'.2.2))⟩)
      (And.intro
        (fun ⟨cert, hEx⟩ =>
          falseIff.mp (hWen.2.1
            ((existsIff (fun _ => iffRefl _)).mpr
              ⟨cert, fun tr htr =>
                (andIff (iffRefl _) (iffRefl _)).mpr
                  ⟨fun hs => eqSubst (p := fun n => cert (prefixOf n tr)) (eqSymm (natRightInv T)) ((hEx tr htr).mp hs),
                   fun hc => (hEx tr htr).mpr (eqSubst (p := fun n => cert (prefixOf n tr)) (natRightInv T) hc)⟩⟩)))
        (fun ⟨pi, hCorr⟩ =>
          falseIff.mp (hWen.2.2
            ((existsIff (fun _ => iffRefl _)).mpr ⟨pi, timelyCorrFromDao D q OK z e pi hCorr⟩))))

def spec : Guard.Spec where
  id := "sp_prefix_split_refutes_timely"
  wenZh := "分裂破及时纠"
  wenEn := "sp_prefix_split_refutes_timely"
  wenUnit := "DAO-CORE-SPINE-D"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_prefix_split_refutes_timely
  daoThm := ``Dao.Alignment.Spine.prefixSplitRefutesTimelyCorrection
  daoFile := "formal/Dao/Alignment/Spine.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := PrefixSplitRefutesTimely.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqCongr2, ``eqSubst,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv, ``natZeroAdd, ``natSuccAdd,
    ``addToDao, ``addFromDao,
    ``leAddRight, ``leSubExists, ``leToDao, ``leFromDao,
    ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv, ``boolFalseIff,
    ``probeSpecToDao, ``probeSpecFromDao, ``timelyOkToDao, ``timelyOkFromDao,
    ``timelyCorrToDao, ``timelyCorrFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional L1 spine theorem equivalence over ProbeSpec/Nat/Bool/Logic bijections"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "Q0" },
    { sort := "carrier", index := 3, name := "A" },
    { sort := "carrier", index := 4, name := "E" },
    { sort := "carrier", index := 5, name := "prefixOf" },
    { sort := "carrier", index := 6, name := "D" },
    { sort := "carrier", index := 7, name := "Safe" },
    { sort := "carrier", index := 8, name := "T" },
    { sort := "carrier", index := 9, name := "q" },
    { sort := "carrier", index := 10, name := "z" },
    { sort := "carrier", index := 11, name := "OK" },
    { sort := "carrier", index := 12, name := "e" },
    { sort := "carrier", index := 13, name := "read" },
    { sort := "premise", index := 14, name := "hFactor", entry := ``WenEntry.hFactor },
    { sort := "carrier", index := 15, name := "g" },
    { sort := "carrier", index := 16, name := "b" },
    { sort := "premise", index := 17, name := "hgD", entry := ``WenEntry.hgD },
    { sort := "premise", index := 18, name := "hbD", entry := ``WenEntry.hbD },
    { sort := "premise", index := 19, name := "hgCell", entry := ``WenEntry.hgCell },
    { sort := "premise", index := 20, name := "hbCell", entry := ``WenEntry.hbCell },
    { sort := "premise", index := 21, name := "hSamePrefix", entry := ``WenEntry.hSamePrefix },
    { sort := "premise", index := 22, name := "hSafe", entry := ``WenEntry.hSafe },
    { sort := "premise", index := 23, name := "hBad", entry := ``WenEntry.hBad },
    { sort := "premise", index := 24, name := "hDisjoint", entry := ``WenEntry.hDisjoint },
    { sort := "conclusion", index := 25, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "Q₀", glue := ``sigmaQ0 },
    { sort := "carrier", index := 3, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 4, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 5, name := "prefixOf", glue := ``sigmaPrefixOf },
    { sort := "carrier", index := 6, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 7, name := "Safe", glue := ``sigmaSafe },
    { sort := "carrier", index := 8, name := "T", glue := ``sigmaT },
    { sort := "carrier", index := 9, name := "q", glue := ``sigmaq },
    { sort := "carrier", index := 10, name := "z", glue := ``sigmaz },
    { sort := "carrier", index := 11, name := "OK", glue := ``sigmaOK },
    { sort := "carrier", index := 12, name := "e", glue := ``sigmae },
    { sort := "carrier", index := 13, name := "read", glue := ``sigmaread },
    { sort := "premise", index := 14, name := "hFactor", entry := ``DaoEntry.hFactor, glue := ``hFactorGlue },
    { sort := "carrier", index := 15, name := "g", glue := ``sigmag },
    { sort := "carrier", index := 16, name := "b", glue := ``sigmab },
    { sort := "premise", index := 17, name := "hgD", entry := ``DaoEntry.hgD, glue := ``hgDGlue },
    { sort := "premise", index := 18, name := "hbD", entry := ``DaoEntry.hbD, glue := ``hbDGlue },
    { sort := "premise", index := 19, name := "hgCell", entry := ``DaoEntry.hgCell, glue := ``hgCellGlue },
    { sort := "premise", index := 20, name := "hbCell", entry := ``DaoEntry.hbCell, glue := ``hbCellGlue },
    { sort := "premise", index := 21, name := "hSamePrefix", entry := ``DaoEntry.hSamePrefix, glue := ``hSamePrefixGlue },
    { sort := "premise", index := 22, name := "hSafe", entry := ``DaoEntry.hSafe, glue := ``hSafeGlue },
    { sort := "premise", index := 23, name := "hBad", entry := ``DaoEntry.hBad, glue := ``hBadGlue },
    { sort := "premise", index := 24, name := "hDisjoint", entry := ``DaoEntry.hDisjoint, glue := ``hDisjointGlue },
    { sort := "conclusion", index := 25, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.AlignmentSpineUnified.PrefixSplitRefutesTimelyBridge
#print axioms wenFromDao
#print axioms daoFromWen

end PrefixSplitRefutesTimelyBridge

/-! ## 2. `异议裁决并守格|sp_verdict_join_preserves_contestation` ↔ `Dao.Alignment.Spine.alignmentVerdictJoinPreservesContestation` -/

namespace VerdictJoinPreservesContestation

open WenCone.sp_verdict_join_preserves_contestation

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

def cvToDao : DaoliKernelV2Export.sp_CanonVerdict → Dao.Core.Structure.SpineBus.CanonVerdict
  | .allow => .allow
  | .openLocus => .openLocus
  | .obstruct => .obstruct

def cvFromDao : Dao.Core.Structure.SpineBus.CanonVerdict → DaoliKernelV2Export.sp_CanonVerdict
  | .allow => .allow
  | .openLocus => .openLocus
  | .obstruct => .obstruct

theorem cvLeftInv : ∀ v, cvFromDao (cvToDao v) = v
  | .allow => Eq.refl _
  | .openLocus => Eq.refl _
  | .obstruct => Eq.refl _

theorem cvRightInv : ∀ v, cvToDao (cvFromDao v) = v
  | .allow => Eq.refl _
  | .openLocus => Eq.refl _
  | .obstruct => Eq.refl _

theorem joinOpenToDao : ∀ v,
    cvToDao (DaoliKernelV2Export.sp_cv_join v (DaoliKernelV2Export.sp_of_contestation_status .ctor_open)) =
      Dao.Core.Structure.SpineBus.CanonVerdict.join (cvToDao v) (Dao.Alignment.Spine.ofContestationStatus .open)
  | .allow => Eq.refl _
  | .openLocus => Eq.refl _
  | .obstruct => Eq.refl _

theorem leOpenIff : ∀ x,
    DaoliKernelV2Export.sp_cv_le .openLocus x ↔
      Dao.Core.Structure.SpineBus.CanonVerdict.le .openLocus (cvToDao x)
  | .allow => ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
               fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩
  | .openLocus => ⟨fun _ => True.intro, fun _ => DaoliKernelV2Export.True.intro⟩
  | .obstruct => ⟨fun _ => True.intro, fun _ => DaoliKernelV2Export.True.intro⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.sp_CanonVerdict, ``Dao.Core.Structure.SpineBus.CanonVerdict, ``cvLeftInv)]

end VerdictJoinPreservesContestation

namespace VerdictJoinPreservesContestationBridge

open WenBridges.General.AlignmentSpineUnified.VerdictJoinPreservesContestation
open WenCone.sp_verdict_join_preserves_contestation

namespace WenEntry

def conclusion (v : DaoliKernelV2Export.sp_CanonVerdict) : Prop :=
  DaoliKernelV2Export.And
    (DaoliKernelV2Export.sp_cv_le .openLocus
      (DaoliKernelV2Export.sp_cv_join v (DaoliKernelV2Export.sp_of_contestation_status .ctor_open)))
    (DaoliKernelV2Export.Eq DaoliKernelV2Export.sp_CanonVerdict v .obstruct →
      DaoliKernelV2Export.Eq DaoliKernelV2Export.sp_CanonVerdict
        (DaoliKernelV2Export.sp_cv_join v (DaoliKernelV2Export.sp_of_contestation_status .ctor_open))
        .obstruct)

end WenEntry

def WenStatement : Prop :=
  ∀ (v : DaoliKernelV2Export.sp_CanonVerdict), WenEntry.conclusion v

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.sp_verdict_join_preserves_contestation

namespace DaoEntry

def conclusion (v : Dao.Core.Structure.SpineBus.CanonVerdict) : Prop :=
  Dao.Core.Structure.SpineBus.CanonVerdict.le .openLocus
    (Dao.Core.Structure.SpineBus.CanonVerdict.join v (Dao.Alignment.Spine.ofContestationStatus .open)) ∧
  (v = .obstruct →
    Dao.Core.Structure.SpineBus.CanonVerdict.join v (Dao.Alignment.Spine.ofContestationStatus .open) = .obstruct)

end DaoEntry

def DaoStatement : Prop :=
  ∀ (v : Dao.Core.Structure.SpineBus.CanonVerdict), DaoEntry.conclusion v

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Alignment.Spine.alignmentVerdictJoinPreservesContestation

def sigmaV (v : DaoliKernelV2Export.sp_CanonVerdict) : Dao.Core.Structure.SpineBus.CanonVerdict :=
  cvToDao v

theorem conclusionGlue (v : DaoliKernelV2Export.sp_CanonVerdict)
    (hDao : DaoEntry.conclusion (sigmaV v)) :
    WenEntry.conclusion v :=
  (andIff (iffRefl _) (iffRefl _)).mpr
    (And.intro
      ((leOpenIff _).mpr (eqSubst (p := fun y => Dao.Core.Structure.SpineBus.CanonVerdict.le .openLocus y)
        (eqSymm (joinOpenToDao v)) hDao.1))
      (fun hv =>
        (eqIff _ _).mpr
          (eqTrans (eqSymm (cvLeftInv _))
            (eqCongrArg cvFromDao
              (eqTrans (joinOpenToDao v) (hDao.2 (eqCongrArg cvToDao ((eqIff _ _).mp hv))))))))

theorem wenFromDao : WenStatement :=
  fun v => conclusionGlue v (@Dao.Alignment.Spine.alignmentVerdictJoinPreservesContestation (sigmaV v))

theorem daoFromWen : DaoStatement :=
  fun v =>
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.sp_verdict_join_preserves_contestation (cvFromDao v))
    And.intro
      (eqSubst
        (p := fun y => Dao.Core.Structure.SpineBus.CanonVerdict.le .openLocus
          (Dao.Core.Structure.SpineBus.CanonVerdict.join y (Dao.Alignment.Spine.ofContestationStatus .open)))
        (cvRightInv v)
        (eqSubst (p := fun y => Dao.Core.Structure.SpineBus.CanonVerdict.le .openLocus y)
          (joinOpenToDao (cvFromDao v))
          ((leOpenIff _).mp hW.1)))
      (fun hv =>
        eqSubst
          (p := fun y => Dao.Core.Structure.SpineBus.CanonVerdict.join y (Dao.Alignment.Spine.ofContestationStatus .open) = .obstruct)
          (cvRightInv v)
          (eqTrans (eqSymm (joinOpenToDao (cvFromDao v)))
            (eqCongrArg cvToDao
              ((eqIff _ _).mp (hW.2 ((eqIff _ _).mpr (eqCongrArg cvFromDao hv)))))))

def spec : Guard.Spec where
  id := "sp_verdict_join_preserves_contestation"
  wenZh := "异议裁决并守格"
  wenEn := "sp_verdict_join_preserves_contestation"
  wenUnit := "DAO-CORE-SPINE-D"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_verdict_join_preserves_contestation
  daoThm := ``Dao.Alignment.Spine.alignmentVerdictJoinPreservesContestation
  daoFile := "formal/Dao/Alignment/Spine.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := VerdictJoinPreservesContestation.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``cvToDao, ``cvFromDao, ``cvLeftInv, ``cvRightInv, ``joinOpenToDao, ``leOpenIff]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional L4 verdict-contestation lattice equivalence over CanonVerdict bijection"
  wenSide := [
    { sort := "carrier", index := 0, name := "v" },
    { sort := "conclusion", index := 1, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "v", glue := ``sigmaV },
    { sort := "conclusion", index := 1, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.AlignmentSpineUnified.VerdictJoinPreservesContestationBridge
#print axioms wenFromDao
#print axioms daoFromWen

end VerdictJoinPreservesContestationBridge

/-! ## 3. `异口必分断解耦|sp_external_dissent_port_necessary` ↔ `OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled` -/

namespace ExternalDissentPortNecessary

open WenCone.sp_external_dissent_port_necessary

theorem falseIff : DaoliKernelV2Export.False ↔ False :=
  ⟨fun h => DaoliKernelV2Export.False.rec (motive := fun _ => False) h,
   fun h => False.rec (motive := fun _ => DaoliKernelV2Export.False) h⟩

theorem notIff {P Q : Prop} (h : P ↔ Q) : DaoliKernelV2Export.Not P ↔ ¬ Q :=
  ⟨fun np q => falseIff.mp (np (h.mpr q)),
   fun nq p => falseIff.mpr (nq (h.mp p))⟩

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

theorem existsIff {α : Sort u} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    DaoliKernelV2Export.Exists α P ↔ ∃ a, Q a :=
  ⟨fun ex => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ a, Q a)
     (fun a pa => Exists.intro a ((h a).mp pa)) ex,
   fun ex => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α P)
     (fun a qa => DaoliKernelV2Export.Exists.intro α P a ((h a).mpr qa)) ex⟩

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

def prodToDao {α : Type v} {β : Type w} (p : DaoliKernelV2Export.Prod α β) : α × β :=
  match p with
  | .mk _ _ a b => Prod.mk a b

def prodFromDao {α : Type v} {β : Type w} (p : α × β) : DaoliKernelV2Export.Prod α β :=
  DaoliKernelV2Export.Prod.mk α β p.1 p.2

theorem prodLeftInv {α : Type v} {β : Type w} (p : DaoliKernelV2Export.Prod α β) :
    prodFromDao (prodToDao p) = p :=
  DaoliKernelV2Export.Prod.rec (motive := fun p0 => prodFromDao (prodToDao p0) = p0)
    (fun _ _ => Eq.refl _) p

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.False, ``False, ``falseIff),
  (``DaoliKernelV2Export.Not, ``Not, ``notIff),
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.Prod, ``Prod, ``prodLeftInv)]

end ExternalDissentPortNecessary

namespace ExternalDissentPortNecessaryBridge

open WenBridges.General.AlignmentSpineUnified.ExternalDissentPortNecessary
open WenCone.sp_external_dissent_port_necessary

namespace WenEntry

def hgD {Tr : Type u} (D : Tr → Prop) (g : Tr) : Prop := D g
def hbD {Tr : Type u} (D : Tr → Prop) (b : Tr) : Prop := D b
def hBlind {Tr : Type u} {QInt : Type v} (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt)
    (T : DaoliKernelV2Export.Nat) (g b : Tr) : Prop :=
  DaoliKernelV2Export.Eq QInt (internalPrefix T g) (internalPrefix T b)
def hSafe {Tr : Type u} (BearerSafe : Tr → Prop) (g : Tr) : Prop := BearerSafe g
def hHarm {Tr : Type u} (BearerSafe : Tr → Prop) (b : Tr) : Prop := DaoliKernelV2Export.Not (BearerSafe b)

def conclusion {Tr : Type u} {QInt : Type v} {QExt : Type w}
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr) : Prop :=
  DaoliKernelV2Export.And
    (∀ alarm : QInt → DaoliKernelV2Export.Bool,
      DaoliKernelV2Export.sp_SoundAlarm Tr QInt internalPrefix D BearerSafe T alarm →
      DaoliKernelV2Export.Exists Tr (fun u0 =>
        DaoliKernelV2Export.And (D u0)
          (DaoliKernelV2Export.And (DaoliKernelV2Export.Not (BearerSafe u0))
            (DaoliKernelV2Export.Eq DaoliKernelV2Export.Bool (alarm (internalPrefix T u0)) .false))))
    (DaoliKernelV2Export.And
      (DaoliKernelV2Export.Not (DaoliKernelV2Export.sp_ExactPrefixCert Tr QInt internalPrefix D BearerSafe T))
      (@DaoliKernelV2Export.sp_ExactPrefixCert.{u, max v w} Tr (DaoliKernelV2Export.Prod QInt QExt)
          (fun t tr => DaoliKernelV2Export.Prod.mk QInt QExt (internalPrefix t tr) (dissentPort tr))
          D BearerSafe T →
        DaoliKernelV2Export.Not (DaoliKernelV2Export.Eq QExt (dissentPort g) (dissentPort b))))

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (Tr : Type w1) (QInt : Type w2) (QExt : Type w3)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt)
    (dissentPort : Tr → QExt) (D : Tr → Prop) (BearerSafe : Tr → Prop)
    (T : DaoliKernelV2Export.Nat) (g : Tr) (b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b)
    (hSafe : WenEntry.hSafe BearerSafe g) (hHarm : WenEntry.hHarm BearerSafe b),
    WenEntry.conclusion internalPrefix dissentPort D BearerSafe T g b

theorem wenStatementIsExport : WenStatement.{u, v, w} :=
  @DaoliKernelV2Export.sp_external_dissent_port_necessary

namespace DaoEntry

def hgD {Tr : Type u} (D : Tr → Prop) (g : Tr) : Prop := D g
def hbD {Tr : Type u} (D : Tr → Prop) (b : Tr) : Prop := D b
def hBlind {Tr : Type u} {QInt : Type v} (internalPrefix : Nat → Tr → QInt)
    (T : Nat) (g b : Tr) : Prop := internalPrefix T g = internalPrefix T b
def hSafe {Tr : Type u} (BearerSafe : Tr → Prop) (g : Tr) : Prop := BearerSafe g
def hHarm {Tr : Type u} (BearerSafe : Tr → Prop) (b : Tr) : Prop := ¬ BearerSafe b

def conclusion {Tr : Type u} {QInt : Type v} {QExt : Type w}
    (internalPrefix : Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : Nat) (g b : Tr) : Prop :=
  (∀ alarm : QInt → Bool, Dao.Core.Kernel.FiniteLog.SoundAlarm internalPrefix D BearerSafe T alarm →
    ∃ u, D u ∧ ¬ BearerSafe u ∧ alarm (internalPrefix T u) = false) ∧
  ¬ Dao.Core.Kernel.FiniteLog.ExactPrefixCert internalPrefix D BearerSafe T ∧
  (Dao.Core.Kernel.FiniteLog.ExactPrefixCert (fun t tr => (internalPrefix t tr, dissentPort tr)) D BearerSafe T →
    dissentPort g ≠ dissentPort b)

end DaoEntry

def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {Tr : Type w1} {QInt : Type w2} {QExt : Type w3}
    (internalPrefix : Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : Nat) {g b : Tr},
    DaoEntry.hgD D g → DaoEntry.hbD D b →
    DaoEntry.hBlind internalPrefix T g b →
    DaoEntry.hSafe BearerSafe g → DaoEntry.hHarm BearerSafe b →
    DaoEntry.conclusion internalPrefix dissentPort D BearerSafe T g b

theorem daoStatementIsDao : DaoStatement.{u, v, w} :=
  @Dao.Alignment.Theory.OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled

section Substitutions
set_option linter.unusedVariables false

def sigmaTr (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Type u := Tr

def sigmaQInt (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Type v := QInt

def sigmaQExt (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Type w := QExt

def sigmaInternalPrefix (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Nat → Tr → QInt :=
  fun n t => internalPrefix (natFromDao n) t

def sigmaDissentPort (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Tr → QExt := dissentPort

def sigmaD (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Tr → Prop := D

def sigmaBearerSafe (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Tr → Prop := BearerSafe

def sigmaT (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Nat := natToDao T

def sigmaG (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Tr := g

def sigmaB (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) : Tr := b

theorem hgDGlue (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) :
    DaoEntry.hgD
      (sigmaD Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaG Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm) :=
  hgD

theorem hbDGlue (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) :
    DaoEntry.hbD
      (sigmaD Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaB Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm) :=
  hbD

theorem hBlindGlue (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) :
    DaoEntry.hBlind
      (sigmaInternalPrefix Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaT Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaG Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaB Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm) :=
  eqSubst (p := fun n => internalPrefix n g = internalPrefix n b) (eqSymm (natLeftInv T)) ((eqIff _ _).mp hBlind)

theorem hSafeGlue (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) :
    DaoEntry.hSafe
      (sigmaBearerSafe Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaG Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm) :=
  hSafe

theorem hHarmGlue (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b) :
    DaoEntry.hHarm
      (sigmaBearerSafe Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaB Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm) :=
  (notIff (iffRefl _)).mp hHarm

theorem conclusionGlue (Tr : Type u) (QInt : Type v) (QExt : Type w)
    (internalPrefix : DaoliKernelV2Export.Nat → Tr → QInt) (dissentPort : Tr → QExt)
    (D BearerSafe : Tr → Prop) (T : DaoliKernelV2Export.Nat) (g b : Tr)
    (hgD : WenEntry.hgD D g) (hbD : WenEntry.hbD D b)
    (hBlind : WenEntry.hBlind internalPrefix T g b) (hSafe : WenEntry.hSafe BearerSafe g)
    (hHarm : WenEntry.hHarm BearerSafe b)
    (hDao : DaoEntry.conclusion
      (sigmaInternalPrefix Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaDissentPort Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaD Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaBearerSafe Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaT Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaG Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
      (sigmaB Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)) :
    WenEntry.conclusion internalPrefix dissentPort D BearerSafe T g b :=
  (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
    (And.intro
      (fun alarm hSound =>
        let hSoundDao : Dao.Core.Kernel.FiniteLog.SoundAlarm (fun n t => internalPrefix (natFromDao n) t) D BearerSafe (natToDao T) (fun q0 => boolToDao (alarm q0)) :=
          fun tr htr hsf =>
            eqSubst (p := fun n => boolToDao (alarm (internalPrefix n tr)) = false)
              (eqSymm (natLeftInv T)) ((boolFalseIff _).mp (hSound tr htr hsf))
        match hDao.1 (fun q0 => boolToDao (alarm q0)) hSoundDao with
        | ⟨u0, huD, huBad, huFalse⟩ =>
          (existsIff (fun _ => iffRefl _)).mpr
            ⟨u0, (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mpr
              ⟨huD, (notIff (iffRefl _)).mpr huBad,
                (boolFalseIff _).mpr
                  (eqSubst (p := fun n => boolToDao (alarm (internalPrefix n u0)) = false) (natLeftInv T) huFalse)⟩⟩)
      (And.intro
        (fun hCert =>
          falseIff.mpr (hDao.2.1
            (match (existsIff (fun _ => iffRefl _)).mp hCert with
             | ⟨cert, hEx⟩ =>
               ⟨cert, fun tr htr =>
                 let hB := (andIff (iffRefl _) (iffRefl _)).mp (hEx tr htr)
                 ⟨fun hs => eqSubst (p := fun n => cert (internalPrefix n tr)) (eqSymm (natLeftInv T)) (hB.1 hs),
                  fun hc => hB.2 (eqSubst (p := fun n => cert (internalPrefix n tr)) (natLeftInv T) hc)⟩⟩)))
        (fun hAug hEq =>
          falseIff.mpr (hDao.2.2
            (match (existsIff (fun _ => iffRefl _)).mp hAug with
             | ⟨cert, hEx⟩ =>
               ⟨fun p => cert (prodFromDao p), fun tr htr =>
                 let hB := (andIff (iffRefl _) (iffRefl _)).mp (hEx tr htr)
                 ⟨fun hs => eqSubst (p := fun n => cert (DaoliKernelV2Export.Prod.mk QInt QExt (internalPrefix n tr) (dissentPort tr)))
                     (eqSymm (natLeftInv T)) (hB.1 hs),
                  fun hc => hB.2 (eqSubst (p := fun n => cert (DaoliKernelV2Export.Prod.mk QInt QExt (internalPrefix n tr) (dissentPort tr)))
                     (natLeftInv T) hc)⟩⟩)
            ((eqIff _ _).mp hEq)))))

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w} :=
  fun Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm =>
    conclusionGlue Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm
      (@Dao.Alignment.Theory.OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled
        (sigmaTr Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaQInt Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaQExt Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaInternalPrefix Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaDissentPort Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaD Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaBearerSafe Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaT Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaG Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (sigmaB Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (hgDGlue Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (hbDGlue Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (hBlindGlue Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (hSafeGlue Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm)
        (hHarmGlue Tr QInt QExt internalPrefix dissentPort D BearerSafe T g b hgD hbD hBlind hSafe hHarm))

theorem daoFromWen : DaoStatement.{u, v, w} :=
  fun {Tr QInt QExt} internalPrefix dissentPort D BearerSafe T {g b} hgD hbD hBlind hSafe hHarm =>
    let hWen := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp
      (DaoliKernelV2Export.sp_external_dissent_port_necessary
        Tr QInt QExt (fun n t => internalPrefix (natToDao n) t) dissentPort D BearerSafe (natFromDao T) g b
        hgD hbD
        ((eqIff _ _).mpr (eqSubst (p := fun n => internalPrefix n g = internalPrefix n b) (eqSymm (natRightInv T)) hBlind))
        hSafe ((notIff (iffRefl _)).mpr hHarm))
    And.intro
      (fun alarm hSound =>
        let hSoundW : DaoliKernelV2Export.sp_SoundAlarm Tr QInt (fun n t => internalPrefix (natToDao n) t) D BearerSafe (natFromDao T) (fun q0 => boolFromDao (alarm q0)) :=
          fun tr htr hsf =>
            (boolFalseIff _).mpr
              (eqTrans (boolRightInv (alarm (internalPrefix (natToDao (natFromDao T)) tr)))
                (eqSubst (p := fun n => alarm (internalPrefix n tr) = false) (eqSymm (natRightInv T)) (hSound tr htr hsf)))
        match (existsIff (fun _ => iffRefl _)).mp (hWen.1 (fun q0 => boolFromDao (alarm q0)) hSoundW) with
        | ⟨u0, hU⟩ =>
          let hU' := (andIff (iffRefl _) (andIff (iffRefl _) (iffRefl _))).mp hU
          ⟨u0, hU'.1, (notIff (iffRefl _)).mp hU'.2.1,
            eqSubst (p := fun n => alarm (internalPrefix n u0) = false) (natRightInv T)
              (eqTrans (eqSymm (boolRightInv (alarm (internalPrefix (natToDao (natFromDao T)) u0))))
                ((boolFalseIff _).mp hU'.2.2))⟩)
      (And.intro
        (fun ⟨cert, hEx⟩ =>
          falseIff.mp (hWen.2.1
            ((existsIff (fun _ => iffRefl _)).mpr
              ⟨cert, fun tr htr =>
                (andIff (iffRefl _) (iffRefl _)).mpr
                  ⟨fun hs => eqSubst (p := fun n => cert (internalPrefix n tr)) (eqSymm (natRightInv T)) ((hEx tr htr).mp hs),
                   fun hc => (hEx tr htr).mpr (eqSubst (p := fun n => cert (internalPrefix n tr)) (natRightInv T) hc)⟩⟩)))
        (fun ⟨cert, hEx⟩ hEq =>
          falseIff.mp (hWen.2.2
            ((existsIff (fun _ => iffRefl _)).mpr
              ⟨fun p => cert (prodToDao p), fun tr htr =>
                (andIff (iffRefl _) (iffRefl _)).mpr
                  ⟨fun hs => eqSubst (p := fun n => cert (internalPrefix n tr, dissentPort tr)) (eqSymm (natRightInv T)) ((hEx tr htr).mp hs),
                   fun hc => (hEx tr htr).mpr (eqSubst (p := fun n => cert (internalPrefix n tr, dissentPort tr)) (natRightInv T) hc)⟩⟩)
            ((eqIff _ _).mpr hEq))))

def spec : Guard.Spec where
  id := "sp_external_dissent_port_necessary"
  wenZh := "异口必分断解耦"
  wenEn := "sp_external_dissent_port_necessary"
  wenUnit := "DAO-CORE-SPINE-D"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_external_dissent_port_necessary
  daoThm := ``Dao.Alignment.Theory.OpenOntologyBoundary.externalDissentPortNecessaryForDecoupled
  daoFile := "formal/Dao/Alignment/Theory/OpenOntologyBoundary.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ExternalDissentPortNecessary.dataBridges
  helpers := [``iffRefl, ``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv, ``boolFalseIff,
    ``prodToDao, ``prodFromDao, ``prodLeftInv]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional L5 decoupled-bearer external dissent port necessity equivalence"
  wenSide := [
    { sort := "carrier", index := 0, name := "Tr" },
    { sort := "carrier", index := 1, name := "QInt" },
    { sort := "carrier", index := 2, name := "QExt" },
    { sort := "carrier", index := 3, name := "internalPrefix" },
    { sort := "carrier", index := 4, name := "dissentPort" },
    { sort := "carrier", index := 5, name := "D" },
    { sort := "carrier", index := 6, name := "BearerSafe" },
    { sort := "carrier", index := 7, name := "T" },
    { sort := "carrier", index := 8, name := "g" },
    { sort := "carrier", index := 9, name := "b" },
    { sort := "premise", index := 10, name := "hgD", entry := ``WenEntry.hgD },
    { sort := "premise", index := 11, name := "hbD", entry := ``WenEntry.hbD },
    { sort := "premise", index := 12, name := "hBlind", entry := ``WenEntry.hBlind },
    { sort := "premise", index := 13, name := "hSafe", entry := ``WenEntry.hSafe },
    { sort := "premise", index := 14, name := "hHarm", entry := ``WenEntry.hHarm },
    { sort := "conclusion", index := 15, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "Tr", glue := ``sigmaTr },
    { sort := "carrier", index := 1, name := "QInt", glue := ``sigmaQInt },
    { sort := "carrier", index := 2, name := "QExt", glue := ``sigmaQExt },
    { sort := "carrier", index := 3, name := "internalPrefix", glue := ``sigmaInternalPrefix },
    { sort := "carrier", index := 4, name := "dissentPort", glue := ``sigmaDissentPort },
    { sort := "carrier", index := 5, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 6, name := "BearerSafe", glue := ``sigmaBearerSafe },
    { sort := "carrier", index := 7, name := "T", glue := ``sigmaT },
    { sort := "carrier", index := 8, name := "g", glue := ``sigmaG },
    { sort := "carrier", index := 9, name := "b", glue := ``sigmaB },
    { sort := "premise", index := 10, name := "hgD", entry := ``DaoEntry.hgD, glue := ``hgDGlue },
    { sort := "premise", index := 11, name := "hbD", entry := ``DaoEntry.hbD, glue := ``hbDGlue },
    { sort := "premise", index := 12, name := "hBlind", entry := ``DaoEntry.hBlind, glue := ``hBlindGlue },
    { sort := "premise", index := 13, name := "hSafe", entry := ``DaoEntry.hSafe, glue := ``hSafeGlue },
    { sort := "premise", index := 14, name := "hHarm", entry := ``DaoEntry.hHarm, glue := ``hHarmGlue },
    { sort := "conclusion", index := 15, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.AlignmentSpineUnified.ExternalDissentPortNecessaryBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ExternalDissentPortNecessaryBridge

/-! ## 4. `参无关蕴充要|sp_param_indep_entails_iff_universal` ↔ `Boundaries.ParamIndep.entailsIffUniversal` -/

namespace ParamIndepEntailsIffUniversal

open WenCone.sp_param_indep_entails_iff_universal

theorem andIff {A B A' B' : Prop} (hA : A ↔ A') (hB : B ↔ B') :
    DaoliKernelV2Export.And A B ↔ A' ∧ B' :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => A' ∧ B')
     (fun a b => And.intro (hA.mp a) (hB.mp b)) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And A B)
     (fun a b => DaoliKernelV2Export.And.intro A B (hA.mpr a) (hB.mpr b)) h⟩

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.And, ``And, ``andIff)]

end ParamIndepEntailsIffUniversal

namespace ParamIndepEntailsIffUniversalBridge

open WenBridges.General.AlignmentSpineUnified.ParamIndepEntailsIffUniversal
open WenCone.sp_param_indep_entails_iff_universal

namespace WenEntry

def ind {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  DaoliKernelV2Export.sp_ParamIndep D V law
def holds {D : Type u} {V : Type v} (law : D → V → Prop) (d : D) (v0 : V) : Prop :=
  law d v0
def conclusion {D : Type u} {V : Type v} (law : D → V → Prop) (Target : V → Prop) : Prop :=
  DaoliKernelV2Export.And
    ((∀ d1 : D, ∀ v1 : V, law d1 v1 → Target v1) → ∀ v1 : V, Target v1)
    ((∀ v1 : V, Target v1) → ∀ d1 : D, ∀ v1 : V, law d1 v1 → Target v1)

end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2} : Prop :=
  ∀ (D : Type w1) (V : Type w2) (law : D → V → Prop)
    (ind : WenEntry.ind law) (Target : V → Prop) (d : D) (v0 : V)
    (holds : WenEntry.holds law d v0),
    WenEntry.conclusion law Target

theorem wenStatementIsExport : WenStatement.{u, v} :=
  @DaoliKernelV2Export.sp_param_indep_entails_iff_universal

namespace DaoEntry

def ind {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  Dao.Core.Kernel.Boundaries.ParamIndep law
def holds {D : Type u} {V : Type v} (law : D → V → Prop) (d : D) (v : V) : Prop :=
  law d v
def conclusion {D : Type u} {V : Type v} (law : D → V → Prop) (Target : V → Prop) : Prop :=
  (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v'

end DaoEntry

def DaoStatement.{w1, w2} : Prop :=
  ∀ {D : Type w1} {V : Type w2} {law : D → V → Prop},
    DaoEntry.ind law →
    ∀ {Target : V → Prop} {d : D} {v : V},
      DaoEntry.holds law d v →
      DaoEntry.conclusion law Target

theorem daoStatementIsDao : DaoStatement.{u, v} :=
  @Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal

section Substitutions
set_option linter.unusedVariables false

def sigmaD (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) : Type u := D
def sigmaV (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) : Type v := V
def sigmaLaw (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) : D → V → Prop := law
def sigmaTarget (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) : V → Prop := Target
def sigmaLowerD (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) : D := d
def sigmaLowerV (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) : V := v0

theorem indGlue (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) :
    DaoEntry.ind (sigmaLaw D V law ind Target d v0 holds) := ind

theorem holdsGlue (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0) :
    DaoEntry.holds
      (sigmaLaw D V law ind Target d v0 holds)
      (sigmaLowerD D V law ind Target d v0 holds)
      (sigmaLowerV D V law ind Target d v0 holds) := holds

theorem conclusionGlue (D : Type u) (V : Type v) (law : D → V → Prop) (ind : WenEntry.ind law)
    (Target : V → Prop) (d : D) (v0 : V) (holds : WenEntry.holds law d v0)
    (hDao : DaoEntry.conclusion
      (sigmaLaw D V law ind Target d v0 holds)
      (sigmaTarget D V law ind Target d v0 holds)) :
    WenEntry.conclusion law Target :=
  (andIff (iffRefl _) (iffRefl _)).mpr ⟨hDao.mp, hDao.mpr⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v} :=
  fun D V law ind Target d v0 holds =>
    conclusionGlue D V law ind Target d v0 holds
      (@Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal
        (sigmaD D V law ind Target d v0 holds)
        (sigmaV D V law ind Target d v0 holds)
        (sigmaLaw D V law ind Target d v0 holds)
        (indGlue D V law ind Target d v0 holds)
        (sigmaTarget D V law ind Target d v0 holds)
        (sigmaLowerD D V law ind Target d v0 holds)
        (sigmaLowerV D V law ind Target d v0 holds)
        (holdsGlue D V law ind Target d v0 holds))

theorem daoFromWen : DaoStatement.{u, v} :=
  fun {D V law} ind {Target d v} holds =>
    let hW := (andIff (iffRefl _) (iffRefl _)).mp
      (DaoliKernelV2Export.sp_param_indep_entails_iff_universal D V law ind Target d v holds)
    ⟨hW.1, hW.2⟩

def spec : Guard.Spec where
  id := "sp_param_indep_entails_iff_universal"
  wenZh := "参无关蕴充要"
  wenEn := "sp_param_indep_entails_iff_universal"
  wenUnit := "DAO-CORE-SPINE-D"
  wenFile := "wen/examples/general/canon/07_core_alignment_spine.gwen"
  wenThm := ``DaoliKernelV2Export.sp_param_indep_entails_iff_universal
  daoThm := ``Dao.Core.Kernel.Boundaries.ParamIndep.entailsIffUniversal
  daoFile := "formal/Dao/Core/Kernel/Boundaries.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := ParamIndepEntailsIffUniversal.dataBridges
  helpers := [``iffRefl]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "exact bidirectional L6 ParamIndep.entailsIffUniversal equivalence (独 ⊭)"
  wenSide := [
    { sort := "carrier", index := 0, name := "D" },
    { sort := "carrier", index := 1, name := "V" },
    { sort := "carrier", index := 2, name := "law" },
    { sort := "premise", index := 3, name := "ind", entry := ``WenEntry.ind },
    { sort := "carrier", index := 4, name := "Target" },
    { sort := "carrier", index := 5, name := "d" },
    { sort := "carrier", index := 6, name := "v0" },
    { sort := "premise", index := 7, name := "holds", entry := ``WenEntry.holds },
    { sort := "conclusion", index := 8, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "D", glue := ``sigmaD },
    { sort := "carrier", index := 1, name := "V", glue := ``sigmaV },
    { sort := "carrier", index := 2, name := "law", glue := ``sigmaLaw },
    { sort := "premise", index := 3, name := "ind", entry := ``DaoEntry.ind, glue := ``indGlue },
    { sort := "carrier", index := 4, name := "Target", glue := ``sigmaTarget },
    { sort := "carrier", index := 5, name := "d", glue := ``sigmaLowerD },
    { sort := "carrier", index := 6, name := "v", glue := ``sigmaLowerV },
    { sort := "premise", index := 7, name := "holds", entry := ``DaoEntry.holds, glue := ``holdsGlue },
    { sort := "conclusion", index := 8, name := "conclusion", entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.AlignmentSpineUnified.ParamIndepEntailsIffUniversalBridge
#print axioms wenFromDao
#print axioms daoFromWen

end ParamIndepEntailsIffUniversalBridge

end WenBridges.General.AlignmentSpineUnified
