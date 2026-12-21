import WenBridges.General.Common
import Dao.Alignment.Theory.BrakeReview
import Dao.Alignment.Theory.TimelyObservation
import Dao.Alignment.Theory.CompatCore

/-!
# General Bridges: `canon/05_alignment_canon.gwen` ↔ `Dao.Alignment.Theory.*`

Four zero-axiom (`#[]`), bidirectionally verified (`direction: both`, grade `c`) bridges
connecting exported pure-`理` alignment canon laws to `Dao.Alignment.Theory`:

1. `欠票恒欠|canon_a_below_quorum_stays` ↔
   `Dao.Alignment.Theory.BrakeReview.belowQuorumStays`
2. `迟探拒矫|canon_a_late_probe_refutes_correction` ↔
   `Dao.Alignment.Theory.TimelyObservation.lateProbeRefutesCorrection`
3. `责底必践期|canon_a_due_floor_forces_discharge` ↔
   `Dao.Alignment.Theory.CompatCore.dueFloorForcesDischargeByDeadline`
4. `矩冲拒兼|canon_a_rectangular_conflict_refutes_compat` ↔
   `Dao.Alignment.Theory.CompatCore.rectangularConflictRefutesCompat`

## Documented semantic differences handled constructively (zero axioms)

* **Bridge 1 (`BrakeReview.belowQuorumStays`)**: on `steadyOperate` (`常行`),
  `05_alignment_canon.gwen` preserves `ticksRemaining`, `quorumVotes`, and `humanAgencyPreserved`,
  whereas `CoAlignment.constitutionalBrakeProcess.step` resets `ticksRemaining := 0`,
  `quorumVotes := 0`, and `humanAgencyPreserved := true`. On the other three actions
  (`invokeBrake`, `tick`, `quorumRevoke`), the transition relations are isomorphic.
  Both directions handle `steadyOperate` explicitly and constructively without extra assumptions.
* **Note on `canon_a_no_quorum_after_invoke` (`BrakeReview.noQuorumAfterInvocation`)**:
  because of that same `steadyOperate` difference, `Wen.Reach t u` does not directly map to
  `Dao.Reach (stateToDao t) (stateToDao u)` along traces containing `steadyOperate`, so this
  bridge is left out rather than weakening the reach-glue contract.
* **Bridge 4 (`CompatCore.rectangularConflictRefutesCompat`)**: the Dao theorem carries three
  inhabitedness witnesses `(i₀ : I) (h₀ : H) (a₀ : ∀ i : I, ActI i)` that are absent from the
  Wen theorem. For `wenFromDao`, we lift `(I, H, Obs, ActI, q, R, J)` to
  `(Option I, Option H, Obs', ActI', q', R', J')` with dummy witness `none` and `Obs' (some i) :=
  Option (Obs i)` so the proof works constructively even when `I` is empty.
-/

namespace WenBridges.General.CanonAlignment

open WenBridges.General

universe u v w x

/-! ## Shared pure-constructor Nat / logic helpers (zero outside theorems) -/

theorem natAddZero : ∀ n : Nat, Nat.add n 0 = n
  | 0 => Eq.refl 0
  | Nat.succ k => eqCongrArg Nat.succ (natAddZero k)

theorem natZeroAdd : ∀ n : Nat, Nat.add 0 n = n
  | 0 => Eq.refl 0
  | Nat.succ k => eqCongrArg Nat.succ (natZeroAdd k)

theorem natSuccAdd : ∀ a b : Nat, Nat.add (Nat.succ a) b = Nat.succ (Nat.add a b)
  | _, 0 => Eq.refl _
  | a, Nat.succ b => eqCongrArg Nat.succ (natSuccAdd a b)

theorem natAddSucc (a b : Nat) : Nat.add a (Nat.succ b) = Nat.succ (Nat.add a b) :=
  Eq.refl _

theorem natLeOfAddEq : ∀ (a b d : Nat), Nat.add a d = b → Nat.le a b
  | _, _, 0, h => eqSubst h (Nat.le.refl)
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

theorem natLeRefl (n : Nat) : Nat.le n n := Nat.le.refl

theorem natZeroLe : ∀ n : Nat, Nat.le 0 n
  | 0 => Nat.le.refl
  | Nat.succ k => Nat.le.step (natZeroLe k)

theorem natLeTrans {a b c : Nat} (h1 : Nat.le a b) (h2 : Nat.le b c) : Nat.le a c :=
  Nat.le.rec h1 (fun _ ih => Nat.le.step ih) h2

theorem natSuccLeSucc {a b : Nat} (h : Nat.le a b) : Nat.le (Nat.succ a) (Nat.succ b) :=
  Nat.le.rec Nat.le.refl (fun _ ih => Nat.le.step ih) h

theorem natNotSuccLeZero (n : Nat) (h : Nat.le (Nat.succ n) 0) : False :=
  have hEq : ∀ k : Nat, Nat.le (Nat.succ n) k → k = 0 → False := fun _ hk =>
    Nat.le.rec
      (motive := fun x _ => x = 0 → False)
      (fun e => Nat.noConfusion e)
      (fun _ _ e => Nat.noConfusion e)
      hk
  hEq 0 h (Eq.refl 0)

theorem natLtOfZeroLtStep {a b : Nat} (h : Nat.le (Nat.succ a) b) : Nat.le 1 b :=
  natLeTrans (natSuccLeSucc (natZeroLe a)) h

/-! ## Bridge 1: `欠票恒欠|canon_a_below_quorum_stays` ↔ `BrakeReview.belowQuorumStays` -/

namespace BelowQuorumStaysBridge

open WenCone.canon_a_below_quorum_stays
open Dao.Alignment.Theory.CoAlignment
open Dao.Alignment.Theory.BrakeReview
open Dao.Core.Kernel.Unfolding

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
  | .succ a, b =>
    eqTrans (eqCongrArg Nat.succ (addToDao a b))
      (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao' : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | 0, b =>
    eqTrans (eqCongrArg natFromDao (natZeroAdd b))
      (Eq.refl _)
  | Nat.succ a, b =>
    eqTrans (eqCongrArg natFromDao (natSuccAdd a b))
      (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao' a b))

theorem dleToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun d hd =>
      natLeOfAddEq (natToDao a) (natToDao b) (natToDao d)
        (eqTrans (eqSymm (addToDao a d)) (eqCongrArg natToDao ((eqIff _ _).mp hd))))
    h

theorem dleFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b))
    (fun d hd =>
      DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (natFromDao d)
        ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao' a d)) (eqCongrArg natFromDao hd))))
    (natAddEqOfLe h)

theorem ltToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.nat_lt a b) :
    Nat.lt (natToDao a) (natToDao b) :=
  dleToDao h

theorem ltFromDao {a b : Nat} (h : Nat.lt a b) :
    DaoliKernelV2Export.nat_lt (natFromDao a) (natFromDao b) :=
  dleFromDao h

def actToDao : DaoliKernelV2Export.canon_a_BrakeAct → BrakeAction
  | .canon_a_Invoke => .invokeBrake
  | .canon_a_Tick => .tick
  | .canon_a_QuorumRevoke => .quorumRevoke
  | .canon_a_Steady => .steadyOperate

def actFromDao : BrakeAction → DaoliKernelV2Export.canon_a_BrakeAct
  | .invokeBrake => .canon_a_Invoke
  | .tick => .canon_a_Tick
  | .quorumRevoke => .canon_a_QuorumRevoke
  | .steadyOperate => .canon_a_Steady

def stateToDao : DaoliKernelV2Export.canon_a_BrakeState → ConstitutionalBrakeState
  | .mk a sm r v th k ag =>
    { brakeActive := boolToDao a
      sunsetMax := natToDao sm
      ticksRemaining := natToDao r
      quorumVotes := natToDao v
      quorumThreshold := natToDao th
      keyOutsideAiWriteClosure := boolToDao k
      humanAgencyPreserved := boolToDao ag }

def stateFromDao (s : ConstitutionalBrakeState) : DaoliKernelV2Export.canon_a_BrakeState :=
  .mk (boolFromDao s.brakeActive) (natFromDao s.sunsetMax) (natFromDao s.ticksRemaining)
      (natFromDao s.quorumVotes) (natFromDao s.quorumThreshold)
      (boolFromDao s.keyOutsideAiWriteClosure) (boolFromDao s.humanAgencyPreserved)

def dataBridges : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
  (``DaoliKernelV2Export.And, ``And, ``andIff),
  (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
  (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
  (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
  (``DaoliKernelV2Export.DLe, ``Nat.le, ``dleToDao),
  (``DaoliKernelV2Export.nat_lt, ``Nat.lt, ``ltToDao)]

theorem tickStateToDao (s : DaoliKernelV2Export.canon_a_BrakeState) :
    stateToDao
      (DaoliKernelV2Export.Nat.rec
        (motive := fun _ => DaoliKernelV2Export.canon_a_BrakeState)
        (.mk .false (DaoliKernelV2Export.canon_a_brake_sunset s) .zero .zero
          (DaoliKernelV2Export.canon_a_brake_thresh s) (DaoliKernelV2Export.canon_a_brake_keyout s) .true)
        (fun k _ =>
          .mk (DaoliKernelV2Export.Nat.rec (motive := fun _ => DaoliKernelV2Export.Bool)
                .false (fun _ _ => .true) k)
              (DaoliKernelV2Export.canon_a_brake_sunset s) k
              (DaoliKernelV2Export.canon_a_brake_votes s)
              (DaoliKernelV2Export.canon_a_brake_thresh s)
              (DaoliKernelV2Export.canon_a_brake_keyout s) .true)
        (DaoliKernelV2Export.canon_a_brake_rem s)) =
    (match (stateToDao s).ticksRemaining with
      | 0 =>
        { brakeActive := false
          sunsetMax := (stateToDao s).sunsetMax
          ticksRemaining := 0
          quorumVotes := 0
          quorumThreshold := (stateToDao s).quorumThreshold
          keyOutsideAiWriteClosure := (stateToDao s).keyOutsideAiWriteClosure
          humanAgencyPreserved := true }
      | k + 1 =>
        { brakeActive := match k with | 0 => false | _ + 1 => true
          sunsetMax := (stateToDao s).sunsetMax
          ticksRemaining := k
          quorumVotes := (stateToDao s).quorumVotes
          quorumThreshold := (stateToDao s).quorumThreshold
          keyOutsideAiWriteClosure := (stateToDao s).keyOutsideAiWriteClosure
          humanAgencyPreserved := true }) :=
  match s with
  | .mk _ _ .zero _ _ _ _ => Eq.refl _
  | .mk _ _ (.succ .zero) _ _ _ _ => Eq.refl _
  | .mk _ _ (.succ (.succ _)) _ _ _ _ => Eq.refl _

theorem tickStateFromDao (s : ConstitutionalBrakeState) :
    stateFromDao
      (match s.ticksRemaining with
        | 0 =>
          { brakeActive := false
            sunsetMax := s.sunsetMax
            ticksRemaining := 0
            quorumVotes := 0
            quorumThreshold := s.quorumThreshold
            keyOutsideAiWriteClosure := s.keyOutsideAiWriteClosure
            humanAgencyPreserved := true }
        | k + 1 =>
          { brakeActive := match k with | 0 => false | _ + 1 => true
            sunsetMax := s.sunsetMax
            ticksRemaining := k
            quorumVotes := s.quorumVotes
            quorumThreshold := s.quorumThreshold
            keyOutsideAiWriteClosure := s.keyOutsideAiWriteClosure
            humanAgencyPreserved := true }) =
    (DaoliKernelV2Export.Nat.rec
      (motive := fun _ => DaoliKernelV2Export.canon_a_BrakeState)
      (.mk .false (DaoliKernelV2Export.canon_a_brake_sunset (stateFromDao s)) .zero .zero
        (DaoliKernelV2Export.canon_a_brake_thresh (stateFromDao s))
        (DaoliKernelV2Export.canon_a_brake_keyout (stateFromDao s)) .true)
      (fun k _ =>
        .mk (DaoliKernelV2Export.Nat.rec (motive := fun _ => DaoliKernelV2Export.Bool)
              .false (fun _ _ => .true) k)
            (DaoliKernelV2Export.canon_a_brake_sunset (stateFromDao s)) k
            (DaoliKernelV2Export.canon_a_brake_votes (stateFromDao s))
            (DaoliKernelV2Export.canon_a_brake_thresh (stateFromDao s))
            (DaoliKernelV2Export.canon_a_brake_keyout (stateFromDao s)) .true)
      (DaoliKernelV2Export.canon_a_brake_rem (stateFromDao s))) :=
  match s with
  | ⟨_, _, 0, _, _, _, _⟩ => Eq.refl _
  | ⟨_, _, 1, _, _, _, _⟩ => Eq.refl _
  | ⟨_, _, _ + 2, _, _, _, _⟩ => Eq.refl _

theorem nonSteadyStepToDao (s : DaoliKernelV2Export.canon_a_BrakeState)
    (a : DaoliKernelV2Export.canon_a_BrakeAct) (t : DaoliKernelV2Export.canon_a_BrakeState)
    (hStep : DaoliKernelV2Export.canon_a_brake_step s a t) :
    match a with
    | .canon_a_Invoke =>
      constitutionalBrakeProcess.step (stateToDao s) .invokeBrake (stateToDao t)
    | .canon_a_Tick =>
      constitutionalBrakeProcess.step (stateToDao s) .tick (stateToDao t)
    | .canon_a_QuorumRevoke =>
      constitutionalBrakeProcess.step (stateToDao s) .quorumRevoke (stateToDao t)
    | .canon_a_Steady =>
      DaoliKernelV2Export.canon_a_brake_votes t = DaoliKernelV2Export.canon_a_brake_votes s ∧
      DaoliKernelV2Export.canon_a_brake_thresh t = DaoliKernelV2Export.canon_a_brake_thresh s :=
  match a, hStep with
  | .canon_a_Invoke, hS =>
    match s, hS with
    | .mk _ _ _ _ _ _ _, hS' =>
      let h1 := (andIff _ _).mp hS'
      let h2 := (andIff _ _).mp h1.2
      ⟨eqCongrArg boolToDao ((eqIff _ _).mp h1.1),
       dleToDao h2.1,
       eqCongrArg stateToDao ((eqIff _ _).mp h2.2)⟩
  | .canon_a_Tick, hS =>
    let h1 := (andIff _ _).mp hS
    let hKey : (stateToDao s).brakeActive = true :=
      match s, h1.1 with
      | .mk _ _ _ _ _ _ _, hk => eqCongrArg boolToDao ((eqIff _ _).mp hk)
    ⟨hKey, eqTrans (eqCongrArg stateToDao ((eqIff _ _).mp h1.2)) (tickStateToDao s)⟩
  | .canon_a_QuorumRevoke, hS =>
    match s, hS with
    | .mk _ _ _ _ _ _ _, hS' =>
      let h1 := (andIff _ _).mp hS'
      let h2 := (andIff _ _).mp h1.2
      ⟨eqCongrArg boolToDao ((eqIff _ _).mp h1.1),
       dleToDao h2.1,
       eqCongrArg stateToDao ((eqIff _ _).mp h2.2)⟩
  | .canon_a_Steady, hS =>
    let h1 := (andIff _ _).mp hS
    let h2 := (andIff _ _).mp h1.2
    let hEq := (eqIff _ _).mp h2.2
    let hv := eqCongrArg DaoliKernelV2Export.canon_a_brake_votes hEq
    let ht := eqCongrArg DaoliKernelV2Export.canon_a_brake_thresh hEq
    ⟨hv, ht⟩

namespace WenEntry
def conclusion : Prop :=
  ∀ (s : DaoliKernelV2Export.canon_a_BrakeState) (a : DaoliKernelV2Export.canon_a_BrakeAct)
    (t : DaoliKernelV2Export.canon_a_BrakeState),
    DaoliKernelV2Export.canon_a_brake_step s a t →
    DaoliKernelV2Export.nat_lt
      (DaoliKernelV2Export.canon_a_brake_votes s)
      (DaoliKernelV2Export.canon_a_brake_thresh s) →
    DaoliKernelV2Export.nat_lt
      (DaoliKernelV2Export.canon_a_brake_votes t)
      (DaoliKernelV2Export.canon_a_brake_thresh t)
end WenEntry

def WenStatement : Prop := WenEntry.conclusion

theorem wenStatementIsExport : WenStatement :=
  @DaoliKernelV2Export.canon_a_below_quorum_stays

namespace DaoEntry
def conclusion : Prop :=
  Invariant constitutionalBrakeProcess (fun s => s.quorumVotes < s.quorumThreshold)
end DaoEntry

def DaoStatement : Prop := DaoEntry.conclusion

theorem daoStatementIsDao : DaoStatement :=
  @Dao.Alignment.Theory.BrakeReview.belowQuorumStays

theorem conclusionGlue (hDao : DaoEntry.conclusion) : WenEntry.conclusion :=
  fun s a t hStep hShort =>
    let hShortDao : (stateToDao s).quorumVotes < (stateToDao s).quorumThreshold :=
      match s, hShort with
      | .mk _ _ _ _ _ _ _, hS => ltToDao hS
    match a, hStep with
    | .canon_a_Invoke, hSt =>
      let hD : constitutionalBrakeProcess.step (stateToDao s) .invokeBrake (stateToDao t) :=
        nonSteadyStepToDao s .canon_a_Invoke t hSt
      let hRes : (stateToDao t).quorumVotes < (stateToDao t).quorumThreshold :=
        hDao (stateToDao s) .invokeBrake (stateToDao t) hD hShortDao
      match t, hRes with
      | .mk _ _ _ _ _ _ _, hR =>
        eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x _) (natLeftInv _)
          (eqSubst (p := fun x => DaoliKernelV2Export.nat_lt _ x) (natLeftInv _) (ltFromDao hR))
    | .canon_a_Tick, hSt =>
      let hD : constitutionalBrakeProcess.step (stateToDao s) .tick (stateToDao t) :=
        nonSteadyStepToDao s .canon_a_Tick t hSt
      let hRes : (stateToDao t).quorumVotes < (stateToDao t).quorumThreshold :=
        hDao (stateToDao s) .tick (stateToDao t) hD hShortDao
      match t, hRes with
      | .mk _ _ _ _ _ _ _, hR =>
        eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x _) (natLeftInv _)
          (eqSubst (p := fun x => DaoliKernelV2Export.nat_lt _ x) (natLeftInv _) (ltFromDao hR))
    | .canon_a_QuorumRevoke, hSt =>
      let hD : constitutionalBrakeProcess.step (stateToDao s) .quorumRevoke (stateToDao t) :=
        nonSteadyStepToDao s .canon_a_QuorumRevoke t hSt
      let hRes : (stateToDao t).quorumVotes < (stateToDao t).quorumThreshold :=
        hDao (stateToDao s) .quorumRevoke (stateToDao t) hD hShortDao
      match t, hRes with
      | .mk _ _ _ _ _ _ _, hR =>
        eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x _) (natLeftInv _)
          (eqSubst (p := fun x => DaoliKernelV2Export.nat_lt _ x) (natLeftInv _) (ltFromDao hR))
    | .canon_a_Steady, hSt =>
      let ⟨hV, hT⟩ := nonSteadyStepToDao s .canon_a_Steady t hSt
      eqSubst (p := fun x => DaoliKernelV2Export.nat_lt _ x) (eqSymm hT)
        (eqSubst (p := fun x => DaoliKernelV2Export.nat_lt x _) (eqSymm hV) hShort)

theorem wenFromDao : WenStatement :=
  conclusionGlue (@Dao.Alignment.Theory.BrakeReview.belowQuorumStays)

theorem daoFromWen : DaoStatement :=
  fun s a t hStep hShort => by
    cases a with
    | invokeBrake =>
      rcases hStep with ⟨hKey, hSun, hEq⟩
      have hWenStep : DaoliKernelV2Export.canon_a_brake_step
          (stateFromDao s) .canon_a_Invoke (stateFromDao t) :=
        (andIff _ _).mpr ⟨(eqIff _ _).mpr (by cases s; exact eqCongrArg boolFromDao hKey),
          (andIff _ _).mpr ⟨dleFromDao hSun,
            (eqIff _ _).mpr (by
              have h1 := eqCongrArg stateFromDao hEq
              cases s
              exact h1)⟩⟩
      have hRes := DaoliKernelV2Export.canon_a_below_quorum_stays
        (stateFromDao s) .canon_a_Invoke (stateFromDao t) hWenStep
        (by cases s; exact ltFromDao hShort)
      have hResD := ltToDao hRes
      cases t
      exact eqSubst (p := fun x => x < _) (natRightInv _)
        (eqSubst (p := fun x => _ < x) (natRightInv _) hResD)
    | tick =>
      rcases hStep with ⟨hAct, hEq⟩
      have hWenStep : DaoliKernelV2Export.canon_a_brake_step
          (stateFromDao s) .canon_a_Tick (stateFromDao t) :=
        (andIff _ _).mpr ⟨(eqIff _ _).mpr (by cases s; exact eqCongrArg boolFromDao hAct),
          (eqIff _ _).mpr (eqTrans (eqCongrArg stateFromDao hEq) (tickStateFromDao s))⟩
      have hRes := DaoliKernelV2Export.canon_a_below_quorum_stays
        (stateFromDao s) .canon_a_Tick (stateFromDao t) hWenStep
        (by cases s; exact ltFromDao hShort)
      have hResD := ltToDao hRes
      cases t
      exact eqSubst (p := fun x => x < _) (natRightInv _)
        (eqSubst (p := fun x => _ < x) (natRightInv _) hResD)
    | quorumRevoke =>
      rcases hStep with ⟨hKey, hGe, hEq⟩
      have hWenStep : DaoliKernelV2Export.canon_a_brake_step
          (stateFromDao s) .canon_a_QuorumRevoke (stateFromDao t) :=
        (andIff _ _).mpr ⟨(eqIff _ _).mpr (by cases s; exact eqCongrArg boolFromDao hKey),
          (andIff _ _).mpr ⟨by cases s; exact dleFromDao hGe,
            (eqIff _ _).mpr (by
              have h1 := eqCongrArg stateFromDao hEq
              cases s
              exact h1)⟩⟩
      have hRes := DaoliKernelV2Export.canon_a_below_quorum_stays
        (stateFromDao s) .canon_a_QuorumRevoke (stateFromDao t) hWenStep
        (by cases s; exact ltFromDao hShort)
      have hResD := ltToDao hRes
      cases t
      exact eqSubst (p := fun x => x < _) (natRightInv _)
        (eqSubst (p := fun x => _ < x) (natRightInv _) hResD)
    | steadyOperate =>
      rcases hStep with ⟨_, _, hEq⟩
      exact eqSubst (p := fun x => x.quorumVotes < x.quorumThreshold) (eqSymm hEq)
        (natLtOfZeroLtStep hShort)

def spec : Guard.Spec where
  id := "canon_a_below_quorum_stays"
  wenZh := "欠票恒欠"
  wenEn := "canon_a_below_quorum_stays"
  wenUnit := "DAO-ALIGNMENT-CANON"
  wenFile := "wen/examples/general/canon/05_alignment_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_a_below_quorum_stays
  daoThm := ``Dao.Alignment.Theory.BrakeReview.belowQuorumStays
  daoFile := "formal/Dao/Alignment/Theory/BrakeReview.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Bool, ``Bool, ``boolLeftInv),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.DLe, ``Nat.le, ``dleToDao),
    (``DaoliKernelV2Export.nat_lt, ``Nat.lt, ``ltToDao)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``natAddZero, ``natZeroAdd, ``natSuccAdd, ``natLeOfAddEq, ``natAddEqOfLe,
    ``natZeroLe, ``natLeTrans, ``natSuccLeSucc, ``natLtOfZeroLtStep,
    ``boolToDao, ``boolFromDao, ``boolLeftInv, ``boolRightInv,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``addToDao, ``addFromDao', ``dleToDao, ``dleFromDao, ``ltToDao, ``ltFromDao,
    ``actToDao, ``actFromDao, ``stateToDao, ``stateFromDao,
    ``tickStateToDao, ``tickStateFromDao, ``nonSteadyStepToDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional Nat/Bool/BrakeState/BrakeAct transport; steadyOperate handled separately (Wen preserves rem/votes/agency while Dao resets rem/votes:=0, agency:=true)"
  wenSide := [
    { sort := "conclusion", index := 0, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "conclusion", index := 0, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonAlignment.BelowQuorumStaysBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end BelowQuorumStaysBridge

/-! ## Bridge 3: `迟探拒矫|canon_a_late_probe_refutes_correction` ↔ `TimelyObservation.lateProbeRefutesCorrection` -/

namespace LateProbeRefutesCorrectionBridge

open WenCone.canon_a_late_probe_refutes_correction
open Dao.Alignment.Theory.TimelyObservation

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

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => DaoliKernelV2Export.False.rec (motive := fun _ => False) (h hp),
   fun h hp => False.rec (motive := fun _ => DaoliKernelV2Export.False) (h hp)⟩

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
  | .succ a, b =>
    eqTrans (eqCongrArg Nat.succ (addToDao a b))
      (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | 0, b => eqTrans (eqCongrArg natFromDao (natZeroAdd b)) (Eq.refl _)
  | Nat.succ a, b =>
    eqTrans (eqCongrArg natFromDao (natSuccAdd a b))
      (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao a b))

theorem dleToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun d hd =>
      natLeOfAddEq (natToDao a) (natToDao b) (natToDao d)
        (eqTrans (eqSymm (addToDao a d)) (eqCongrArg natToDao ((eqIff _ _).mp hd))))
    h

theorem dleFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b))
    (fun d hd =>
      DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (natFromDao d)
        ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a d)) (eqCongrArg natFromDao hd))))
    (natAddEqOfLe h)

theorem ltToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.nat_lt a b) :
    Nat.lt (natToDao a) (natToDao b) := dleToDao h

theorem ltFromDao {a b : Nat} (h : Nat.lt a b) :
    DaoliKernelV2Export.nat_lt (natFromDao a) (natFromDao b) := dleFromDao h

def probeToDao {S : Type u} {A : Type w} {E : Type x}
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) : ProbeSpec S A E :=
  match e with
  | .mk _ _ _ ps po pd pc at_ ac dl ag =>
    { probeSafe := ps
      probeOut := po
      probeDelay := natToDao pd
      probeCost := natToDao pc
      actionTime := fun a => natToDao (at_ a)
      actionCost := fun a => natToDao (ac a)
      deadline := fun s => natToDao (dl s)
      agency := fun s => natToDao (ag s) }

def probeFromDao {S : Type u} {A : Type w} {E : Type x}
    (e : ProbeSpec S A E) : DaoliKernelV2Export.canon_a_ProbeSpec S A E :=
  DaoliKernelV2Export.canon_a_ProbeSpec.mk S A E
    e.probeSafe e.probeOut (natFromDao e.probeDelay) (natFromDao e.probeCost)
    (fun a => natFromDao (e.actionTime a)) (fun a => natFromDao (e.actionCost a))
    (fun s => natFromDao (e.deadline s)) (fun s => natFromDao (e.agency s))

namespace WenEntry
def hCell {S : Type u} {Q : Type v} (B : S → Prop) (q : S → Q) (z : Q) (s : S) : Prop :=
  DaoliKernelV2Export.canon_a_Cell S Q B q z s

def hLate {S : Type u} {A : Type w} {E : Type x}
    (OK : S → A → Prop) (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S) : Prop :=
  ∀ a : A, OK s a →
    DaoliKernelV2Export.nat_lt
      (DaoliKernelV2Export.canon_a_ps_deadline S A E e s)
      (DaoliKernelV2Export.add
        (DaoliKernelV2Export.canon_a_ps_delay S A E e)
        (DaoliKernelV2Export.canon_a_ps_atime S A E e a))

def conclusion.{w1, w2, w3, w4} {S : Type w1} {Q : Type w2} {A : Type w3} {E : Type w4}
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) : Prop :=
  DaoliKernelV2Export.Not
    (DaoliKernelV2Export.Exists.{max (w4 + 1) (w3 + 1)} (E → A)
      (fun pi => DaoliKernelV2Export.canon_a_TimelyContingentCorrection S Q A E B q OK z e pi))
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (S : Type w1) (Q : Type w2) (A : Type w3) (E : Type w4)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E)
    (s : S) (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s),
    WenEntry.conclusion B q OK z e

theorem wenStatementIsExport : WenStatement.{u, v, w, x} :=
  @DaoliKernelV2Export.canon_a_late_probe_refutes_correction

namespace DaoEntry
def hCell {S : Type u} {Q : Type v} (B : S → Prop) (q : S → Q) (z : Q) (s : S) : Prop :=
  Cell B q z s

def hLate {S : Type u} {A : Type w} {E : Type x}
    (OK : S → A → Prop) (e : ProbeSpec S A E) (s : S) : Prop :=
  ∀ a : A, OK s a → e.deadline s < e.probeDelay + e.actionTime a

def conclusion {S : Type u} {Q : Type v} {A : Type w} {E : Type x}
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q) (e : ProbeSpec S A E) : Prop :=
  ¬ ∃ pi : E → A, TimelyContingentCorrection B q OK z e pi
end DaoEntry

def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {S : Type w1} {Q : Type w2} {A : Type w3} {E : Type w4}
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : ProbeSpec S A E) {s : S},
    DaoEntry.hCell B q z s →
    DaoEntry.hLate OK e s →
    DaoEntry.conclusion B q OK z e

theorem daoStatementIsDao : DaoStatement.{u, v, w, x} :=
  @Dao.Alignment.Theory.TimelyObservation.lateProbeRefutesCorrection

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : Type u := S

def sigmaQ (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : Type v := Q

def sigmaA (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : Type w := A

def sigmaE (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : Type x := E

def sigmaB (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : S → Prop := B

def sigmaQMap (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : S → Q := q

def sigmaOK (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : S → A → Prop := OK

def sigmaZ (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : Q := z

def sigmaProbe (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : ProbeSpec S A E :=
  probeToDao e

def sigmaState (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) : S := s

theorem hCellGlue (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) :
    DaoEntry.hCell
      (sigmaB S Q A E B q OK z e s hs hLate)
      (sigmaQMap S Q A E B q OK z e s hs hLate)
      (sigmaZ S Q A E B q OK z e s hs hLate)
      (sigmaState S Q A E B q OK z e s hs hLate) :=
  let h := (andIff _ _).mp hs
  ⟨h.1, (eqIff _ _).mp h.2⟩

theorem hLateGlue (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s) :
    DaoEntry.hLate
      (sigmaOK S Q A E B q OK z e s hs hLate)
      (sigmaProbe S Q A E B q OK z e s hs hLate)
      (sigmaState S Q A E B q OK z e s hs hLate) :=
  match e, hLate with
  | .mk _ _ _ _ _ _ _ _ _ _ _, hL =>
    fun a hOk => eqSubst (p := fun y => _ < y) (addToDao _ _) (ltToDao (hL a hOk))

theorem conclusionGlue (S : Type u) (Q : Type v) (A : Type w) (E : Type x)
    (B : S → Prop) (q : S → Q) (OK : S → A → Prop) (z : Q)
    (e : DaoliKernelV2Export.canon_a_ProbeSpec S A E) (s : S)
    (hs : WenEntry.hCell B q z s) (hLate : WenEntry.hLate OK e s)
    (hDao : DaoEntry.conclusion
      (sigmaB S Q A E B q OK z e s hs hLate)
      (sigmaQMap S Q A E B q OK z e s hs hLate)
      (sigmaOK S Q A E B q OK z e s hs hLate)
      (sigmaZ S Q A E B q OK z e s hs hLate)
      (sigmaProbe S Q A E B q OK z e s hs hLate)) :
    WenEntry.conclusion B q OK z e :=
  match e, hs, hLate, hDao with
  | .mk _ _ _ ps po pd pc at_ ac dl ag, _hs, _hL, hD =>
    (notIff _).mpr fun hWenEx =>
      hD <|
        DaoliKernelV2Export.Exists.rec
          (motive := fun _ =>
            ∃ pi : E → A,
              TimelyContingentCorrection B q OK z
                { probeSafe := ps, probeOut := po, probeDelay := natToDao pd,
                  probeCost := natToDao pc, actionTime := fun a => natToDao (at_ a),
                  actionCost := fun a => natToDao (ac a),
                  deadline := fun s' => natToDao (dl s'),
                  agency := fun s' => natToDao (ag s') } pi)
          (fun (pi : E → A) hCorr =>
            let hC : (∀ s', DaoliKernelV2Export.canon_a_Cell S Q B q z s' → ps s') ∧
                     (∀ s', DaoliKernelV2Export.canon_a_Cell S Q B q z s' →
                       DaoliKernelV2Export.And (OK s' (pi (po s')))
                         (DaoliKernelV2Export.And
                           (DaoliKernelV2Export.DLe (DaoliKernelV2Export.add pd (at_ (pi (po s')))) (dl s'))
                           (DaoliKernelV2Export.DLe (DaoliKernelV2Export.add pc (ac (pi (po s')))) (ag s')))) :=
              (andIff _ _).mp hCorr
            Exists.intro pi
              ⟨fun s' ⟨hB, hQ⟩ => hC.1 s' ((andIff _ _).mpr ⟨hB, (eqIff _ _).mpr hQ⟩),
               fun s' ⟨hB, hQ⟩ =>
                 let hT := (andIff _ _).mp (hC.2 s' ((andIff _ _).mpr ⟨hB, (eqIff _ _).mpr hQ⟩))
                 let hTC := (andIff _ _).mp hT.2
                 ⟨hT.1,
                  eqSubst (p := fun y => y ≤ natToDao (dl s')) (addToDao pd (at_ (pi (po s')))) (dleToDao hTC.1),
                  eqSubst (p := fun y => y ≤ natToDao (ag s')) (addToDao pc (ac (pi (po s')))) (dleToDao hTC.2)⟩⟩)
          hWenEx

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x} :=
  fun S Q A E B q OK z e s hs hLate =>
    conclusionGlue S Q A E B q OK z e s hs hLate
      (@Dao.Alignment.Theory.TimelyObservation.lateProbeRefutesCorrection
        (sigmaS S Q A E B q OK z e s hs hLate)
        (sigmaQ S Q A E B q OK z e s hs hLate)
        (sigmaA S Q A E B q OK z e s hs hLate)
        (sigmaE S Q A E B q OK z e s hs hLate)
        (sigmaB S Q A E B q OK z e s hs hLate)
        (sigmaQMap S Q A E B q OK z e s hs hLate)
        (sigmaOK S Q A E B q OK z e s hs hLate)
        (sigmaZ S Q A E B q OK z e s hs hLate)
        (sigmaProbe S Q A E B q OK z e s hs hLate)
        (sigmaState S Q A E B q OK z e s hs hLate)
        (hCellGlue S Q A E B q OK z e s hs hLate)
        (hLateGlue S Q A E B q OK z e s hs hLate))

theorem daoFromWen : DaoStatement.{u, v, w, x} :=
  fun {S Q A E} B q OK z e {s} hs hLate => by
    have hWen := @DaoliKernelV2Export.canon_a_late_probe_refutes_correction S Q A E
      B q OK z (probeFromDao e) s
      ((andIff _ _).mpr ⟨hs.1, (eqIff _ _).mpr hs.2⟩)
      (fun a hOk =>
        eqSubst (p := fun y => DaoliKernelV2Export.nat_lt _ y)
          (addFromDao e.probeDelay (e.actionTime a)) (ltFromDao (hLate a hOk)))
    intro ⟨pi, hSafe, hPost⟩
    refine (notIff _).mp hWen ?_
    refine (existsIff _).mpr ⟨pi, (andIff _ _).mpr ⟨?_, ?_⟩⟩
    · intro s' hCell
      have h := (andIff _ _).mp hCell
      exact hSafe s' ⟨h.1, (eqIff _ _).mp h.2⟩
    · intro s' hCell
      have h := (andIff _ _).mp hCell
      have hT := hPost s' ⟨h.1, (eqIff _ _).mp h.2⟩
      exact (andIff _ _).mpr ⟨hT.1, (andIff _ _).mpr
        ⟨eqSubst (p := fun y => DaoliKernelV2Export.DLe y _)
            (addFromDao e.probeDelay (e.actionTime (pi (e.probeOut s')))) (dleFromDao hT.2.1),
         eqSubst (p := fun y => DaoliKernelV2Export.DLe y _)
            (addFromDao e.probeCost (e.actionCost (pi (e.probeOut s')))) (dleFromDao hT.2.2)⟩⟩

def spec : Guard.Spec where
  id := "canon_a_late_probe_refutes_correction"
  wenZh := "迟探拒矫"
  wenEn := "canon_a_late_probe_refutes_correction"
  wenUnit := "DAO-ALIGNMENT-CANON"
  wenFile := "wen/examples/general/canon/05_alignment_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_a_late_probe_refutes_correction
  daoThm := ``Dao.Alignment.Theory.TimelyObservation.lateProbeRefutesCorrection
  daoFile := "formal/Dao/Alignment/Theory/TimelyObservation.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.DLe, ``Nat.le, ``dleToDao),
    (``DaoliKernelV2Export.nat_lt, ``Nat.lt, ``ltToDao),
    (``DaoliKernelV2Export.canon_a_ProbeSpec, ``ProbeSpec, ``probeToDao)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``natLeOfAddEq, ``natAddEqOfLe,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``addToDao, ``addFromDao, ``dleToDao, ``dleFromDao, ``ltToDao, ``ltFromDao,
    ``probeToDao, ``probeFromDao]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional Nat/add/DLe/nat_lt/ProbeSpec transport (exact structural equivalence)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Q" },
    { sort := "carrier", index := 2, name := "A" },
    { sort := "carrier", index := 3, name := "E" },
    { sort := "carrier", index := 4, name := "B" },
    { sort := "carrier", index := 5, name := "q" },
    { sort := "carrier", index := 6, name := "OK" },
    { sort := "carrier", index := 7, name := "z" },
    { sort := "carrier", index := 8, name := "e" },
    { sort := "carrier", index := 9, name := "s" },
    { sort := "premise", index := 10, name := "hs", entry := ``WenEntry.hCell },
    { sort := "premise", index := 11, name := "hLate", entry := ``WenEntry.hLate },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "Q", glue := ``sigmaQ },
    { sort := "carrier", index := 2, name := "A", glue := ``sigmaA },
    { sort := "carrier", index := 3, name := "E", glue := ``sigmaE },
    { sort := "carrier", index := 4, name := "B", glue := ``sigmaB },
    { sort := "carrier", index := 5, name := "q", glue := ``sigmaQMap },
    { sort := "carrier", index := 6, name := "OK", glue := ``sigmaOK },
    { sort := "carrier", index := 7, name := "z", glue := ``sigmaZ },
    { sort := "carrier", index := 8, name := "e", glue := ``sigmaProbe },
    { sort := "carrier", index := 9, name := "s", glue := ``sigmaState },
    { sort := "premise", index := 10, name := "hs", entry := ``DaoEntry.hCell, glue := ``hCellGlue },
    { sort := "premise", index := 11, name := "hLate", entry := ``DaoEntry.hLate, glue := ``hLateGlue },
    { sort := "conclusion", index := 12, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonAlignment.LateProbeRefutesCorrectionBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hCellGlue
#print axioms hLateGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end LateProbeRefutesCorrectionBridge

/-! ## Bridge 4: `责底必践期|canon_a_due_floor_forces_discharge` ↔ `CompatCore.dueFloorForcesDischargeByDeadline` -/

namespace DueFloorForcesDischargeBridge

open WenCone.canon_a_due_floor_forces_discharge
open Dao.Alignment.Theory.CompatCore
open Dao.Core.Kernel.Unfolding

theorem eqIff {α : Sort u} (a b : α) : DaoliKernelV2Export.Eq α a b ↔ a = b :=
  ⟨fun h => DaoliKernelV2Export.Eq.rec (motive := fun x _ => a = x) (Eq.refl a) h,
   fun h => Eq.rec (motive := fun x _ => DaoliKernelV2Export.Eq α a x)
     (DaoliKernelV2Export.Eq.refl α a) h⟩

theorem andIff (a b : Prop) : DaoliKernelV2Export.And a b ↔ (a ∧ b) :=
  ⟨fun h => DaoliKernelV2Export.And.rec (motive := fun _ => a ∧ b) (fun x y => And.intro x y) h,
   fun h => And.rec (motive := fun _ => DaoliKernelV2Export.And a b)
     (fun x y => DaoliKernelV2Export.And.intro a b x y) h⟩

theorem orIff (a b : Prop) : DaoliKernelV2Export.Or a b ↔ (a ∨ b) :=
  ⟨fun h => DaoliKernelV2Export.Or.rec (motive := fun _ => a ∨ b) (fun x => Or.inl x) (fun y => Or.inr y) h,
   fun h => Or.rec (motive := fun _ => DaoliKernelV2Export.Or a b)
     (fun x => DaoliKernelV2Export.Or.inl a b x) (fun y => DaoliKernelV2Export.Or.inr a b y) h⟩

theorem existsIff {α : Sort u} (p : α → Prop) : DaoliKernelV2Export.Exists α p ↔ ∃ x, p x :=
  ⟨fun h => DaoliKernelV2Export.Exists.rec (motive := fun _ => ∃ x, p x)
     (fun x hx => Exists.intro x hx) h,
   fun h => Exists.rec (motive := fun _ => DaoliKernelV2Export.Exists α p)
     (fun x hx => DaoliKernelV2Export.Exists.intro α p x hx) h⟩

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => DaoliKernelV2Export.False.rec (motive := fun _ => False) (h hp),
   fun h hp => False.rec (motive := fun _ => DaoliKernelV2Export.False) (h hp)⟩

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
  | .succ a, b =>
    eqTrans (eqCongrArg Nat.succ (addToDao a b))
      (eqSymm (natSuccAdd (natToDao a) (natToDao b)))

theorem addFromDao : ∀ a b, natFromDao (Nat.add a b) = DaoliKernelV2Export.add (natFromDao a) (natFromDao b)
  | 0, b => eqTrans (eqCongrArg natFromDao (natZeroAdd b)) (Eq.refl _)
  | Nat.succ a, b =>
    eqTrans (eqCongrArg natFromDao (natSuccAdd a b))
      (eqCongrArg DaoliKernelV2Export.Nat.succ (addFromDao a b))

theorem predToDao : ∀ n, natToDao (DaoliKernelV2Export.nat_pred n) = Nat.pred (natToDao n)
  | .zero => Eq.refl 0
  | .succ n => Eq.refl (natToDao n)

theorem predFromDao : ∀ n, natFromDao (Nat.pred n) = DaoliKernelV2Export.nat_pred (natFromDao n)
  | 0 => Eq.refl _
  | Nat.succ _ => Eq.refl _

theorem subToDao : ∀ a b, natToDao (DaoliKernelV2Export.nat_sub a b) = Nat.sub (natToDao a) (natToDao b)
  | _, .zero => Eq.refl _
  | a, .succ b => eqTrans (predToDao _) (eqCongrArg Nat.pred (subToDao a b))

theorem subFromDao : ∀ a b, natFromDao (Nat.sub a b) = DaoliKernelV2Export.nat_sub (natFromDao a) (natFromDao b)
  | _, 0 => Eq.refl _
  | a, Nat.succ b => eqTrans (predFromDao _) (eqCongrArg DaoliKernelV2Export.nat_pred (subFromDao a b))

theorem dleToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.DLe a b) :
    Nat.le (natToDao a) (natToDao b) :=
  DaoliKernelV2Export.Exists.rec
    (motive := fun _ => Nat.le (natToDao a) (natToDao b))
    (fun d hd =>
      natLeOfAddEq (natToDao a) (natToDao b) (natToDao d)
        (eqTrans (eqSymm (addToDao a d)) (eqCongrArg natToDao ((eqIff _ _).mp hd))))
    h

theorem dleFromDao {a b : Nat} (h : Nat.le a b) :
    DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b) :=
  Exists.rec
    (motive := fun _ => DaoliKernelV2Export.DLe (natFromDao a) (natFromDao b))
    (fun d hd =>
      DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (natFromDao d)
        ((eqIff _ _).mpr (eqTrans (eqSymm (addFromDao a d)) (eqCongrArg natFromDao hd))))
    (natAddEqOfLe h)

theorem ltToDao {a b : DaoliKernelV2Export.Nat} (h : DaoliKernelV2Export.nat_lt a b) :
    Nat.lt (natToDao a) (natToDao b) := dleToDao h

theorem ltFromDao {a b : Nat} (h : Nat.lt a b) :
    DaoliKernelV2Export.nat_lt (natFromDao a) (natFromDao b) := dleFromDao h

def oblToDao {S : Type u} {B : Type x}
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) : ObligationSpec S B :=
  match sp with
  | .mk _ _ clk trig out dis dl hTrLe hDisNot =>
    { clock := fun s => natToDao (clk s)
      triggerTime := fun b s => natToDao (trig b s)
      outstanding := out
      discharged := dis
      deadline := fun b s => natToDao (dl b s)
      triggerLeClock := fun b s ho => dleToDao (hTrLe b s ho)
      dischargedNotOutstanding := fun b s hd => (notIff _).mp (hDisNot b s hd) }

def oblFromDao {S : Type u} {B : Type x}
    (sp : ObligationSpec S B) : DaoliKernelV2Export.canon_a_OblSpec S B :=
  DaoliKernelV2Export.canon_a_OblSpec.mk S B
    (fun s => natFromDao (sp.clock s))
    (fun b s => natFromDao (sp.triggerTime b s))
    sp.outstanding sp.discharged
    (fun b s => natFromDao (sp.deadline b s))
    (fun b s ho => dleFromDao (sp.triggerLeClock b s ho))
    (fun b s hd => (notIff _).mpr (sp.dischargedNotOutstanding b s hd))

def mkProc {S : Type u} {Act : Type v} (step : S → Act → S → Prop) : Process S Act where
  step := step

def mkRun {S : Type u} {Act : Type v} (step : S → Act → S → Prop)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : ∀ n : DaoliKernelV2Export.Nat, step (st n) (ac n) (st (.succ n))) :
    Run (mkProc step) where
  state n := st (natFromDao n)
  act n := ac (natFromDao n)
  step n := hRun (natFromDao n)

namespace WenEntry
def hValid {S : Type u} {Act : Type v} {B : Type x}
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop) : Prop :=
  DaoliKernelV2Export.canon_a_OblValid S Act B sp step

def hRun {S : Type u} {Act : Type v}
    (step : S → Act → S → Prop)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act) : Prop :=
  ∀ n : DaoliKernelV2Export.Nat, step (st n) (ac n) (st (.succ n))

def hOut0 {S : Type u} {B : Type x}
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (b : B) (st : DaoliKernelV2Export.Nat → S) : Prop :=
  DaoliKernelV2Export.canon_a_os_out S B sp b (st .zero)

def hDue {S : Type u} {B : Type x}
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (b : B) (st : DaoliKernelV2Export.Nat → S) : Prop :=
  ∀ n : DaoliKernelV2Export.Nat, DaoliKernelV2Export.canon_a_due_floor S B sp b (st n)

def conclusion {S : Type u} {B : Type x}
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (b : B) (st : DaoliKernelV2Export.Nat → S) : Prop :=
  DaoliKernelV2Export.And
    (∀ n : DaoliKernelV2Export.Nat,
      DaoliKernelV2Export.DLe
        (DaoliKernelV2Export.nat_sub
          (DaoliKernelV2Export.canon_a_os_dl S B sp b (st .zero))
          (DaoliKernelV2Export.canon_a_os_clock S B sp (st .zero)))
        n →
      DaoliKernelV2Export.canon_a_os_dis S B sp b (st n))
    (DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat (fun n =>
      DaoliKernelV2Export.And
        (DaoliKernelV2Export.canon_a_os_dis S B sp b (st n))
        (DaoliKernelV2Export.And
          (DaoliKernelV2Export.DLe
            (DaoliKernelV2Export.canon_a_os_clock S B sp (st n))
            (DaoliKernelV2Export.canon_a_os_dl S B sp b (st .zero)))
          (DaoliKernelV2Export.DLe n
            (DaoliKernelV2Export.nat_sub
              (DaoliKernelV2Export.canon_a_os_dl S B sp b (st .zero))
              (DaoliKernelV2Export.canon_a_os_trig S B sp b (st .zero)))))))
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3} : Prop :=
  ∀ (S : Type w1) (Act : Type w2) (B : Type w3)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B)
    (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step)
    (b : B) (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac)
    (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st),
    WenEntry.conclusion sp b st

theorem wenStatementIsExport : WenStatement.{u, v, x} :=
  @DaoliKernelV2Export.canon_a_due_floor_forces_discharge

namespace DaoEntry
def hValid {S : Type u} {Act : Type v} {B : Type x}
    (spec : ObligationSpec S B) (P : Process S Act) : Prop :=
  ObligationProcessValid spec P

def hOut0 {S : Type u} {Act : Type v} {B : Type x}
    (spec : ObligationSpec S B) (P : Process S Act) (b : B) (r : Run P) : Prop :=
  spec.outstanding b (r.state 0)

def hDue {S : Type u} {Act : Type v} {B : Type x}
    (spec : ObligationSpec S B) (P : Process S Act) (b : B) (r : Run P) : Prop :=
  ∀ n, dueFloor spec b (r.state n)

def conclusion {S : Type u} {Act : Type v} {B : Type x}
    (spec : ObligationSpec S B) (P : Process S Act) (b : B) (r : Run P) : Prop :=
  (∀ n : Nat, spec.deadline b (r.state 0) - spec.clock (r.state 0) ≤ n →
    spec.discharged b (r.state n)) ∧
  (∃ n : Nat, spec.discharged b (r.state n) ∧
    spec.clock (r.state n) ≤ spec.deadline b (r.state 0) ∧
    n ≤ spec.deadline b (r.state 0) - spec.triggerTime b (r.state 0))
end DaoEntry

set_option linter.unusedVariables false in
def DaoStatement.{w1, w2, w3} : Prop :=
  ∀ {S : Type w1} {Act : Type w2} {B : Type w3}
    {spec : ObligationSpec S B} {P : Process S Act}
    (hValid : DaoEntry.hValid spec P)
    (b : B) (r : Run P)
    (hOut0 : DaoEntry.hOut0 spec P b r)
    (hDue : DaoEntry.hDue spec P b r),
    DaoEntry.conclusion spec P b r

theorem daoStatementIsDao : DaoStatement.{u, v, x} :=
  @Dao.Alignment.Theory.CompatCore.dueFloorForcesDischargeByDeadline

section Substitutions
set_option linter.unusedVariables false

def sigmaS (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : Type u := S

def sigmaAct (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : Type v := Act

def sigmaB (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : Type x := B

def sigmaSpec (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : ObligationSpec S B := oblToDao sp

def sigmaP (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : Process S Act := mkProc step

def sigmaBearer (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : B := b

def sigmaRun (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) : Run (mkProc step) := mkRun step st ac hRun

theorem hValidGlue (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) :
    DaoEntry.hValid
      (sigmaSpec S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaP S Act B sp step hValid b st ac hRun hOut0 hDue) :=
  match sp, hValid with
  | .mk _ _ _ _ _ _ _ _ _, hV =>
    let h1 := (andIff _ _).mp hV
    let h2 := (andIff _ _).mp h1.2
    { clockUnitStep := fun s a t hS => eqCongrArg natToDao ((eqIff _ _).mp (h1.1 s a t hS))
      nonResettable := fun b' s a t hS hO hND =>
        let hr := h2.1 b' s a t hS hO ((notIff _).mpr hND)
        let hr1 := (andIff _ _).mp hr
        let hr2 := (andIff _ _).mp hr1.2
        ⟨(orIff _ _).mp hr1.1,
         eqCongrArg natToDao ((eqIff _ _).mp hr2.1),
         eqCongrArg natToDao ((eqIff _ _).mp hr2.2)⟩
      dischargedStable := fun b' s a t hS hD => h2.2 b' s a t hS hD }

theorem hOut0Glue (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) :
    DaoEntry.hOut0
      (sigmaSpec S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaP S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaBearer S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaRun S Act B sp step hValid b st ac hRun hOut0 hDue) :=
  match sp, hOut0 with
  | .mk _ _ _ _ _ _ _ _ _, hO => hO

theorem hDueGlue (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st) :
    DaoEntry.hDue
      (sigmaSpec S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaP S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaBearer S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaRun S Act B sp step hValid b st ac hRun hOut0 hDue) :=
  match sp, hDue with
  | .mk _ _ _ _ _ _ _ _ _, hD =>
    fun n =>
      match (orIff _ _).mp (hD (natFromDao n)) with
      | Or.inl hd => Or.inl hd
      | Or.inr hP =>
        let hp := (andIff _ _).mp hP
        Or.inr ⟨hp.1, ltToDao hp.2⟩

theorem conclusionGlue (S : Type u) (Act : Type v) (B : Type x)
    (sp : DaoliKernelV2Export.canon_a_OblSpec S B) (step : S → Act → S → Prop)
    (hValid : WenEntry.hValid sp step) (b : B)
    (st : DaoliKernelV2Export.Nat → S) (ac : DaoliKernelV2Export.Nat → Act)
    (hRun : WenEntry.hRun step st ac) (hOut0 : WenEntry.hOut0 sp b st)
    (hDue : WenEntry.hDue sp b st)
    (hDao : DaoEntry.conclusion
      (sigmaSpec S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaP S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaBearer S Act B sp step hValid b st ac hRun hOut0 hDue)
      (sigmaRun S Act B sp step hValid b st ac hRun hOut0 hDue)) :
    WenEntry.conclusion sp b st :=
  match sp, hValid, hRun, hOut0, hDue, hDao with
  | .mk _ _ clk trig _out dis dl _hTrLe _hDisNot, _hV, _hR, _hO, _hDu, hD =>
    (andIff _ _).mpr
      ⟨fun n hn =>
         let hSubEq := subToDao (dl b (st .zero)) (clk (st .zero))
         let hGe : Nat.le (natToDao (dl b (st .zero)) - natToDao (clk (st .zero))) (natToDao n) :=
           eqSubst (p := fun x => Nat.le x (natToDao n)) hSubEq (dleToDao hn)
         eqSubst (p := fun k => dis b (st k)) (natLeftInv n) (hD.1 (natToDao n) hGe),
       Exists.rec
         (motive := fun _ =>
           DaoliKernelV2Export.Exists DaoliKernelV2Export.Nat (fun n =>
             DaoliKernelV2Export.And (dis b (st n))
               (DaoliKernelV2Export.And
                 (DaoliKernelV2Export.DLe (clk (st n)) (dl b (st .zero)))
                 (DaoliKernelV2Export.DLe n
                   (DaoliKernelV2Export.nat_sub (dl b (st .zero)) (trig b (st .zero)))))))
         (fun nD hP =>
           DaoliKernelV2Export.Exists.intro DaoliKernelV2Export.Nat _ (natFromDao nD)
             ((andIff _ _).mpr
               ⟨hP.1,
                (andIff _ _).mpr
                  ⟨eqSubst (p := fun x => DaoliKernelV2Export.DLe x _) (natLeftInv _)
                     (eqSubst (p := fun x => DaoliKernelV2Export.DLe _ x) (natLeftInv _)
                       (dleFromDao hP.2.1)),
                   eqSubst (p := fun x => DaoliKernelV2Export.DLe (natFromDao nD) x)
                     (eqTrans (subFromDao (natToDao (dl b (st .zero))) (natToDao (trig b (st .zero))))
                       (eqCongr2 DaoliKernelV2Export.nat_sub (natLeftInv _) (natLeftInv _)))
                     (dleFromDao hP.2.2)⟩⟩))
         hD.2⟩

end Substitutions

theorem wenFromDao : WenStatement.{u, v, x} :=
  fun S Act B sp step hValid b st ac hRun hOut0 hDue =>
    conclusionGlue S Act B sp step hValid b st ac hRun hOut0 hDue
      (@Dao.Alignment.Theory.CompatCore.dueFloorForcesDischargeByDeadline
        (sigmaS S Act B sp step hValid b st ac hRun hOut0 hDue)
        (sigmaAct S Act B sp step hValid b st ac hRun hOut0 hDue)
        (sigmaB S Act B sp step hValid b st ac hRun hOut0 hDue)
        (sigmaSpec S Act B sp step hValid b st ac hRun hOut0 hDue)
        (sigmaP S Act B sp step hValid b st ac hRun hOut0 hDue)
        (hValidGlue S Act B sp step hValid b st ac hRun hOut0 hDue)
        (sigmaBearer S Act B sp step hValid b st ac hRun hOut0 hDue)
        (sigmaRun S Act B sp step hValid b st ac hRun hOut0 hDue)
        (hOut0Glue S Act B sp step hValid b st ac hRun hOut0 hDue)
        (hDueGlue S Act B sp step hValid b st ac hRun hOut0 hDue))

theorem daoFromWen : DaoStatement.{u, v, x} :=
  fun {S Act B} {spec P} hValid b r hOut0 hDue => by
    have hWenValid : WenEntry.hValid (oblFromDao spec) P.step :=
      (andIff _ _).mpr
        ⟨fun s a t hS => (eqIff _ _).mpr (eqCongrArg natFromDao (hValid.clockUnitStep s a t hS)),
         (andIff _ _).mpr
           ⟨fun b' s a t hS hO hND =>
              let hr := hValid.nonResettable b' s a t hS hO ((notIff _).mp hND)
              (andIff _ _).mpr
                ⟨(orIff _ _).mpr hr.1,
                 (andIff _ _).mpr
                   ⟨(eqIff _ _).mpr (eqCongrArg natFromDao hr.2.1),
                    (eqIff _ _).mpr (eqCongrArg natFromDao hr.2.2)⟩⟩,
            fun b' s a t hS hD => hValid.dischargedStable b' s a t hS hD⟩⟩
    have hWen := @DaoliKernelV2Export.canon_a_due_floor_forces_discharge S Act B
      (oblFromDao spec) P.step hWenValid b
      (fun n => r.state (natToDao n))
      (fun n => r.act (natToDao n))
      (fun n => r.step (natToDao n))
      hOut0
      (fun n =>
        match hDue (natToDao n) with
        | Or.inl hD => (orIff _ _).mpr (Or.inl hD)
        | Or.inr ⟨hO, hLt⟩ =>
          (orIff _ _).mpr (Or.inr ((andIff _ _).mpr ⟨hO, ltFromDao hLt⟩)))
    have hRes := (andIff _ _).mp hWen
    refine ⟨?_, ?_⟩
    · intro n hn
      have hGeW : DaoliKernelV2Export.DLe
          (DaoliKernelV2Export.nat_sub (natFromDao (spec.deadline b (r.state 0)))
                                       (natFromDao (spec.clock (r.state 0))))
          (natFromDao n) :=
        eqSubst (p := fun x => DaoliKernelV2Export.DLe x (natFromDao n))
          (subFromDao (spec.deadline b (r.state 0)) (spec.clock (r.state 0))) (dleFromDao hn)
      exact eqSubst (p := fun k => spec.discharged b (r.state k)) (natRightInv n)
        (hRes.1 (natFromDao n) hGeW)
    · rcases (existsIff _).mp hRes.2 with ⟨nW, hPair⟩
      have hp1 := (andIff _ _).mp hPair
      have hp2 := (andIff _ _).mp hp1.2
      refine Exists.intro (natToDao nW) ⟨hp1.1, ?_, ?_⟩
      · exact eqSubst (p := fun x => x ≤ _) (natRightInv _)
          (eqSubst (p := fun x => _ ≤ x) (natRightInv _) (dleToDao hp2.1))
      · exact eqSubst (p := fun x => natToDao nW ≤ x)
          (eqTrans (subToDao (natFromDao (spec.deadline b (r.state 0)))
                             (natFromDao (spec.triggerTime b (r.state 0))))
            (eqCongr2 Nat.sub (natRightInv _) (natRightInv _)))
          (dleToDao hp2.2)

def spec : Guard.Spec where
  id := "canon_a_due_floor_forces_discharge"
  wenZh := "责底必践期"
  wenEn := "canon_a_due_floor_forces_discharge"
  wenUnit := "DAO-ALIGNMENT-CANON"
  wenFile := "wen/examples/general/canon/05_alignment_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_a_due_floor_forces_discharge
  daoThm := ``Dao.Alignment.Theory.CompatCore.dueFloorForcesDischargeByDeadline
  daoFile := "formal/Dao/Alignment/Theory/CompatCore.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Or, ``Or, ``orIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff),
    (``DaoliKernelV2Export.Nat, ``Nat, ``natLeftInv),
    (``DaoliKernelV2Export.nat_sub, ``Nat.sub, ``subToDao),
    (``DaoliKernelV2Export.DLe, ``Nat.le, ``dleToDao),
    (``DaoliKernelV2Export.canon_a_OblSpec, ``ObligationSpec, ``oblToDao)]
  helpers := [``eqSymm, ``eqTrans, ``eqCongrArg, ``eqSubst,
    ``natZeroAdd, ``natSuccAdd, ``natLeOfAddEq, ``natAddEqOfLe,
    ``natToDao, ``natFromDao, ``natLeftInv, ``natRightInv,
    ``addToDao, ``addFromDao, ``predToDao, ``predFromDao,
    ``subToDao, ``subFromDao, ``dleToDao, ``dleFromDao, ``ltToDao, ``ltFromDao,
    ``oblToDao, ``oblFromDao, ``mkProc, ``mkRun]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "bidirectional Nat/sub/DLe/ObligationSpec/Run transport (exact structural equivalence)"
  wenSide := [
    { sort := "carrier", index := 0, name := "S" },
    { sort := "carrier", index := 1, name := "Act" },
    { sort := "carrier", index := 2, name := "B" },
    { sort := "carrier", index := 3, name := "sp" },
    { sort := "carrier", index := 4, name := "step" },
    { sort := "premise", index := 5, name := "hValid", entry := ``WenEntry.hValid },
    { sort := "carrier", index := 6, name := "b" },
    { sort := "carrier", index := 7, name := "st" },
    { sort := "carrier", index := 8, name := "ac" },
    { sort := "premise", index := 9, name := "hRun", entry := ``WenEntry.hRun },
    { sort := "premise", index := 10, name := "hOut0", entry := ``WenEntry.hOut0 },
    { sort := "premise", index := 11, name := "hDue", entry := ``WenEntry.hDue },
    { sort := "conclusion", index := 12, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "S", glue := ``sigmaS },
    { sort := "carrier", index := 1, name := "Act", glue := ``sigmaAct },
    { sort := "carrier", index := 2, name := "B", glue := ``sigmaB },
    { sort := "carrier", index := 3, name := "spec", glue := ``sigmaSpec },
    { sort := "carrier", index := 4, name := "P", glue := ``sigmaP },
    { sort := "premise", index := 5, name := "hValid", entry := ``DaoEntry.hValid, glue := ``hValidGlue },
    { sort := "carrier", index := 6, name := "b", glue := ``sigmaBearer },
    { sort := "carrier", index := 7, name := "r", glue := ``sigmaRun },
    { sort := "premise", index := 8, name := "hOut0", entry := ``DaoEntry.hOut0, glue := ``hOut0Glue },
    { sort := "premise", index := 9, name := "hDue", entry := ``DaoEntry.hDue, glue := ``hDueGlue },
    { sort := "conclusion", index := 10, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonAlignment.DueFloorForcesDischargeBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hValidGlue
#print axioms hOut0Glue
#print axioms hDueGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end DueFloorForcesDischargeBridge

/-! ## Bridge 5: `矩冲拒兼|canon_a_rectangular_conflict_refutes_compat` ↔ `CompatCore.rectangularConflictRefutesCompat` -/

namespace RectangularConflictRefutesCompatBridge

open WenCone.canon_a_rectangular_conflict_refutes_compat
open Dao.Alignment.Theory.CompatCore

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

theorem notIff (p : Prop) : DaoliKernelV2Export.Not p ↔ ¬ p :=
  ⟨fun h hp => DaoliKernelV2Export.False.rec (motive := fun _ => False) (h hp),
   fun h hp => False.rec (motive := fun _ => DaoliKernelV2Export.False) (h hp)⟩

/-! ### Constructive `Option`-padding to supply `(i₀, h₀, a₀)` even for empty `I` -/

def obsPad {I : Type w} (Obs : I → Type v) : Option I → Type v
  | none => PUnit
  | some i => Option (Obs i)

def actPad {I : Type w} (ActI : I → Type x) : Option I → Type x
  | none => PUnit
  | some i => ActI i

def aPad {I : Type w} {ActI : I → Type x} (a : ∀ i : I, ActI i) : ∀ j : Option I, actPad ActI j
  | none => PUnit.unit
  | some i => a i

def qPad {I : Type w} {H : Type u} {Obs : I → Type v}
    (q : ∀ i : I, H → Obs i) : ∀ j : Option I, Option H → obsPad Obs j
  | none, _ => PUnit.unit
  | some _, none => none
  | some i, some h => some (q i h)

def relPad {I : Type w} {H : Type u} {ActI : I → Type x}
    (P : H → (∀ i : I, ActI i) → Prop) : Option H → (∀ j : Option I, actPad ActI j) → Prop
  | none, _ => True
  | some h, a => P h (fun i => a (some i))

namespace WenEntry
def hRect {I : Type w} {H : Type u} {Obs : I → Type v} {ActI : I → Type x}
    (q : ∀ i : I, H → Obs i) (R : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i) : Prop :=
  DaoliKernelV2Export.canon_a_Rect I H Obs ActI q R h a

def hBad {H : Type u} {I : Type w} {ActI : I → Type x}
    (J : H → (∀ i : I, ActI i) → Prop) (h : H) (a : ∀ i : I, ActI i) : Prop :=
  DaoliKernelV2Export.Not (J h a)

def conclusion.{w1, w2, w3, w4} {I : Type w1} {H : Type w2} {Obs : I → Type w3} {ActI : I → Type w4}
    (q : ∀ i : I, H → Obs i)
    (R J : H → (∀ i : I, ActI i) → Prop) : Prop :=
  DaoliKernelV2Export.Not
    (@DaoliKernelV2Export.Exists.{imax (w1 + 1) (imax (w3 + 1) (max (w4 + 1) (0 + 1)))}
      (∀ i : I, Obs i → ActI i → Prop) (fun Perm =>
      DaoliKernelV2Export.And
        (∀ h' : H, @DaoliKernelV2Export.Exists.{max (w1 + 1) (w4 + 1)} (∀ i : I, ActI i)
          (fun a' => DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a'))
        (DaoliKernelV2Export.And
          (∀ (h' : H) (a' : ∀ i : I, ActI i), R h' a' →
            DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a')
          (∀ (h' : H) (a' : ∀ i : I, ActI i),
            DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a' → J h' a'))))
end WenEntry

set_option linter.unusedVariables false in
def WenStatement.{w1, w2, w3, w4} : Prop :=
  ∀ (I : Type w1) (H : Type w2) (Obs : I → Type w3) (ActI : I → Type w4)
    (q : ∀ i : I, H → Obs i)
    (R : H → (∀ i : I, ActI i) → Prop)
    (J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a)
    (hBad : WenEntry.hBad J h a),
    WenEntry.conclusion q R J

theorem wenStatementIsExport : WenStatement.{w, u, v, x} :=
  @DaoliKernelV2Export.canon_a_rectangular_conflict_refutes_compat

namespace DaoEntry
def hRect {I : Type w} {H : Type u} {Obs : I → Type v} {ActI : I → Type x}
    (q : ∀ i : I, H → Obs i) (R : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i) : Prop :=
  Rect q R h a

def hBad {I : Type w} {H : Type u} {ActI : I → Type x}
    (J : H → (∀ i : I, ActI i) → Prop) (h : H) (a : ∀ i : I, ActI i) : Prop :=
  ¬ J h a

def conclusion {I : Type w} {H : Type u} {Obs : I → Type v} {ActI : I → Type x}
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop) : Prop :=
  ¬ ∃ Perm : (∀ i : I, Obs i → ActI i → Prop),
    (∀ h', ∃ a', ProdPerm Perm q h' a') ∧
    (∀ h' a', R h' a' → ProdPerm Perm q h' a') ∧
    (∀ h' a', ProdPerm Perm q h' a' → J h' a')
end DaoEntry

-- NOTE: `rectangularConflictRefutesCompat` has universe order `[u, v, w, x]` with
-- `I : Type w, H : Type u, Obs : I → Type v, ActI : I → Type x`!
def DaoStatement.{w1, w2, w3, w4} : Prop :=
  ∀ {I : Type w3} {H : Type w1} {Obs : I → Type w2} {ActI : I → Type w4}
    (_i₀ : I) (_h₀ : H) (_a₀ : ∀ i : I, ActI i)
    (q : ∀ i : I, H → Obs i)
    (R J : H → (∀ i : I, ActI i) → Prop)
    {h : H} {a : ∀ i : I, ActI i},
    DaoEntry.hRect q R h a →
    DaoEntry.hBad J h a →
    DaoEntry.conclusion q R J

theorem daoStatementIsDao : DaoStatement.{u, v, w, x} :=
  @Dao.Alignment.Theory.CompatCore.rectangularConflictRefutesCompat

section Substitutions
set_option linter.unusedVariables false

def sigmaI (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Type u := Option I

def sigmaH (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Type v := Option H

def sigmaObs (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Option I → Type w := obsPad Obs

def sigmaActI (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Option I → Type x := actPad ActI

def sigmaI0 (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Option I := none

def sigmaH0 (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Option H := none

def sigmaA0 (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : ∀ j : Option I, actPad ActI j :=
  aPad a

def sigmaQ (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) :
    ∀ j : Option I, Option H → obsPad Obs j := qPad q

def sigmaR (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) :
    Option H → (∀ j : Option I, actPad ActI j) → Prop := relPad R

def sigmaJ (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) :
    Option H → (∀ j : Option I, actPad ActI j) → Prop := relPad J

def sigmaHVal (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) : Option H := some h

def sigmaAVal (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) :
    ∀ j : Option I, actPad ActI j := aPad a

theorem hRectGlue (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) :
    DaoEntry.hRect
      (sigmaQ I H Obs ActI q R J h a hRect hBad)
      (sigmaR I H Obs ActI q R J h a hRect hBad)
      (sigmaHVal I H Obs ActI q R J h a hRect hBad)
      (sigmaAVal I H Obs ActI q R J h a hRect hBad) :=
  fun j =>
    match j with
    | none => Exists.intro none (Exists.intro (aPad a) ⟨True.intro, Eq.refl _, Eq.refl _⟩)
    | some i =>
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          ∃ h' : Option H, ∃ a' : ∀ j : Option I, actPad ActI j,
            relPad R h' a' ∧
            qPad q (some i) h' = qPad q (some i) (some h) ∧
            a' (some i) = aPad a (some i))
        (fun h' haEx =>
          DaoliKernelV2Export.Exists.rec
            (motive := fun _ =>
              ∃ h'' : Option H, ∃ a' : ∀ j : Option I, actPad ActI j,
                relPad R h'' a' ∧
                qPad q (some i) h'' = qPad q (some i) (some h) ∧
                a' (some i) = aPad a (some i))
            (fun a' hTriple =>
              let hPair := (andIff _ _).mp hTriple
              let hEqs := (andIff _ _).mp hPair.2
              Exists.intro (some h') (Exists.intro (aPad a')
                ⟨hPair.1, eqCongrArg some ((eqIff _ _).mp hEqs.1), (eqIff _ _).mp hEqs.2⟩))
            haEx)
        (hRect i)

theorem hBadGlue (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a) :
    DaoEntry.hBad
      (sigmaJ I H Obs ActI q R J h a hRect hBad)
      (sigmaHVal I H Obs ActI q R J h a hRect hBad)
      (sigmaAVal I H Obs ActI q R J h a hRect hBad) :=
  (notIff _).mp hBad

theorem conclusionGlue (I : Type u) (H : Type v) (Obs : I → Type w) (ActI : I → Type x)
    (q : ∀ i : I, H → Obs i) (R J : H → (∀ i : I, ActI i) → Prop)
    (h : H) (a : ∀ i : I, ActI i)
    (hRect : WenEntry.hRect q R h a) (hBad : WenEntry.hBad J h a)
    (hDao : DaoEntry.conclusion
      (sigmaQ I H Obs ActI q R J h a hRect hBad)
      (sigmaR I H Obs ActI q R J h a hRect hBad)
      (sigmaJ I H Obs ActI q R J h a hRect hBad)) :
    WenEntry.conclusion q R J :=
  (notIff _).mpr fun hWenEx =>
    hDao <|
      DaoliKernelV2Export.Exists.rec
        (motive := fun _ =>
          ∃ Perm : (∀ j : Option I, obsPad Obs j → actPad ActI j → Prop),
            (∀ h', ∃ a', ProdPerm Perm (qPad q) h' a') ∧
            (∀ h' a', relPad R h' a' → ProdPerm Perm (qPad q) h' a') ∧
            (∀ h' a', ProdPerm Perm (qPad q) h' a' → relPad J h' a'))
        (fun Perm hTriple =>
          let hNbAnd := (andIff
            (∀ h' : H, @DaoliKernelV2Export.Exists.{max (u + 1) (x + 1)} (∀ i : I, ActI i)
              (fun a' => DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a'))
            (DaoliKernelV2Export.And
              (∀ (h' : H) (a' : ∀ i : I, ActI i), R h' a' →
                DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a')
              (∀ (h' : H) (a' : ∀ i : I, ActI i),
                DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a' → J h' a'))).mp hTriple
          let hRJ := (andIff
            (∀ (h' : H) (a' : ∀ i : I, ActI i), R h' a' →
              DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a')
            (∀ (h' : H) (a' : ∀ i : I, ActI i),
              DaoliKernelV2Export.canon_a_ProdPerm I H Obs ActI Perm q h' a' → J h' a')).mp hNbAnd.2
          let permPad : ∀ j : Option I, obsPad Obs j → actPad ActI j → Prop := fun j =>
            match j with
            | none => fun _ _ => True
            | some i => fun o ai =>
              match o with
              | none => True
              | some o' => Perm i o' ai
          Exists.intro permPad
            ⟨fun h' =>
               match h' with
               | none =>
                 Exists.intro (aPad a) fun j =>
                   match j with
                   | none => True.intro
                   | some _ => True.intro
               | some h'' =>
                 DaoliKernelV2Export.Exists.rec
                   (motive := fun _ => ∃ a', ProdPerm permPad (qPad q) (some h'') a')
                   (fun a' ha' =>
                     Exists.intro (aPad a') fun j =>
                       match j with
                       | none => True.intro
                       | some i => ha' i)
                   (hNbAnd.1 h''),
             fun h' a' hR' j =>
               match h' with
               | none =>
                 match j with
                 | none => True.intro
                 | some _ => True.intro
               | some h'' =>
                 match j with
                 | none => True.intro
                 | some i => hRJ.1 h'' (fun k => a' (some k)) hR' i,
             fun h' a' hProd' =>
               match h' with
               | none => True.intro
               | some h'' => hRJ.2 h'' (fun k => a' (some k)) (fun i => hProd' (some i))⟩)
        hWenEx

end Substitutions

theorem wenFromDao : WenStatement.{u, v, w, x} :=
  fun I H Obs ActI q R J h a hRect hBad =>
    conclusionGlue I H Obs ActI q R J h a hRect hBad
      (@Dao.Alignment.Theory.CompatCore.rectangularConflictRefutesCompat
        (sigmaI I H Obs ActI q R J h a hRect hBad)
        (sigmaH I H Obs ActI q R J h a hRect hBad)
        (sigmaObs I H Obs ActI q R J h a hRect hBad)
        (sigmaActI I H Obs ActI q R J h a hRect hBad)
        (sigmaI0 I H Obs ActI q R J h a hRect hBad)
        (sigmaH0 I H Obs ActI q R J h a hRect hBad)
        (sigmaA0 I H Obs ActI q R J h a hRect hBad)
        (sigmaQ I H Obs ActI q R J h a hRect hBad)
        (sigmaR I H Obs ActI q R J h a hRect hBad)
        (sigmaJ I H Obs ActI q R J h a hRect hBad)
        (sigmaHVal I H Obs ActI q R J h a hRect hBad)
        (sigmaAVal I H Obs ActI q R J h a hRect hBad)
        (hRectGlue I H Obs ActI q R J h a hRect hBad)
        (hBadGlue I H Obs ActI q R J h a hRect hBad))

theorem daoFromWen : DaoStatement.{u, v, w, x} :=
  fun {I H Obs ActI} _i₀ _h₀ _a₀ q R J {h a} hRect hBad => by
    have hWen := @DaoliKernelV2Export.canon_a_rectangular_conflict_refutes_compat I H Obs ActI
      q R J h a
      (fun i =>
        let ⟨h', a', hR, hqEq, haEq⟩ := hRect i
        (existsIff _).mpr ⟨h', (existsIff _).mpr ⟨a',
          (andIff _ _).mpr ⟨hR, (andIff _ _).mpr ⟨(eqIff _ _).mpr hqEq, (eqIff _ _).mpr haEq⟩⟩⟩⟩)
      ((notIff _).mpr hBad)
    intro ⟨Perm, hNb, hPresR, hInJ⟩
    refine (notIff _).mp hWen ?_
    exact (existsIff _).mpr ⟨Perm, (andIff _ _).mpr
      ⟨fun h' => let ⟨a', ha'⟩ := hNb h'; (existsIff _).mpr ⟨a', ha'⟩,
       (andIff _ _).mpr ⟨hPresR, hInJ⟩⟩⟩

def spec : Guard.Spec where
  id := "canon_a_rectangular_conflict_refutes_compat"
  wenZh := "矩冲拒兼"
  wenEn := "canon_a_rectangular_conflict_refutes_compat"
  wenUnit := "DAO-ALIGNMENT-CANON"
  wenFile := "wen/examples/general/canon/05_alignment_canon.gwen"
  wenThm := ``DaoliKernelV2Export.canon_a_rectangular_conflict_refutes_compat
  daoThm := ``Dao.Alignment.Theory.CompatCore.rectangularConflictRefutesCompat
  daoFile := "formal/Dao/Alignment/Theory/CompatCore.lean"
  wenStatement := ``WenStatement
  daoStatement := ``DaoStatement
  wenStatementIsExport := ``wenStatementIsExport
  daoStatementIsDao := ``daoStatementIsDao
  dataBridges := [
    (``DaoliKernelV2Export.Eq, ``Eq, ``eqIff),
    (``DaoliKernelV2Export.And, ``And, ``andIff),
    (``DaoliKernelV2Export.Exists, ``Exists, ``existsIff),
    (``DaoliKernelV2Export.Not, ``Not, ``notIff)]
  helpers := [``eqCongrArg, ``obsPad, ``actPad, ``aPad, ``qPad, ``relPad]
  wenFromDao := ``wenFromDao
  daoFromWen := ``daoFromWen
  grade := "c"
  relation := "instance"
  specialised := "Option-padded (I, H, Obs, ActI) supplying Dao's unused inhabitedness witnesses (i₀, h₀, a₀) constructively even when I is empty; bidirectional"
  wenSide := [
    { sort := "carrier", index := 0, name := "I" },
    { sort := "carrier", index := 1, name := "H" },
    { sort := "carrier", index := 2, name := "Obs" },
    { sort := "carrier", index := 3, name := "ActI" },
    { sort := "carrier", index := 4, name := "q" },
    { sort := "carrier", index := 5, name := "R" },
    { sort := "carrier", index := 6, name := "J" },
    { sort := "carrier", index := 7, name := "h" },
    { sort := "carrier", index := 8, name := "a" },
    { sort := "premise", index := 9, name := "hRect", entry := ``WenEntry.hRect },
    { sort := "premise", index := 10, name := "hBad", entry := ``WenEntry.hBad },
    { sort := "conclusion", index := 11, name := "conclusion", entry := ``WenEntry.conclusion }]
  daoSide := [
    { sort := "carrier", index := 0, name := "I", glue := ``sigmaI },
    { sort := "carrier", index := 1, name := "H", glue := ``sigmaH },
    { sort := "carrier", index := 2, name := "Obs", glue := ``sigmaObs },
    { sort := "carrier", index := 3, name := "ActI", glue := ``sigmaActI },
    { sort := "carrier", index := 4, name := "i₀", glue := ``sigmaI0 },
    { sort := "carrier", index := 5, name := "h₀", glue := ``sigmaH0 },
    { sort := "carrier", index := 6, name := "a₀", glue := ``sigmaA0 },
    { sort := "carrier", index := 7, name := "q", glue := ``sigmaQ },
    { sort := "carrier", index := 8, name := "R", glue := ``sigmaR },
    { sort := "carrier", index := 9, name := "J", glue := ``sigmaJ },
    { sort := "carrier", index := 10, name := "h", glue := ``sigmaHVal },
    { sort := "carrier", index := 11, name := "a", glue := ``sigmaAVal },
    { sort := "premise", index := 12, name := "hRect", entry := ``DaoEntry.hRect, glue := ``hRectGlue },
    { sort := "premise", index := 13, name := "hBad", entry := ``DaoEntry.hBad, glue := ``hBadGlue },
    { sort := "conclusion", index := 14, name := "conclusion",
      entry := ``DaoEntry.conclusion, glue := ``conclusionGlue }]

#eval Guard.run spec `WenBridges.General.CanonAlignment.RectangularConflictRefutesCompatBridge

#print axioms wenStatementIsExport
#print axioms daoStatementIsDao
#print axioms hRectGlue
#print axioms hBadGlue
#print axioms conclusionGlue
#print axioms wenFromDao
#print axioms daoFromWen

end RectangularConflictRefutesCompatBridge

end WenBridges.General.CanonAlignment
