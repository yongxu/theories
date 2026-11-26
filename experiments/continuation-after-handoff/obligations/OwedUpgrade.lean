import OwedEpoch

/-!
AI-written. Model two named obligations at the existing upgrade from the
sensor with warning level 7 to the sensor with warning level 13. The service
calendar advances from 0 to 1 at the handoff. Both jobs are still owed at
that point: the change of sensor alone produces no recipient receipt.
-/
namespace OwedUpgrade

open Becoming Becoming.OpenEndedComposition

inductive Job where
  | review
  | credit

def due : Job → Nat
  | .review => 2
  | .credit => 3

def service : OwedSchedule.Resources Job where
  permit _ := true
  readyAt _ := 0
  duration _ := 1

def plan : List Job := [.review, .credit]

abbrev family := BlindSensorUpgradeWitness.family

def allow (before after : Bool) : Prop := before = false ∧ after = true

def state (epoch : Bool) : family.State := (fun _ => 13, ⟨epoch, ⟨(), (1 : Nat)⟩⟩)

def clock : Bool → Nat
  | false => 0
  | true => 1

/-- The core supplies an actual step of the anchored process between distinct epochs. -/
theorem sensor_handoff :
    (epochClosedProcess family allow).step (state false) (.upgrade true ⟨(), (1 : Nat)⟩) (state true) :=
  BlindSensorUpgradeWitness.epochChain_certifies_upgrade.2

private theorem clock_forward {s t : family.State} {a : EpochAct family}
    (step : (epochClosedProcess family allow).step s a t) :
    clock s.2.1 ≤ clock t.2.1 := by
  cases step with
  | intra => exact Nat.le_refl _
  | upgrade _ e _ e' _ gate =>
    obtain ⟨he, he'⟩ := gate.allow
    cases he
    cases he'
    exact Nat.zero_le 1

private theorem plan_fits :
    OwedSchedule.Certificate due (fun _ => True) service 1 plan := by
  refine ⟨?_, ?_, ?_⟩
  · apply List.Pairwise.cons
    · intro j h
      cases h with
      | head => intro eq; cases eq
      | tail _ h => cases h
    · exact List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  · intro j _
    cases j with
    | review => exact List.Mem.head _
    | credit => exact List.Mem.tail _ (List.Mem.head _)
  · exact ⟨rfl, Nat.le_refl 2, rfl, Nat.le_refl 3, trivial⟩

/-- One serial execution after the upgrade, with the original due times 2 and 3. -/
theorem receipts_after_handoff :
    OwedSchedule.execute service (clock (state true).2.1) plan =
      some [(Job.review, due .review), (Job.credit, due .credit)] := rfl

/-- Both obligations remain on the books across handoff. The public reading
does not distinguish the old and new sensor. Calendar time one is an upper
bound at both. The two service fees are one and two, against stock thirteen. -/
def layer : OwedEpoch.Layer family Job Unit where
  actual st := ⟨fun _ => True, service, clock st.2.1⟩
  receipt _ _ _ := False
  read _ := ()
  envelope _ := ⟨fun _ => True, service, 1⟩
  plan _ := plan
  charge
    | .review => 1
    | .credit => 2
  site := ()

private theorem checks : OwedEpoch.LocalChecks layer due allow false where
  account := by
    intro s a t step
    exact ⟨clock_forward step, (fun _ h => Or.inl h), (fun _ _ h => h)⟩
  cover := by
    intro st _
    refine ⟨(fun _ h => h), ⟨(fun _ h => h), (fun _ => Nat.le_refl 0),
      (fun _ => Nat.le_refl 1)⟩, ?_⟩
    change clock st.2.1 ≤ 1
    cases st.2.1 with
    | false => exact Nat.zero_le _
    | true => exact Nat.le_refl _
  slots _ := plan_fits
  cost _ := Nat.le_refl 3

/-- In this state one execution's debit leaves enough to retain the original
floor as well. The core epoch step does not itself deduct the service fees. -/
theorem enough_above_floor_at_handoff :
    family.crit false () + OwedEpoch.fees layer.charge plan ≤ (state true).1 () := by
  decide

/-- One public schedule works throughout the reachable states of this model.
Because these epoch steps have no recipient receipts, neither original job
can disappear from the pending account. Service itself is checked by execute. -/
theorem common_plan_after_reach (s : family.State)
    (reach : Reach (epochClosedProcess family allow) (state false) s) :
    OwedSchedule.Good due (layer.actual s).owed service (clock s.2.1) plan ∧
    OwedEpoch.Debit layer.charge (s.1 ()) plan (s.1 () - 3) ∧
    ∀ j, (layer.actual s).owed j := by
  obtain ⟨good, paid, accounts⟩ :=
    OwedEpoch.reachable_joint_continuation layer due allow false ⟨(), (1 : Nat)⟩
      (fun _ => 13) selfGain_rises (BlindSensorUpgradeWitness.cert false)
      (Nat.le_refl 1) (fun () _ => by decide) checks () s reach rfl
  refine ⟨good, paid, fun j => ?_⟩
  cases accounts j trivial with
  | inl h => exact h
  | inr h =>
    obtain ⟨_, observed, _⟩ := h
    exact False.elim observed

/-- The older and newer sensors admit this concrete nonidentity handoff.
Both old jobs are owed afterwards and their same schedule is jointly feasible;
the one-shot account has ten units left after paying both fees from thirteen. -/
theorem sensor_change_with_two_pending :
    Reach (epochClosedProcess family allow) (state false) (state true) ∧
    (∀ j, (layer.actual (state true)).owed j) ∧
    OwedSchedule.Good due (layer.actual (state true)).owed service 1 plan ∧
    OwedEpoch.Debit layer.charge 13 plan 10 := by
  have reach := Reach.of_step sensor_handoff
  obtain ⟨good, paid, owed⟩ := common_plan_after_reach (state true) reach
  exact ⟨reach, owed, good, paid⟩

end OwedUpgrade
