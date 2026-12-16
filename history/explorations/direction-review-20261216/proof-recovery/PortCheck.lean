import PortDirectRenewal
import StartingStock

/-!
Two checks on the original processes. Does opening require a prior loss?
Can allowing zero or several concrete steps implement an abstract tick?
-/

namespace Recovery.PortCheck

open Generative Generative.InquirySufficiency
open NativePacketProcess NativePortContinuation FormationClosure AcquiredContact
open RevisingPort WholePortContinuation PortRenewalLawClosure StartingStock
open Conditional.Renewal

/-- In the formation process, require loss only at openings from a blocked start.
No opening is asserted to exist when no pair is supplied. -/
theorem opening_requires_loss_iff (x : Port) (ready : Supportable x.native)
    (blocked : x.native.blocked = true) (fresh : x.native.dissipated = 0)
    (unused : x.recovered = 0) :
    (∀ es y, Trace FormationClosure.process x es y →
      y.native.blocked = false → 10 ≤ y.native.dissipated) ↔ x.spare = 0 := by
  constructor
  · intro losses
    cases stock : x.spare with
    | zero => rfl
    | succ n =>
      let y : Port := ⟨ContactFormation.openContact (enact x.native), x.spare - 1, x.recovered⟩
      have pair : 1 ≤ x.spare := by rw [stock]; exact Nat.succ_le_succ (Nat.zero_le n)
      have formed := (formPort_complete_iff x y).mpr ⟨ready, pair, rfl⟩
      have low : 10 ≤ x.native.dissipated :=
        losses [formE] y (trace_singleton_iff.mpr formed) rfl
      rw [fresh] at low
      exact absurd low (by decide)
  · intro empty es y history nowOpen
    have one := FormationLaw.change_requires_formation activity_retains_contact history (by
      intro same
      have eq : y.native.blocked = x.native.blocked := congrArg Prod.snd same
      rw [nowOpen, blocked] at eq
      cases eq)
    have bound := (backing_iff_empty_stock x ready fresh unused).mpr empty es y history
    exact Nat.le_trans (Nat.mul_le_mul_left 10 one) bound

universe u
variable {Kind : Type u}

/-- Even an expired unit is removed on the next tick. -/
theorem aged_fixed_iff (ts : List (Token Kind)) : ts = aged ts ↔ ts = [] := by
  constructor
  · intro same
    by_cases live : 1 ≤ opened (fun _ => 1) ts
    · exact absurd same (live_tokens_do_not_stand_still ts live)
    · refine same.trans ?_
      clear same
      induction ts with
      | nil => rfl
      | cons t tail ih =>
        rw [opened] at live
        by_cases z : t.remaining = 0
        · rw [if_pos z, Nat.zero_add] at live
          rw [aged, if_pos (show t.remaining ≤ 1 by rw [z]; exact Nat.zero_le _)]
          exact ih live
        · rw [if_neg z] at live
          exact absurd (Nat.le_add_right 1 _) live
  · rintro rfl
    rfl

/-- At exhaustion, match the endpoints of the reserve-preserving, no-birth
tick by any finite completed history, allowing even the empty history. -/
theorem idle_iff (view : Revising → Config Kind)
    (reserve : ∀ a, (view a).reserve = a.1.native.held)
    (a : Revising) (empty : a.1.native.source = 0) (es : List RevisingEvent) :
    (∃ b, Trace revising a es b ∧
      view b = ⟨(view a).reserve, aged (view a).tokens⟩) ↔
    es = [] ∧ (view a).tokens = [] := by
  constructor
  · rintro ⟨b, history, mapped⟩
    have same := congrArg Config.reserve mapped
    change (view b).reserve = (view a).reserve at same
    rw [reserve b, reserve a] at same
    have budget := revising_history_length history
    unfold potential at budget
    rw [empty, Nat.mul_zero, Nat.add_zero, same] at budget
    have nil : es = [] := by
      cases es with
      | nil => rfl
      | cons e rest =>
        have step : 1 ≤ (e :: rest).length := Nat.succ_le_succ (Nat.zero_le _)
        have loss := Nat.le_trans (Nat.add_le_add_right step _) budget
        rw [Nat.add_comm 1] at loss
        exact absurd (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 1) loss)
          (Nat.lt_irrefl _)
    subst es
    cases history
    exact ⟨rfl, (aged_fixed_iff _).mp (congrArg Config.tokens mapped)⟩
  · rintro ⟨rfl, no⟩
    refine ⟨a, .nil _, ?_⟩
    rw [← (aged_fixed_iff _).mpr no]

/-- Use the actual five encounters from the original blocked start. The law
permits this tick at the reached state even when its units are all gone. -/
theorem reached_tick (law : ChannelLaw Kind) (view : Revising → Config Kind)
    (reserve : ∀ a, (view a).reserve = a.1.native.held) :
    ∃ a, Trace revising replenishingExampleStart replenishingExampleHistory a ∧
      a.1.native.source = 0 ∧ a.1.native.held = 2415158 ∧
      (channelProcess law).step (view a) [] ⟨(view a).reserve, aged (view a).tokens⟩ ∧
      ∀ es, (∃ b, Trace revising a es b ∧
        view b = ⟨(view a).reserve, aged (view a).tokens⟩) ↔
        es = [] ∧ (view a).tokens = [] := by
  obtain ⟨a, _, history, _, empty, held, _⟩ := actual_acquisition_and_replenishment
  exact ⟨a, history, empty, held, channel_permits_reserve_preserving_tick law (view a),
    idle_iff view reserve a empty⟩

/-- If an abstract step may keep its token list while its reserve grows,
that same birth list can repeat forever, even at the last reserve level.
The budget is an inequality. No assumption of zero formation cost is used. -/
theorem repeat_of_gain (law : ChannelLaw Kind) {a b : Config Kind}
    {births : List Kind} (step : (renewingProcess law).step a births b)
    (same : b.tokens = a.tokens) (gain : a.reserve ≤ b.reserve) :
    (renewingProcess law).step b births b := by
  obtain ⟨live, shape, budget, support⟩ := step
  unfold Live at live
  rw [← same] at live shape budget support
  exact ⟨live, shape, Nat.le_trans budget (Nat.add_le_add_right gain _), support⟩

/-- An intentionally uninformative translation. Every concrete event,
including a read, receives the same birth, costing one. -/
def clock : ChannelLaw Unit := ⟨fun _ _ => True, fun _ => 2, fun _ => 1, fun _ => 655360⟩

def dial (a : Revising) : Config Unit := ⟨a.1.native.held, [⟨(), 1⟩, ⟨(), 2⟩]⟩

private theorem tick {a b : Revising}
    (cap : b.1.native.held + 1 ≤ a.1.native.held + 1310720) :
    (renewingProcess clock).step (dial a) [()] (dial b) :=
  ⟨show 1 ≤ 2 by decide, rfl, cap, fun _ _ => ⟨⟨(), 1⟩, List.mem_cons_self, trivial⟩⟩

/-- A single fixed law and view work at every input, even a broken port.
At most two probes per event and strictly falling native potential pay
the abstract inequality. Nothing links these births to contact formation. -/
theorem clock_forward {a b : Revising} {e : RevisingEvent} (step : revising.step a e b) :
    (renewingProcess clock).step (dial a) [()] (dial b) := by
  have bound : a.1.native.source ≤ b.1.native.source + 20 := by
    cases e with
    | inr found => exact Nat.le_of_eq (encounter_source_exact step).symm
    | inl activity =>
      cases activity with
      | inl c =>
        rw [← (native_step_amounts step.1.1).1]
        exact Nat.add_le_add_left (show sourceUsed c ≤ 20 by cases c <;> decide) _
      | inr _ =>
        obtain ⟨_, _, reached⟩ := (recover_complete_iff a.1 b.1).mp step.1
        rw [reached]
        exact Nat.le_add_right _ _
  have drop := revising_lowers_potential step
  unfold potential yieldPerUnit at drop
  apply tick
  omega

theorem clock_trace {a b : Revising} {es : List RevisingEvent}
    (history : Trace revising a es b) :
    Trace (renewingProcess clock) (dial a) (es.map (fun _ => [()])) (dial b) := by
  induction history with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (clock_forward step) ih

/-- The same view permits renewal at fixed reserve forever. -/
theorem clock_repeats (a : Revising) :
    (renewingProcess clock).step (dial a) [()] (dial a) :=
  tick (Nat.add_le_add_left (by decide) _)

private theorem exhausted_step {a b : Revising} {e : RevisingEvent}
    (empty : a.1.native.source = 0) (step : revising.step a e b) :
    b.1.native.source = 0 ∧ draw b.1.native = draw a.1.native ∧
      b.1.native.held + draw a.1.native = a.1.native.held := by
  cases e with
  | inr found =>
    have used := encounter_source_exact step
    rw [empty] at used
    cases used
  | inl act =>
    have single : FormationClosure.process.step a.1 (.inl act) b.1 := step.1
    have ready := step_covered single
    have held : (enact a.1.native).held + draw a.1.native = a.1.native.held :=
      sub_add_cancel_of_le ready.2
    have same := FormationDraw.closure_step_keeps_amount single
    cases act with
    | inr _ =>
      obtain ⟨_, _, reached⟩ := (recover_complete_iff a.1 b.1).mp step.1
      rw [reached]
      exact ⟨empty, rfl, held⟩
    | inl cmd =>
      have noProbe : cmd ≠ .probe := by
        intro isProbe
        subst cmd
        have used := (native_step_amounts step.1.1).1
        rw [empty] at used
        cases used
      obtain ⟨_, done⟩ := step.1.1
      obtain ⟨less, _, _, source⟩ := sensing_shape done noProbe
      exact ⟨source.trans empty, same, (congrArg (· + draw a.1.native) less).trans held⟩

/-- Every completed event after exhaustion uses exactly one draw. -/
theorem exhausted_cost {a b : Revising} {es : List RevisingEvent}
    (empty : a.1.native.source = 0) (history : Trace revising a es b) :
    b.1.native.source = 0 ∧ draw b.1.native = draw a.1.native ∧
      b.1.native.held + es.length * draw a.1.native = a.1.native.held := by
  induction history with
  | nil =>
    refine ⟨empty, rfl, ?_⟩
    rw [List.length_nil, Nat.zero_mul, Nat.add_zero]
  | @cons x m y event rest step _ ih =>
    obtain ⟨none, fixed, cost⟩ := exhausted_step empty step
    obtain ⟨noneY, fixedY, costY⟩ := ih none
    refine ⟨noneY, fixedY.trans fixed, ?_⟩
    rw [fixed] at costY
    rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, costY, cost]

/-- Ordinary reads attain the length bound whenever capacity is adequate. -/
theorem read_length (a : Revising) (space : peak a.1.native ≤ a.1.native.capacity)
    (n : Nat) (enough : n * draw a.1.native ≤ a.1.native.held) :
    ∃ b, Trace revising a (List.replicate n (.inl (.inl .read))) b := by
  induction n generalizing a with
  | zero => exact ⟨a, .nil _⟩
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    let m : Revising := (⟨enact a.1.native, a.1.spare, a.1.recovered⟩, a.2)
    have ready : Supportable a.1.native :=
      ⟨space, Nat.le_trans (Nat.le_add_left _ _) enough⟩
    have step : revising.step a (.inl (.inl .read)) m := ⟨read_port_step ready, rfl⟩
    have rem : n * draw m.1.native ≤ m.1.native.held := by
      change n * draw a.1.native ≤ a.1.native.held - draw a.1.native
      rw [Nat.add_comm] at enough
      exact le_sub_of_add_le_of enough
    obtain ⟨b, trace⟩ := ih m space rem
    exact ⟨b, .cons step trace⟩

/-- This is an actual terminal continuation, not an assertion that the
fifth encounter stops the port. At that terminal state the clock still ticks. -/
theorem reached_stop :
    ∃ a b, Trace revising replenishingExampleStart replenishingExampleHistory a ∧
      a.1.native.held = 2415158 ∧
      (∀ es c, Trace revising a es c → es.length ≤ 147) ∧
      Trace revising a (List.replicate 147 (.inl (.inl .read))) b ∧
      b.1.native.held = 6416 ∧
      (∀ e c, ¬ revising.step b e c) ∧
      (renewingProcess clock).step (dial b) [()] (dial b) := by
  obtain ⟨a, ran, actual, _, empty, held, _⟩ := actual_acquisition_and_replenishment
  let reached := (runRevising replenishingExampleStart replenishingExampleHistory).getD
    replenishingExampleStart
  have eq : a = reached := by unfold reached; rw [ran]; rfl
  have size : draw a.1.native = 16386 := by rw [eq]; rfl
  have space : peak a.1.native ≤ a.1.native.capacity := by
    rw [eq]
    exact (show 2 ≤ 10 by decide)
  have enough : 147 * draw a.1.native ≤ a.1.native.held := by rw [size, held]; decide
  obtain ⟨b, take⟩ := read_length a space 147 enough
  obtain ⟨zero, price, residual⟩ := exhausted_cost empty take
  rw [List.length_replicate, size, held] at residual
  rw [size] at price
  refine ⟨a, b, actual, held, ?_, take, ?_, ?_, clock_repeats b⟩
  · intro es c path
    have spent := (exhausted_cost empty path).2.2
    rw [size, held] at spent
    omega
  · omega
  · intro e c step
    have cost := (exhausted_step zero step).2.2
    rw [price] at cost
    omega

end Recovery.PortCheck

#print axioms Recovery.PortCheck.opening_requires_loss_iff
#print axioms Recovery.PortCheck.aged_fixed_iff
#print axioms Recovery.PortCheck.idle_iff
#print axioms Recovery.PortCheck.reached_tick
#print axioms Recovery.PortCheck.repeat_of_gain
#print axioms Recovery.PortCheck.clock_forward
#print axioms Recovery.PortCheck.clock_trace
#print axioms Recovery.PortCheck.clock_repeats
#print axioms Recovery.PortCheck.exhausted_cost
#print axioms Recovery.PortCheck.read_length
#print axioms Recovery.PortCheck.reached_stop
