import Becoming.Keeping
import Becoming.HeldForReading

/-!
# Rule and weighing through a reading

The law under 经 and 权 is `GuardHorizon.uniform_policy_iff_fiber_feasible` in
`Becoming.Keeping`. Given choice from readings into acts, a rule good at every
configuration exists exactly when each reading admits one act good throughout its fibre.

Holding gives a case by recognition. A policy best at every listed candidate strictly beats
every open cell rule when the cells cannot all match its value on their positive-weight
candidates. The converse in `HoldingReadingFit.held_reading_gains_iff` uses the separately
proved `HeldForReading.cell_policy_iff`, with choice over the cells. Even an empty cell
must receive an open act.

Inquiry gives a case by proof term. `InquiryReadingFit.inquiry_reply_iff` applies the
fibre law to steps from designated starts, pairing the initial reading with an observation
of the step. Given choice from pairs into acts, a good reply rule exists exactly when the
inquiry is enabled at every designated start and each pair admits one act good throughout
its reachable successors.

For fixed reading and act types, turning every common response on a surjective reading
into a rule is itself equivalent to choice between those types.
-/

namespace Becoming.HoldingReadingFit

open HeldForReading

variable {C A K : Type} {m : Model C} {acts : List A} {value : C → A → Nat}

/-- Given a policy best at every listed candidate, if the reading cells do not all admit an
open act matching its value on their positive-weight listed candidates, every rule choosing
an open act in each cell has strictly smaller total. -/
theorem held_reading_gains_of_not_all_cells_match {p : C → A} (own : C → K)
    (best : ∀ c, c ∈ m.listed → BestAt acts value p c)
    (fails : ¬ ∀ k, ∃ a, a ∈ acts ∧ ∀ c, c ∈ m.listed → own c = k → 0 < m.weight c →
      value c a = value c (p c))
    (f : K → A) (op : ∀ k, f k ∈ acts) :
    m.after value (fun c => f (own c)) < m.after value p := by
  apply Nat.lt_of_le_of_ne (after_le_after best (fun c _ => op (own c)))
  intro eq
  have tied := (after_eq_after_iff best (fun c _ => op (own c))).mp eq
  exact fails fun k => ⟨f k, op k, fun c hc hk hw =>
    (congrArg (fun j => value c (f j) = value c (p c)) hk).mp (tied c hc hw)⟩

/-- Given choice over the reading cells into acts and a supplied policy best at every listed
candidate, that policy strictly beats all open cell rules exactly when the cells do not all
admit an open act matching its value on their positive-weight listed candidates. A reply to
another reading enters as the composite policy taking each candidate to its reply. -/
theorem held_reading_gains_iff {p : C → A} (choice : Viability.ChoiceOver K A) (own : C → K)
    (best : ∀ c, c ∈ m.listed → BestAt acts value p c) :
    (∀ f : K → A, (∀ k, f k ∈ acts) →
      m.after value (fun c => f (own c)) < m.after value p) ↔
    ¬ ∀ k, ∃ a, a ∈ acts ∧ ∀ c, c ∈ m.listed → own c = k → 0 < m.weight c →
      value c a = value c (p c) :=
  ⟨fun gains each => match (cell_policy_iff choice best own).mpr each with
    | ⟨f, op, eq⟩ => Nat.ne_of_lt (gains f op) eq,
   held_reading_gains_of_not_all_cells_match own best⟩

end Becoming.HoldingReadingFit

namespace Becoming.InquiryReadingFit

open Generative GuardHorizon

variable {S R O A : Type}

/-- For fixed reading and act types in `Type`, choice between them is equivalent to
turning every common response into a rule for every surjective reading from a
configuration type in `Type`. The identity reading alone recovers choice. -/
theorem common_to_rule_iff_choice :
    (∀ (C : Type) (read : C → R), (∀ r, ∃ s, read s = r) → ∀ good : C → A → Prop,
      (∃ J, «共应» (fun s t => read s = read t) (fun a s => good s a) J) →
      UniformPolicy read good) ↔ Viability.ChoiceOver R A := by
  constructor
  · intro toRule good each
    apply toRule R id (fun r => ⟨r, rfl⟩) good
    exact («静之共应当且仅当遍» (fun a s => good s a)).mpr each
  · intro choose C read given good
    exact (uniform_policy_iff_common choose read given good).mpr

/-- An inquiry retains the initial reading and adds an observation of its step.
A rule that replies well at every reached successor from every designated start
requires the inquiry to be enabled there and each paired reading to admit one
good act throughout its reachable successors. Given choice from paired readings
into acts, these conditions suffice. The inquiry may change the configuration. -/
theorem inquiry_reply_iff (P : Process S A) (starts : S → Prop) (inquiry : A)
    (read : S → R) (observe : S → S → O) (good : S → A → Prop)
    (choose : Viability.ChoiceOver (R × O) A) :
    (∃ reply : R × O → A, ∀ s, starts s → Enabled P s inquiry ∧
      ∀ t, P.step s inquiry t → good t (reply (read s, observe s t))) ↔
    (∀ s, starts s → Enabled P s inquiry) ∧ ∀ k : R × O, ∃ a,
      ∀ t, Viability.Seen P (fun s _ t => (read s, observe s t)) starts inquiry k t → good t a := by
  let Edge := {e : S × S // starts e.1 ∧ P.step e.1 inquiry e.2}
  let view (e : Edge) := (read e.val.1, observe e.val.1 e.val.2)
  let serves (e : Edge) (a : A) := good e.val.2 a
  constructor
  · intro ⟨reply, runs⟩
    have cells := fiber_of_uniform view serves
      ⟨reply, fun e => (runs _ e.property.1).2 _ e.property.2⟩
    refine ⟨fun s h => (runs s h).1, fun k => ?_⟩
    obtain ⟨a, onCell⟩ := cells k
    exact ⟨a, fun t ⟨s, h, step, at_k⟩ => onCell ⟨(s, t), h, step⟩ at_k⟩
  · intro ⟨enabled, each⟩
    have cells : FiberFeasible view serves := fun k => match each k with
      | ⟨a, onCell⟩ => ⟨a, fun e at_k => onCell _ ⟨e.val.1, e.property.1, e.property.2, at_k⟩⟩
    obtain ⟨reply, valid⟩ := (uniform_policy_iff_fiber_feasible choose view serves).mpr cells
    exact ⟨reply, fun s h => ⟨enabled s h, fun t step => valid ⟨(s, t), h, step⟩⟩⟩

end Becoming.InquiryReadingFit
