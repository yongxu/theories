import Becoming.Acceptance
import Becoming.Viability
import Becoming.Keeping
import Becoming.CommonResponse
import Becoming.CommonResponseWitnesses
import Becoming.ControlKernel

/-!
# Guard horizon: keeping a guard by a choice of moves, over a horizon, from readings

A guard marks the configurations in which a requested change can still be carried out. On a process, the guard is
kept for `n` steps from a configuration where it holds there and, for `n` more, some enabled move
leads only to configurations keeping it for one step fewer (`Viable`); such a move is admissible
(`Admissible`). This is the controlled reading of the core's viability law (`Viability`), where
the kernel asks that no course leave the guard.

* **One step of the horizon.** `viable_succ_iff`, `viable_guard`; a move the process does not
  enable keeps nothing, so no vacuous universal over absent successors counts
  (`not_enabled_not_admissible`). A choice best by the score with acceptance among admissible
  moves accepts, is enabled, keeps the guard and is best among them (`shielded_choice`).
* **Closed sets and the core's certificates.** A set within the guard where some enabled move
  stays in the set keeps the guard at every horizon (`closed_viable`); so does a certificate of
  `Viability` with an enabled move at each configuration (`certificate_closed`,
  `certificate_viable`), and the kernel where every configuration reached has one
  (`kernel_viable`).
* **Viability at the list length.** Applying `choiceStep` n times from the guard gives viability
  for n steps (`iter_iff_viable`). If a list covers the guard, the states viable for its length
  form a closed set (`viable_closed`). Viability at that length is equivalent to viability at
  every horizon and to membership in some closed set (`viable_iff_every_horizon`,
  `viable_iff_closed`). `viable_iff_closed` is the core's `Iteration.iter_iff_gfp` at the choice
  step, through `ControlKernel.ctrlKernel_iff_iter`. On four kinds of state, one move keeps the
  guard from state 1 while another leaves it: at the list's length the choice step's iterate holds
  state 1 and the iterate over all moves does not (`OneMoveKeeps.iterates_at_length`,
  `OneMoveKeeps.one_viable_not_kernel`). The guarded step's kernel is also found by evaluating its
  iterate at the list's length: state 0 in, states 1 and 2 out (`OneMoveKeeps.box_kernel_computed`,
  through `Iteration.gfpDecidable`). With the guard left out of the step, the bound of every
  preserved class by the guard fails, and state 1 is in the guard and the kernel but not in the
  iterate (`OneMoveKeeps.unguarded`). Without a list of the guard, state `k + 1` is in iterate
  `k` of a descending process for every `k` while no state is in the greatest fixed point
  (`Descent.in_iterate`, `Descent.not_in_gfp`).
* **Loss.** From guard failure, n applications of `loseStep` or `lostStep` exclude viability at
  n (`not_viable_of_loss`, `lost_not_viable`). The steps agree if enabling is decided at each
  state and move (`lost_iff_lose`). If all states and moves are listed, loss by `lostStep` one step
  past the state-list length implies loss at that length (`lost_shortens`). For `loseStep`,
  shortening from three steps to two at `false` for every two-state process with one move and
  every guard decides each negation (`lose_shortening_decides_negations`). Shortening from four
  steps to three at `none` for every process on `Option Bool` with one move and the guard true
  everywhere decides each proposition (`lose_shortening_decides`). For `lostStep`, suppose
  shortening by one at `none` holds at the length of every exhaustive list for every process on
  `Option Bool` with natural-number moves and the guard true everywhere. Then a common disjunct
  distributes over all natural numbers (`lost_shortening_distributes`), which implies the
  limited principle of omniscience for Boolean sequences (`lpo_of_distributes`).
* **Deterministic laws and values.** For a law with free moves, keeping the guard (`DViable`) is
  keeping it in the law's process `Viability.disturbed` (`dViable_iff`); a choice of moves staying
  within the guard (`PathSafe`) shows its start keeps it (`pathSafe_dViable`, `safe_path_viable`)
  and its course is a trace kept within the guard (`Kept`, `pathSafe_iff`). Under values certified
  step by step within the guard (`Bellman`), every such course returns at most the value
  (`bellman_bounds_safe`, `kept_return_le`); a choice best by the score with acceptance at every
  configuration keeping the guard stays within it, returns exactly the value and accepts
  (`recomputed_composition`, `recomputed_kept`, `recomputed_choice_accepts`,
  `recomputed_accepts`).
* **Choosing from readings.** The general choice theorem and its common-response form live in
  `Becoming.Keeping`. A choice made from a reading of the configurations
  (`UniformPolicy`) needs one move good at every configuration of each reading (`FiberFeasible`);
  the converse needs choice over the readings (`Viability.ChoiceOver`), named as a hypothesis
  (`uniform_policy_iff_fiber_feasible`, `uniform_iff`). Given choice over the readings and every
  reading given by some configuration, a choice from readings exists exactly where a response common
  over the reading's sameness does (`uniform_policy_iff_common`, through the core's
  `«自反传递则共应当且仅当承遍»`); with choice, no configuration and no move, a common response exists
  with no choice from readings (`ungiven_reading_not_uniform`). Moves good configuration by
  configuration need not be a choice from readings (`statewise_not_uniform`, from the core's
  `«共应之例».EachNotCommon`); a reading telling the
  configurations apart restores one (`discriminating_reading_uniform`); a uniform choice survives
  every finer reading (`uniform_finer`) and keeps the guard one step further (`uniform_viable`).
* **Coverage and handoff.** An empty catalogue of requirements covers vacuously, hiding loss
  (`empty_requirement_hides_loss`); coverage transports along a retaining translation
  (`coverage_transports`). Access at the endpoints of a route replacement can hide a gap
  (`endpoint_access_hides_gap`); an overlapping handoff keeps access throughout
  (`overlapping_handoff_keeps_access`), and the old route may be retired
  (`route_retirement_allowed`).

Which guard marks what an activity needs, the scores, the values and the readings are supplied;
nothing here says that a closed set, a certificate or a uniform choice exists. This states the
horizon part of `CorrectionInfrastructure` (8 October) and its joins `GuardHorizonProcesses` and
`GuardHorizonProcessesInherited` in the core (board item F3C, 18 October 2026). No premise beyond
the named choice; every declaration has an empty axiom report.
-/

namespace Becoming

open Generative IntegerOrder Integers Acceptance

namespace GuardHorizon

variable {S A : Type}

/-! ## One step of the horizon -/

/-- **The guard is kept for `n` steps**: it holds, and for `n` more steps some enabled move leads
only to configurations keeping it for one step fewer. -/
def Viable (P : Process S A) (guard : S → Prop) : Nat → S → Prop
  | 0, s => guard s
  | n + 1, s => guard s ∧ ∃ a, Enabled P s a ∧ ∀ t, P.step s a t → Viable P guard n t

/-- A move admissible for keeping the guard `n` more steps. -/
def Admissible (P : Process S A) (guard : S → Prop) (n : Nat) (s : S) (a : A) : Prop :=
  Enabled P s a ∧ ∀ t, P.step s a t → Viable P guard n t

variable (P : Process S A) (guard : S → Prop)

/-- **The guard is kept for `n + 1` steps exactly where it holds and some move is admissible.** -/
theorem viable_succ_iff (n : Nat) (s : S) :
    Viable P guard (n + 1) s ↔ guard s ∧ ∃ a, Admissible P guard n s a := Iff.rfl

/-- **A configuration keeping the guard for any horizon is within it.** -/
theorem viable_guard : ∀ {n : Nat} {s : S}, Viable P guard n s → guard s
  | 0, _, kept => kept
  | _ + 1, _, kept => kept.1

/-- **A move the process does not enable keeps nothing.** -/
theorem not_enabled_not_admissible {n : Nat} {s : S} {a : A} (absent : ¬ Enabled P s a) :
    ¬ Admissible P guard n s a :=
  fun ⟨enabled, _⟩ => absent enabled

/-- **A choice best by the score with acceptance among the admissible moves accepts, is enabled,
keeps the guard and has the best base score among the admissible moves.** -/
theorem shielded_choice {n : Nat} {s : S} {q : A → Int} {lift : Int} (positive : 0 < lift)
    {x : A × Bool}
    (best : Best (fun y : A × Bool => Admissible P guard n s y.1) (AcceptScore q lift) x) :
    x.2 = true ∧ Enabled P s x.1 ∧ (∀ t, P.step s x.1 t → Viable P guard n t) ∧
      ∀ a, Admissible P guard n s a → q a ≤ q x.1 :=
  match (acceptance_factorization (Admissible P guard n s) q lift positive x).mp best with
  | ⟨accepted, ⟨enabled, kept⟩, opt⟩ => ⟨accepted, enabled, kept, opt⟩

/-! ## Closed sets and the core's certificates -/

/-- A set within the guard where some enabled move stays in the set. -/
abbrev Closed (K : S → Prop) : Prop :=
  Kernel.Modal.PostFixed (ControlKernel.ctrlOp P (Enabled P) guard) K

section Choices

open Iteration

universe u v

variable {S : Type u} {A : Type v} (P : Process S A) (guard : S → Prop)

/-- The guard holds and some enabled move takes every outcome into the given class. -/
abbrev choiceStep (X : S → Prop) (s : S) : Prop :=
  ControlKernel.ctrlOp P (Enabled P) guard X s

/-- The choice step is monotone in the predicate allowed for outcomes. -/
theorem choice_mono : MonotoneStep (choiceStep P guard) :=
  fun sub => ControlKernel.ctrlOp_mono P (Enabled P) guard _ _ sub

variable {S A : Type} {P : Process S A} {guard : S → Prop}

/-- The n-th iterate of the choice step from the guard consists of the states viable for n steps. -/
theorem iter_iff_viable : ∀ n s, iter (choiceStep P guard) guard n s ↔ Viable P guard n s :=
  iter_iff_stages (choice_mono P guard) (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

end Choices

/-- **Every configuration of a closed set keeps the guard at every horizon.** -/
theorem closed_viable {K : S → Prop} (closed : Closed P guard K) :
    ∀ n s, K s → Viable P guard n s :=
  fun n s h => (iter_iff_viable n s).mp (Iteration.postfixed_in_iter (choice_mono P guard)
    (fun z k => (closed z k).1) closed n s h)

section ListedChoices

open Iteration

variable {P guard}

/-- If all guarded states are listed, a state viable for the list length has an enabled
move whose every outcome is viable for the same length. -/
theorem viable_persists {all : List S} (within : ∀ x, guard x → x ∈ all) {y : S}
    (kept : Viable P guard all.length y) :
    ∃ a, Enabled P y a ∧ ∀ z, P.step y a z → Viable P guard all.length z :=
  ((iter_iff_viable (all.length + 1) y).mp (iter_persists (choice_mono P guard)
    (fun _ h => h.1) within ((iter_iff_viable _ y).mpr kept))).2

variable {all : List S} {s : S}

/-- If all guarded states are listed, the states viable for the list length form a closed set. -/
theorem viable_closed (within : ∀ x, guard x → x ∈ all) :
    Closed P guard (Viable P guard all.length) :=
  fun _ kept => ⟨viable_guard P guard kept, viable_persists within kept⟩

/-- If all guarded states are listed, viability for the list length is viability
at every horizon. -/
theorem viable_iff_every_horizon (within : ∀ x, guard x → x ∈ all) :
    Viable P guard all.length s ↔ ∀ n, Viable P guard n s :=
  ⟨fun kept n => closed_viable P guard (viable_closed within) n s kept, fun h => h all.length⟩

/-- If all guarded states are listed, a state is viable for the list length exactly when a
closed set contains it. -/
theorem viable_iff_closed (within : ∀ x, guard x → x ∈ all) :
    Viable P guard all.length s ↔ ∃ K, Closed P guard K ∧ K s :=
  (iter_iff_viable all.length s).symm.trans (ControlKernel.ctrlKernel_iff_iter within s).symm
end ListedChoices

/-- **A certificate of the core's viability law with an enabled move at each configuration is
closed.** -/
theorem certificate_closed {K : S → Prop} (cert : Viability.Certificate P guard K)
    (live : ∀ s, K s → ∃ a, Enabled P s a) : Closed P guard K :=
  fun s held => ⟨cert.within s held,
    match live s held with
    | ⟨a, enabled⟩ => ⟨a, enabled, fun t st => cert.closed s a t st held⟩⟩

/-- **Every configuration of such a certificate keeps the guard at every horizon.** -/
theorem certificate_viable {K : S → Prop} (cert : Viability.Certificate P guard K)
    (live : ∀ s, K s → ∃ a, Enabled P s a) : ∀ n s, K s → Viable P guard n s :=
  closed_viable P guard (certificate_closed P guard cert live)

/-- **Where no course leaves the guard and every configuration reached has an enabled move, the
guard is kept at every horizon.** -/
theorem kernel_viable {s : S} (kept : Viability.Kernel P guard s)
    (live : ∀ t, Reach P s t → ∃ a, Enabled P t a) : ∀ n, Viable P guard n s :=
  fun n => closed_viable P guard (K := Reach P s)
    (fun t reach => ⟨kept t reach,
      match live t reach with
      | ⟨a, enabled⟩ => ⟨a, enabled, fun _ st => reach.trans (Reach.of_step st)⟩⟩)
    n s (Reach.refl P s)

/-! ## One move keeps the guard while another leaves it -/

namespace OneMoveKeeps

/-- State 0 stays at 0. From state 1 the move `true` leads to 0 and the move `false` to 2. State 2
leads to 3, and every state from 3 on stays where it is. Every move is enabled at every state. -/
def plant : Process Nat Bool :=
  ⟨fun s a t => match s with
    | 0 => t = 0
    | 1 => t = cond a 0 2
    | 2 => t = 3
    | n + 3 => t = n + 3⟩

/-- The states below 3. -/
def safe (s : Nat) : Prop := s < 3

/-- The list `[0, 1, 2]` holds every state below 3. -/
theorem listed : ∀ x, safe x → x ∈ [0, 1, 2]
  | 0, _ => .head _
  | 1, _ => .tail _ (.head _)
  | 2, _ => .tail _ (.tail _ (.head _))
  | _ + 3, h => absurd
      (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
      (Nat.not_lt_zero _)

/-- The class of states 0 and 1 is preserved by the choice step, by the move `true` at both, so
state 1 is in `Kernel.Modal.Gfp` of the choice step. -/
theorem one_in_choice_gfp : Kernel.Modal.Gfp (choiceStep plant safe) 1 :=
  ⟨fun s => s = 0 ∨ s = 1,
   fun s h => match s, h with
     | _, .inl rfl => ⟨Nat.zero_lt_succ 2, true, ⟨0, rfl⟩, fun _ step => .inl step⟩
     | _, .inr rfl =>
       ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 1), true, ⟨0, rfl⟩, fun _ step => .inl step⟩,
   .inr rfl⟩

/-- The class of state 0 alone is preserved by the guarded step over all moves. -/
theorem zero_in_box_gfp : Kernel.Modal.Gfp (Kernel.Modal.guardBoxOp (Steps plant) safe) 0 :=
  ⟨fun s => s = 0,
   fun s h => match s, h with
     | _, rfl => ⟨Nat.zero_lt_succ 2, fun _ ⟨_, step⟩ => step⟩,
   rfl⟩

/-- No class preserved by the guarded step over all moves holds state 1: from 1 the move `false`
leads to 2, from 2 every move leads to 3, and 3 is not below 3. -/
theorem one_not_in_box_gfp :
    ¬ Kernel.Modal.Gfp (Kernel.Modal.guardBoxOp (Steps plant) safe) 1 :=
  fun ⟨_, post, h⟩ =>
    Nat.lt_irrefl 3 (post 3 ((post 2 ((post 1 h).2 2 ⟨false, rfl⟩)).2 3 ⟨true, rfl⟩)).1

/-- At the length of the list `[0, 1, 2]`: state 1 is in the iterate of the choice step and not in
the iterate of the guarded step over all moves, and state 0 is in the latter. Each part is
`Iteration.iter_iff_gfp` applied to a preserved class or to the absence of one; no iterate is
computed. -/
theorem iterates_at_length :
    Iteration.iter (choiceStep plant safe) safe [0, 1, 2].length 1 ∧
      ¬ Iteration.iter (regionStep (Steps plant) safe) safe [0, 1, 2].length 1 ∧
      Iteration.iter (regionStep (Steps plant) safe) safe [0, 1, 2].length 0 :=
  ⟨(Iteration.iter_iff_gfp (choice_mono plant safe) (fun _ _ h => h.1) listed 1).mpr
      one_in_choice_gfp,
   fun h => one_not_in_box_gfp
     ((Iteration.iter_iff_gfp (region_mono (Steps plant) safe) (fun _ _ h => h.1) listed 1).mp h),
   (Iteration.iter_iff_gfp (region_mono (Steps plant) safe) (fun _ _ h => h.1) listed 0).mpr
      zero_in_box_gfp⟩

/-- Under the guarded step over all moves, state 1 is in the first iterate and not in the second:
two applications are needed, against the list's length of three. -/
theorem box_depth :
    Iteration.iter (regionStep (Steps plant) safe) safe 1 1 ∧
      ¬ Iteration.iter (regionStep (Steps plant) safe) safe 2 1 :=
  ⟨⟨Nat.succ_lt_succ (Nat.zero_lt_succ 1), fun _ ⟨a, step⟩ =>
      match a, step with
      | true, h => Eq.subst (motive := safe) (Eq.symm h) (Nat.zero_lt_succ 2)
      | false, h => Eq.subst (motive := safe) (Eq.symm h) (Nat.lt_succ_self 2)⟩,
   fun h => Nat.lt_irrefl 3 ((h.2 2 ⟨false, rfl⟩).2 3 ⟨true, rfl⟩)⟩

/-- The successors of each state: 0 goes to 0, 1 to 0 or 2, 2 to 3, and each state from 3 on to
itself. -/
def next : Nat → List Nat
  | 0 => [0]
  | 1 => [0, 2]
  | 2 => [3]
  | n + 3 => [n + 3]

/-- Some move leads from `s` to `t` exactly when `t` is on the list `next s`. -/
theorem steps_iff : ∀ s t, Steps plant s t ↔ t ∈ next s
  | 0, _ => ⟨fun ⟨_, h⟩ => ListTests.mem_singleton_iff.mpr h,
             fun h => ⟨true, ListTests.mem_singleton_iff.mp h⟩⟩
  | 1, t => ⟨fun ⟨a, h⟩ => match a, h with
               | true, h => Eq.subst (motive := fun w => w ∈ next 1) (Eq.symm h) (.head _)
               | false, h =>
                 Eq.subst (motive := fun w => w ∈ next 1) (Eq.symm h) (.tail _ (.head _)),
             fun (h : t ∈ [0, 2]) => match t, h with
               | _, .head _ => ⟨true, rfl⟩
               | _, .tail _ (.head _) => ⟨false, rfl⟩
               | _, .tail _ (.tail _ h) => nomatch h⟩
  | 2, _ => ⟨fun ⟨_, h⟩ => ListTests.mem_singleton_iff.mpr h,
             fun h => ⟨true, ListTests.mem_singleton_iff.mp h⟩⟩
  | _ + 3, _ => ⟨fun ⟨_, h⟩ => ListTests.mem_singleton_iff.mpr h,
                 fun h => ⟨true, ListTests.mem_singleton_iff.mp h⟩⟩

/-- Membership of `Kernel.Modal.Gfp` of the guarded step over all moves is decided at each state:
`Iteration.gfpDecidable` at the premises met by `region_mono`, the guard and `listed`, with the
guard decided by `Nat.decLt` and the successors listed by `steps_iff`. An instance in this
namespace only. -/
local instance boxDecidable (s : Nat) :
    Decidable (Kernel.Modal.Gfp (regionStep (Steps plant) safe) s) :=
  Iteration.gfpDecidable (region_mono (Steps plant) safe) (fun _ _ h => h.1) listed
    (fun y => Nat.decLt y 3)
    (regionStepDecidable (Steps plant) safe steps_iff (fun y => Nat.decLt y 3)) s

/-- **The box kernel, by evaluation.** State 0 is in `Kernel.Modal.Gfp` of the guarded step over
all moves, and states 1 and 2 are not. `decide` evaluates the region step's iterate from the guard
at the length of `[0, 1, 2]` (3) through `boxDecidable`, which carries it to the kernel by
`Iteration.gfpDecidable`, a definition that uses `Iteration.iter_iff_gfp`. It is the same verdict
as `zero_in_box_gfp` and `one_not_in_box_gfp`, reached by evaluation; those proofs carry the reason
(from 1 the move `false` leads to 2, and from 2 every move leads to 3). The list premise enters
only through the list's length; `Descent` is the case where no list holds the guard. -/
theorem box_kernel_computed :
    Kernel.Modal.Gfp (regionStep (Steps plant) safe) 0 ∧
      ¬ Kernel.Modal.Gfp (regionStep (Steps plant) safe) 1 ∧
      ¬ Kernel.Modal.Gfp (regionStep (Steps plant) safe) 2 := by decide

/-- Membership of the iterates of the step over all moves without the guard, started from the
guard, is decided at each state (`Iteration.iterDecidable`). An instance in this namespace only. -/
local instance unguardedDecidable (n s : Nat) :
    Decidable (Iteration.iter (regionStep (Steps plant) (fun _ => True)) safe n s) :=
  Iteration.iterDecidable (fun y => Nat.decLt y 3)
    (regionStepDecidable (Steps plant) (fun _ => True) steps_iff (fun _ => instDecidableTrue)) n s

/-- **The guard left out of the step.** Take the step over all moves with requirement true
everywhere, started from the guard, with the list `[0, 1, 2]`. The step is monotone, takes the
guard into itself, and the list holds every state of the guard. Yet not every class inside its own
step lies inside the guard: the class of all states holds 3. So the bound of
`Iteration.iter_iff_gfp_of_bounded` fails, and the conclusion fails with it, inside the guard:
state 1 is in the guard and in `Kernel.Modal.Gfp` of the step, and not in the iterate at the list's
length (3), by evaluation through `unguardedDecidable`. Taking the kernel within the guard does not
repair it. -/
theorem unguarded :
    Iteration.MonotoneStep (regionStep (Steps plant) (fun _ => True)) ∧
      (∀ y, regionStep (Steps plant) (fun _ => True) safe y → safe y) ∧
      (∀ x, safe x → x ∈ [0, 1, 2]) ∧
      ¬ (∀ K : Nat → Prop, (∀ y, K y → regionStep (Steps plant) (fun _ => True) K y) →
          ∀ y, K y → safe y) ∧
      (safe 1 ∧ Kernel.Modal.Gfp (regionStep (Steps plant) (fun _ => True)) 1 ∧
        ¬ Iteration.iter (regionStep (Steps plant) (fun _ => True)) safe [0, 1, 2].length 1) :=
  ⟨region_mono (Steps plant) (fun _ => True),
   fun y h => match y, h with
     | 0, _ => Nat.zero_lt_succ 2
     | 1, _ => Nat.succ_lt_succ (Nat.zero_lt_succ 1)
     | 2, h => absurd (h.2 3 ⟨true, rfl⟩) (Nat.lt_irrefl 3)
     | n + 3, h => h.2 (n + 3) ⟨true, rfl⟩,
   listed,
   fun bounded => Nat.lt_irrefl 3
     (bounded (fun _ => True) (fun _ _ => ⟨trivial, fun _ _ => trivial⟩) 3 trivial),
   Nat.succ_lt_succ (Nat.zero_lt_succ 1),
   ⟨fun _ => True, fun _ _ => ⟨trivial, fun _ _ => trivial⟩, trivial⟩,
   by decide⟩

/-- State 1 keeps the guard for three steps by a choice of moves, while some course from it leaves
the guard. -/
theorem one_viable_not_kernel :
    Viable plant safe [0, 1, 2].length 1 ∧ ¬ Viability.Kernel plant safe 1 :=
  ⟨(viable_iff_closed listed).mpr one_in_choice_gfp,
   fun kept => one_not_in_box_gfp (Viability.kernel_iff_gfp.mp kept)⟩

end OneMoveKeeps

/-! ## Without a list of the guard, no depth suffices -/

namespace Descent

/-- Each state steps to the one below it; state 0 has no step. -/
def plant : Process Nat Unit := ⟨fun s _ t => s = t + 1⟩

/-- With the guard "not 0", state `k + 1` is in iterate `k` of the guarded step, for every `k`. -/
theorem in_iterate : ∀ k : Nat,
    Iteration.iter (regionStep (Steps plant) (fun s => s ≠ 0)) (fun s => s ≠ 0) k (k + 1)
  | 0 => Naturals.succ_ne_zero 0
  | k + 1 => ⟨Naturals.succ_ne_zero (k + 1), fun _ ⟨_, step⟩ => Nat.succ.inj step ▸ in_iterate k⟩

/-- A class preserved by the guarded step holds 0 if it holds any state. -/
theorem reaches_zero {K : Nat → Prop}
    (post : Kernel.Modal.PostFixed
      (Kernel.Modal.guardBoxOp (Steps plant) (fun s => s ≠ 0)) K) :
    ∀ n, K n → K 0
  | 0, h => h
  | n + 1, h => reaches_zero post n ((post (n + 1) h).2 n ⟨(), rfl⟩)

/-- No state is in `Kernel.Modal.Gfp` of the guarded step: with the list premise of
`Iteration.iter_iff_gfp` dropped, its conclusion fails at every depth `k`, at state `k + 1`. -/
theorem not_in_gfp (n : Nat) :
    ¬ Kernel.Modal.Gfp (Kernel.Modal.guardBoxOp (Steps plant) (fun s => s ≠ 0)) n :=
  fun ⟨_, post, h⟩ => (post 0 (reaches_zero post n h)).1 rfl

end Descent

/-! ## Loss over a horizon -/

section Loss
open Iteration

universe u v

variable {S : Type u} {A : Type v}

/-- The guard fails or every enabled move has an outcome in the given class. -/
def loseStep {A : Type v} (P : Process S A) (guard X : S → Prop) (s : S) : Prop :=
  ¬ guard s ∨ ∀ a, Enabled P s a → ∃ t, P.step s a t ∧ X t

/-- For every n, a state in the n-th iterate of the losing step from the states where the guard
fails is not viable for n steps. -/
theorem not_viable_of_loss {S A : Type} {P : Process S A} {guard : S → Prop} :
    ∀ n s, iter (loseStep P guard) (fun y => ¬ guard y) n s → ¬ Viable P guard n s
  | 0, _, outside, inside => outside inside
  | _ + 1, _, .inl outside, kept => outside kept.1
  | n + 1, _, .inr replies, ⟨_, a, live, stays⟩ =>
    match replies a live with
    | ⟨t, step, lost⟩ => not_viable_of_loss n t lost (stays t step)

/-- If for every process on two states with one move and every guard, membership of false in
iterate 3 of the losing step from guard failure implies membership in iterate 2, every negation is
decided. -/
theorem lose_shortening_decides_negations
    (shortens : ∀ (P : Process Bool Unit) (guard : Bool → Prop),
      iter (loseStep P guard) (fun s => ¬ guard s) 3 false →
      iter (loseStep P guard) (fun s => ¬ guard s) 2 false) (q : Prop) : ¬ q ∨ ¬ ¬ q :=
  let P : Process Bool Unit := ⟨fun s _ t => match s with
    | false => t = true
    | true => q ∧ t = false⟩
  let guard : Bool → Prop := fun | false => True | true => ¬ q
  let L := iter (loseStep P guard) (fun s => ¬ guard s)
  have one (hq : q) : L 1 false :=
    .inr fun _ _ => ⟨true, rfl, fun no => no hq⟩
  have two : L 2 true :=
    .inr fun _ ⟨_, step⟩ => ⟨false, ⟨step.1, rfl⟩, one step.1⟩
  match shortens P guard (.inr fun _ _ => ⟨true, rfl, two⟩) with
  | .inl outside => False.elim (outside trivial)
  | .inr next => match next () ⟨true, rfl⟩ with
    | ⟨_, rfl, .inl nnq⟩ => .inr nnq
    | ⟨_, rfl, .inr replies⟩ => .inl fun hq =>
      match replies () ⟨false, hq, rfl⟩ with
      | ⟨_, ⟨_, rfl⟩, outside⟩ => outside trivial

/-- If for every process on three states with one move and the guard true everywhere, membership of
none in iterate 4 of the losing step from guard failure implies membership in iterate 3, every
proposition is decided. -/
theorem lose_shortening_decides
    (shortens : ∀ P : Process (Option Bool) Unit,
      iter (loseStep P (fun _ => True)) (fun _ => ¬ True) 4 none →
      iter (loseStep P (fun _ => True)) (fun _ => ¬ True) 3 none) (q : Prop) : q ∨ ¬ q :=
  let P : Process (Option Bool) Unit := ⟨fun s _ t => match s with
    | none => t = some false ∨ (q ∧ t = some true)
    | some false => q ∧ t = none
    | some true => False⟩
  let L := iter (loseStep P (fun _ => True)) (fun _ => ¬ True)
  have enabled : Enabled P none () := ⟨some false, .inl rfl⟩
  have dead : L 1 (some true) := .inr fun _ ⟨_, st⟩ => False.elim st
  have two (hq : q) : L 2 none := .inr fun _ _ => ⟨some true, .inr ⟨hq, rfl⟩, dead⟩
  have three : L 3 (some false) :=
    .inr fun _ ⟨_, step⟩ => ⟨none, ⟨step.1, rfl⟩, two step.1⟩
  have noOne (one : L 1 none) : False :=
    not_viable_of_loss 1 none one ⟨trivial, (), enabled, fun _ _ => trivial⟩
  match shortens P (.inr fun _ _ => ⟨some false, .inl rfl, three⟩) with
  | .inl no => False.elim (no trivial)
  | .inr replies => match replies () enabled with
    | ⟨_, .inr ⟨hq, _⟩, _⟩ => .inl hq
    | ⟨_, .inl rfl, middle⟩ => .inr fun hq =>
      middle.elim (fun no => no trivial) fun next =>
        match next () ⟨none, hq, rfl⟩ with
        | ⟨_, ⟨_, rfl⟩, one⟩ => noOne one

variable {P : Process S A} {guard X : S → Prop}

/-- The guard fails, or each move is disabled or has an outcome in the given class. -/
def lostStep (P : Process S A) (guard X : S → Prop) (s : S) : Prop :=
  ¬ guard s ∨ ∀ a, ¬ Enabled P s a ∨ ∃ t, P.step s a t ∧ X t

/-- The disjunctive loss step is monotone in the predicate allowed for losing outcomes. -/
theorem lost_mono : MonotoneStep (lostStep P guard) :=
  fun sub _ h => h.imp id fun each a => (each a).imp id fun ⟨t, st, lost⟩ => ⟨t, st, sub t lost⟩

/-- Failure of the guard suffices for a loss step from the failed guard. -/
theorem lost_start (s : S) : ¬ guard s → lostStep P guard (fun t => ¬ guard t) s := Or.inl

/-- A disjunctive loss step implies a loss step for the same process, guard and input predicate. -/
theorem lost_implies_lose {s : S} : lostStep P guard X s → loseStep P guard X s :=
  fun h => h.imp id fun each a live => (each a).elim (fun no => False.elim (no live)) id

/-- When enabling is decided at each state and move, the two loss steps agree. -/
theorem lost_iff_lose (decided : ∀ s a, Enabled P s a ∨ ¬ Enabled P s a) {s : S} :
    lostStep P guard X s ↔ loseStep P guard X s :=
  ⟨lost_implies_lose, fun h => h.imp id fun each a => (decided s a).elim
    (fun live => .inr (each a live)) Or.inl⟩

local notation "L" => iter (lostStep P guard) (fun s => ¬ guard s)

/-- For every n, membership in iterate n of the disjunctive loss step from guard failure excludes
viability for n steps. -/
theorem lost_not_viable {S A : Type} {P : Process S A} {guard : S → Prop} : ∀ n s,
    iter (lostStep P guard) (fun t => ¬ guard t) n s → ¬ Viable P guard n s
  | 0, _, no => no
  | n + 1, _, lost => fun ⟨safe, a, live, keeps⟩ => (lost_implies_lose lost).elim
    (fun no => no safe) fun each => match each a live with
    | ⟨t, st, bad⟩ => lost_not_viable n t bad (keeps t st)

/-- If every move is listed, the disjunctive loss step commutes with every proposition. -/
theorem lost_commutes {moves : List A} (everyMove : ∀ a, a ∈ moves) (G : Prop) :
    CommutesWithImplication (lostStep P guard) G :=
  fun W s h finish => h.elim (fun no => finish (.inl no)) fun each =>
    gather_listed (D := fun a => ¬ Enabled P s a ∨ ∃ t, P.step s a t ∧ W t) moves
      (fun a _ give => (each a).elim (fun no => give (.inl no))
        fun ⟨t, st, k⟩ => k fun w => give (.inr ⟨t, st, w⟩))
      (fun answers => finish (.inr fun a => answers a (everyMove a)))

/-- If every state and move is listed, disjunctive loss from guard failure one step past the
state-list length implies loss at that length. -/
theorem lost_shortens {all : List S} (every : ∀ s, s ∈ all) {moves : List A}
    (everyMove : ∀ a, a ∈ moves) {y : S} : L (all.length + 1) y → L all.length y :=
  iter_shortens lost_mono lost_start (lost_commutes everyMove _) (fun z _ => every z)

/-- Suppose disjunctive loss from guard failure shortens at none at the length of every exhaustive
list, for every three-state process with natural-number moves and an everywhere-true guard. If each
p a or q holds, then all p a hold or q holds. -/
theorem lost_shortening_distributes
    (shortens : ∀ (P : Process (Option Bool) Nat) (all : List (Option Bool)), (∀ z, z ∈ all) →
      let levels := iter (lostStep P (fun _ => True)) (fun _ => ¬ True)
      levels (all.length + 1) none → levels all.length none)
    (p : Nat → Prop) (q : Prop) (each : ∀ a, p a ∨ q) : (∀ a, p a) ∨ q :=
  let P : Process (Option Bool) Nat := ⟨fun s a t => match s with
    | none => t = some false ∨ (q ∧ t = some true)
    | some false => (p a ∧ t = some true) ∨ (q ∧ t = none)
    | some true => False⟩
  let loss := iter (lostStep P (fun _ => True)) (fun _ => ¬ True)
  have rootLive (a : Nat) : Enabled P none a := ⟨some false, .inl rfl⟩
  have midLive (a : Nat) : Enabled P (some false) a := (each a).elim
    (fun hp => ⟨some true, .inl ⟨hp, rfl⟩⟩) (fun hq => ⟨none, .inr ⟨hq, rfl⟩⟩)
  have dead : loss 1 (some true) := .inr fun _ => .inl fun ⟨_, st⟩ => st
  have viaQ (hq : q) : loss 2 none := .inr fun _ => .inr ⟨some true, .inr ⟨hq, rfl⟩, dead⟩
  have middle : loss 3 (some false) := .inr fun a => .inr ((each a).elim
    (fun hp => ⟨some true, .inl ⟨hp, rfl⟩, iter_succ lost_mono lost_start 1 _ dead⟩)
    (fun hq => ⟨none, .inr ⟨hq, rfl⟩, viaQ hq⟩))
  have four : loss 4 none := .inr fun _ => .inr ⟨some false, .inl rfl, middle⟩
  have cover : ∀ z, z ∈ [none, some false, some true]
    | none => .head _
    | some false => .tail _ (.head _)
    | some true => .tail _ (.tail _ (.head _))
  have noOne (h : loss 1 none) : False :=
    lost_not_viable 1 none h ⟨trivial, 0, rootLive 0, fun _ _ => trivial⟩
  match (lost_implies_lose (shortens P _ cover four)).elim (fun no => False.elim (no trivial))
      (fun replies => replies 0 (rootLive 0)) with
  | ⟨_, .inr ⟨hq, _⟩, _⟩ => .inr hq
  | ⟨_, .inl rfl, two⟩ => .inl fun a =>
    (lost_implies_lose two).elim (fun no => False.elim (no trivial)) fun replies =>
      match replies a (midLive a) with
      | ⟨_, .inl ⟨hp, _⟩, _⟩ => hp
      | ⟨_, .inr ⟨_, rfl⟩, one⟩ => False.elim (noOne one)

/-- Distribution of a common disjunct over all natural numbers implies the limited
principle of omniscience for Boolean sequences. -/
theorem lpo_of_distributes
    (distribute : ∀ (p : Nat → Prop) (q : Prop), (∀ n, p n ∨ q) → (∀ n, p n) ∨ q) :
    ∀ f : Nat → Bool, (∃ n, f n = true) ∨ ∀ n, f n = false :=
  fun f => (distribute (fun n => f n = false) (∃ n, f n = true) (fun n =>
    match eq : f n with
    | false => .inl eq
    | true => .inr ⟨n, eq⟩)).elim Or.inr Or.inl
end Loss

/-! ## Deterministic laws and values -/

/-- The guard kept for `n` steps under a law with free moves. -/
def DViable (next : S → A → S) : Nat → S → Prop
  | 0, s => guard s
  | n + 1, s => guard s ∧ ∃ a, DViable next n (next s a)

/-- A move after which the law keeps the guard `n` more steps. -/
def DAllowed (next : S → A → S) (n : Nat) (s : S) (a : A) : Prop :=
  DViable guard next n (next s a)

/-- The return of a choice of moves over `n` steps; the choice depends on the steps left and the
configuration. -/
def Return (next : S → A → S) (reward : S → A → Int) (policy : Nat → S → A) : Nat → S → Int
  | 0, _ => 0
  | n + 1, s => reward s (policy n s) + Return next reward policy n (next s (policy n s))

/-- A choice of moves stays within the guard over `n` steps. -/
def PathSafe (next : S → A → S) (policy : Nat → S → A) : Nat → S → Prop
  | 0, s => guard s
  | n + 1, s => guard s ∧ PathSafe next policy n (next s (policy n s))

/-- Values certified step by step within the guard: zero at the end, and at each configuration
keeping the guard, attained by an allowed move and bounding every allowed one. -/
def Bellman (next : S → A → S) (reward : S → A → Int) (V : Nat → S → Int) : Prop :=
  (∀ s, V 0 s = 0) ∧ ∀ n s, DViable guard next (n + 1) s →
    (∃ a, DAllowed guard next n s a ∧ V (n + 1) s = reward s a + V n (next s a)) ∧
    (∀ a, DAllowed guard next n s a → reward s a + V n (next s a) ≤ V (n + 1) s)

/-- **A choice of moves staying within the guard shows its start keeps it.** -/
theorem pathSafe_dViable (next : S → A → S) (policy : Nat → S → A) :
    ∀ n s, PathSafe guard next policy n s → DViable guard next n s
  | 0, _, h => h
  | n + 1, s, h => ⟨h.1, policy n s, pathSafe_dViable next policy n _ h.2⟩

/-- **Under certified values, every choice staying within the guard returns at most the
value.** -/
theorem bellman_bounds_safe (next : S → A → S) (reward : S → A → Int) (V : Nat → S → Int)
    (bellman : Bellman guard next reward V) (policy : Nat → S → A) :
    ∀ n s, PathSafe guard next policy n s → Return next reward policy n s ≤ V n s
  | 0, s, _ => (bellman.1 s).symm ▸ le_refl 0
  | n + 1, s, safe =>
    have viable := pathSafe_dViable guard next policy (n + 1) s safe
    have allowed := pathSafe_dViable guard next policy n _ safe.2
    have bound := (bellman.2 n s viable).2 (policy n s) allowed
    have tail := bellman_bounds_safe next reward V bellman policy n _ safe.2
    le_trans (add_le_add_left tail (reward s (policy n s))) bound

/-- **A choice best by the score with acceptance among the moves after which the law keeps the
guard, at every configuration keeping it, stays within the guard and returns exactly the
value.** -/
theorem recomputed_composition (next : S → A → S) (reward : S → A → Int) (V : Nat → S → Int)
    (bellman : Bellman guard next reward V) (lift : Int) (positive : 0 < lift)
    (choose : Nat → S → A × Bool)
    (optimal : ∀ n s, DViable guard next (n + 1) s →
      Best (fun x : A × Bool => DAllowed guard next n s x.1)
        (AcceptScore (fun a => reward s a + V n (next s a)) lift) (choose n s)) :
    ∀ n s, DViable guard next n s →
      PathSafe guard next (fun k t => (choose k t).1) n s ∧
      Return next reward (fun k t => (choose k t).1) n s = V n s
  | 0, s, hs => ⟨hs, (bellman.1 s).symm⟩
  | n + 1, s, hs =>
    match (acceptance_factorization (DAllowed guard next n s)
        (fun a => reward s a + V n (next s a)) lift positive (choose n s)).mp (optimal n s hs) with
    | ⟨_, chosenAllowed, best⟩ =>
      have tail := recomputed_composition next reward V bellman lift positive choose optimal n _
        chosenAllowed
      match (bellman.2 n s hs).1 with
      | ⟨a, ha, attained⟩ =>
        have upper := (bellman.2 n s hs).2 (choose n s).1 chosenAllowed
        have lower := best a ha
        ⟨⟨hs.1, tail.1⟩, by
          show reward s (choose n s).1 + Return next reward (fun k t => (choose k t).1) n
            (next s (choose n s).1) = V (n + 1) s
          rw [tail.2]
          exact le_antisymm upper (attained ▸ lower)⟩

/-- **Such a choice accepts at every configuration keeping the guard.** -/
theorem recomputed_choice_accepts (next : S → A → S) (reward : S → A → Int)
    (V : Nat → S → Int) (lift : Int) (positive : 0 < lift)
    (choose : Nat → S → A × Bool) (n : Nat) (s : S)
    (optimal : Best (fun x : A × Bool => DAllowed guard next n s x.1)
      (AcceptScore (fun a => reward s a + V n (next s a)) lift) (choose n s)) :
    (choose n s).2 = true :=
  ((acceptance_factorization (DAllowed guard next n s)
    (fun a => reward s a + V n (next s a)) lift positive (choose n s)).mp optimal).1

/-- **Keeping the guard under a law with free moves is keeping it in the law's process.** -/
theorem dViable_iff (next : S → A → S) :
    ∀ n s, DViable guard next n s ↔ Viable (Viability.disturbed next fun _ => True) guard n s
  | 0, _ => Iff.rfl
  | n + 1, s =>
    ⟨fun ⟨within, a, kept⟩ => ⟨within, a, ⟨next s a, trivial, rfl⟩,
        fun _ ⟨_, lands⟩ => lands ▸ (dViable_iff next n (next s a)).mp kept⟩,
     fun ⟨within, a, _, all⟩ => ⟨within, a, (dViable_iff next n (next s a)).mpr
        (all (next s a) ⟨trivial, rfl⟩)⟩⟩

/-- **The course of a choice staying within the guard shows its start keeps the guard in the
law's process.** -/
theorem safe_path_viable (next : S → A → S) (policy : Nat → S → A) (n : Nat) (s : S)
    (safe : PathSafe guard next policy n s) :
    Viable (Viability.disturbed next fun _ => True) guard n s :=
  (dViable_iff guard next n s).mp (pathSafe_dViable guard next policy n s safe)

/-- A trace of a process every configuration of which is within the guard. -/
inductive Kept : S → List A → S → Prop where
  | nil {s : S} : guard s → Kept s [] s
  | cons {s m t : S} {a : A} {as : List A} :
      guard s → P.step s a m → Kept m as t → Kept s (a :: as) t

variable {P guard} in
/-- **A course kept within the guard is a trace of the process.** -/
theorem Kept.trace {s t : S} {as : List A} : Kept P guard s as t → Trace P s as t
  | .nil _ => .nil _
  | .cons _ st rest => .cons st rest.trace

variable {P guard} in
/-- A course kept within the guard begins within it. -/
theorem Kept.start {s t : S} {as : List A} : Kept P guard s as t → guard s
  | .nil within => within
  | .cons within _ _ => within

/-- The moves of a choice of moves over `n` steps under a law. -/
def moves (next : S → A → S) (policy : Nat → S → A) : Nat → S → List A
  | 0, _ => []
  | n + 1, s => policy n s :: moves next policy n (next s (policy n s))

/-- Where those `n` moves end. -/
def last (next : S → A → S) (policy : Nat → S → A) : Nat → S → S
  | 0, s => s
  | n + 1, s => last next policy n (next s (policy n s))

/-- **A choice stays within the guard over `n` steps exactly when its course is a trace of the
law's process kept within the guard.** -/
theorem pathSafe_iff (next : S → A → S) (policy : Nat → S → A) :
    ∀ n s, PathSafe guard next policy n s ↔
      Kept (Viability.disturbed next fun _ => True) guard s (moves next policy n s)
        (last next policy n s)
  | 0, _ => ⟨fun within => .nil within, fun | .nil within => within⟩
  | n + 1, _ =>
    ⟨fun ⟨within, rest⟩ => .cons within ⟨trivial, rfl⟩ ((pathSafe_iff next policy n _).mp rest),
     fun | .cons within ⟨_, rfl⟩ rest => ⟨within, (pathSafe_iff next policy n _).mpr rest⟩⟩

/-- **Every choice whose course is a trace kept within the guard returns at most the certified
value.** -/
theorem kept_return_le (next : S → A → S) {reward : S → A → Int} {V : Nat → S → Int}
    (bellman : Bellman guard next reward V) (policy : Nat → S → A) {n : Nat} {s : S}
    (kept : Kept (Viability.disturbed next fun _ => True) guard s (moves next policy n s)
      (last next policy n s)) :
    Return next reward policy n s ≤ V n s :=
  bellman_bounds_safe guard next reward V bellman policy n s
    ((pathSafe_iff guard next policy n s).mpr kept)

/-- **From every configuration keeping the guard in the law's process, the recomputed choice's
course is a trace kept within the guard returning exactly the value.** -/
theorem recomputed_kept (next : S → A → S) {reward : S → A → Int} {V : Nat → S → Int}
    (bellman : Bellman guard next reward V) {lift : Int} (positive : 0 < lift)
    (choose : Nat → S → A × Bool)
    (optimal : ∀ n s, DViable guard next (n + 1) s →
      Best (fun x : A × Bool => DAllowed guard next n s x.1)
        (AcceptScore (fun a => reward s a + V n (next s a)) lift) (choose n s))
    {n : Nat} {s : S} (viable : Viable (Viability.disturbed next fun _ => True) guard n s) :
    Kept (Viability.disturbed next fun _ => True) guard s
        (moves next (fun k t => (choose k t).1) n s) (last next (fun k t => (choose k t).1) n s) ∧
      Return next reward (fun k t => (choose k t).1) n s = V n s :=
  match recomputed_composition guard next reward V bellman lift positive choose optimal
      n s ((dViable_iff guard next n s).mpr viable) with
  | ⟨safe, value⟩ => ⟨(pathSafe_iff guard next _ n s).mp safe, value⟩

/-- **A choice best by the score with acceptance among the moves after which the law's process
keeps the guard accepts.** -/
theorem recomputed_accepts (next : S → A → S) {reward : S → A → Int} {V : Nat → S → Int}
    {lift : Int} (positive : 0 < lift) (choose : Nat → S → A × Bool) {n : Nat} {s : S}
    (best : Best
      (fun x : A × Bool => Viable (Viability.disturbed next fun _ => True) guard n (next s x.1))
      (AcceptScore (fun a => reward s a + V n (next s a)) lift) (choose n s)) :
    (choose n s).2 = true :=
  recomputed_choice_accepts guard next reward V lift positive choose n s
    ⟨(dViable_iff guard next n _).mpr best.1,
     fun x allowed => best.2 x ((dViable_iff guard next n _).mp allowed)⟩

/-! ## Choosing from readings -/

/-- **A reading no configuration gives, with no move at all, leaves a common response without a
choice from readings**: with no configuration and no move, choice over the one reading holds, the reading is
given by no configuration, a response common over the sameness exists vacuously, and the reading
has no move. -/
theorem ungiven_reading_not_uniform :
    Viability.ChoiceOver Unit Empty ∧ ¬ (∀ o : Unit, ∃ s : Empty, (fun _ => ()) s = o) ∧
      (∃ J, «共应» (fun s s' : Empty => (fun _ => ()) s = (fun _ => ()) s')
        (fun (_ : Empty) (_ : Empty) => True) J) ∧
      ¬ UniformPolicy (A := Empty) (fun _ : Empty => ()) (fun _ _ => True) :=
  ⟨(fun _ each => match each () with | ⟨a, _⟩ => nomatch a),
   (fun given => match given () with | ⟨s, _⟩ => nomatch s),
   ⟨fun _ _ => True, fun _ _ _ => trivial, (fun s => nomatch s), fun _ _ _ _ _ => trivial⟩,
   fun ⟨policy, _⟩ => nomatch policy ()⟩

/-- **Moves good configuration by configuration need not be a choice from readings**: a choice from
the one reading would give a response common over everything, which the core's
`«共应之例».EachNotCommon` excludes. -/
theorem statewise_not_uniform :
    (∀ s : Bool, ∃ a : Bool, a = s) ∧
    ¬ UniformPolicy (fun _ : Bool => ()) (fun s a : Bool => a = s) :=
  ⟨«共应之例».EachNotCommon.each,
   fun ⟨policy, valid⟩ => «共应之例».EachNotCommon.none
     ⟨_, «共应之细» (fun _ _ _ => rfl)
       («依读而应则共应» (fun _ : Bool => ()) «共应之例».EachNotCommon.G policy valid)⟩⟩

/-- **A reading telling the configurations apart restores a choice.** -/
theorem discriminating_reading_uniform :
    UniformPolicy (fun s : Bool => s) (fun s a : Bool => a = s) := ⟨id, fun _ => rfl⟩

/-- **A choice from readings survives every finer reading.** -/
theorem uniform_finer {O R : Type} (coarse : S → O) (fine : S → R) (forget : R → O)
    (compatible : ∀ s, forget (fine s) = coarse s) (good : S → A → Prop)
    (h : UniformPolicy coarse good) : UniformPolicy fine good :=
  match h with
  | ⟨policy, valid⟩ => ⟨fun p => policy (forget p), fun s => by
      show good s (policy (forget (fine s)))
      rw [compatible s]
      exact valid s⟩

/-- **A choice of admissible moves from a reading keeps the guard one step further from every
configuration within it.** -/
theorem uniform_viable {O : Type} {read : S → O} {n : Nat}
    (uniform : UniformPolicy read (Admissible P guard n)) {s : S} (within : guard s) :
    Viable P guard (n + 1) s :=
  match uniform with
  | ⟨choice, admissible⟩ => ⟨within, choice (read s), admissible s⟩

/-- **Admissible moves can be chosen from a reading exactly where each reading has one move
admissible at every configuration giving it**, given choice over the readings. -/
theorem uniform_iff {O : Type} (choice : Viability.ChoiceOver O A) (read : S → O) (n : Nat) :
    UniformPolicy read (Admissible P guard n) ↔
      ∀ o, ∃ a, ∀ s, read s = o → Admissible P guard n s a :=
  uniform_policy_iff_fiber_feasible choice read (Admissible P guard n)

/-! ## Coverage and handoff -/

/-- Every required item is available. -/
def Covers {I : Type} (required available : I → Prop) : Prop :=
  ∀ i, required i → available i

/-- **An empty catalogue of requirements covers vacuously, hiding loss.** -/
theorem empty_requirement_hides_loss :
    Covers (fun _ : Unit => False) (fun _ => False) ∧
    ¬ Covers (fun _ : Unit => True) (fun _ => False) :=
  ⟨fun _ h => h, fun h => h () trivial⟩

/-- **Coverage transports along a translation retaining the old requirements.** -/
theorem coverage_transports {I J : Type}
    (old : I → Prop) (new available : J → Prop) (translate : I → J)
    (retained : ∀ i, old i → new (translate i)) (coverage : Covers new available) :
    ∀ i, old i → available (translate i) := fun i hi => coverage _ (retained i hi)

/-- Access through the old or the new route. -/
def RouteAccess (s : Bool × Bool) : Prop := s.1 = true ∨ s.2 = true

/-- Access at every point of a course. -/
def PrefixAccess (trace : List (Bool × Bool)) : Prop := ∀ s, s ∈ trace → RouteAccess s

/-- **Access at the endpoints of a route replacement can hide a gap.** -/
theorem endpoint_access_hides_gap :
    RouteAccess (true, false) ∧ RouteAccess (false, true) ∧
    ¬ PrefixAccess [(true, false), (false, false), (false, true)] :=
  ⟨.inl rfl, .inr rfl, fun h => match h (false, false) (.tail _ (.head _)) with
    | .inl e => nomatch e
    | .inr e => nomatch e⟩

/-- **An overlapping handoff keeps access throughout.** -/
theorem overlapping_handoff_keeps_access :
    PrefixAccess [(true, false), (true, true), (false, true)] :=
  fun s m => match s, m with
    | _, .head _ => .inl rfl
    | _, .tail _ (.head _) => .inl rfl
    | _, .tail _ (.tail _ (.head _)) => .inr rfl

/-- **The old route may be retired: keeping access is not freezing a route.** -/
theorem route_retirement_allowed : RouteAccess (false, true) ∧ (false, true).1 ≠ true :=
  ⟨.inr rfl, fun e => nomatch e⟩

end GuardHorizon

end Becoming
