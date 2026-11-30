import Becoming.RequisiteVariety
import Becoming.BlanketCouplings
import Becoming.Readout
import Becoming.Experiment

/-!
# The internal model: a regulator whose sensed value stays fixed runs by itself (`Becoming.InternalModel`)

`Becoming.RequisiteVariety` already reads `model_of_held` with `model_steps` as a deterministic,
possibilistic form of the necessity half of the internal model principle (Francis and Wonham 1976):
see the readings in its header. This module adds five things to that reading, on a blanketed law
(`Blanket.Blanketed`), where the internal and active parts never read the external part.

* **The frozen map** (`frozen`, `held_runs_frozen`). Where the sensed value stays at `o` from step
  `1`, for whatever reason (`HeldAt b o x` says nothing of why), the regulator's parts
  (`BlanketCouplings.agentParts`) at step `1 + k` are the `k`-th iterate of one map `frozen b o`
  that reads nothing of the world. It holds from step `1`, not from step `0`
  (`not_frozen_from_zero`).
* **Blindness** (`agree_until_sensed_leaves`, `held_blind`, `differs_after_sensed_leaves`,
  `first_differs_one_after`). Two regulators agreeing at step `1` agree at step `1 + n` while both
  sense `o` at steps `1` to `n`: `Blanket.Blanketed.agent_through_sensory` re-indexed, which needs
  only equal sensed values. Two held regulators agreeing at step `1` agree forever, with no premise
  on their worlds. So a change in the world reaches the regulator no earlier than one step after a
  sensed value leaves `o`, and `first_differs_one_after` shows it can reach it exactly then, at every
  step.
* **Return and eventual periodicity** (`world_of_frozen`, `world_returns`, `world_period`,
  `listed_world_eventually_periodic`). Under `Detects` and holding, equal iterates of the frozen
  regulator give equal world parts (through `model_of_held`); a return of the frozen regulator is a
  return of the world from the same step. A regulator whose parts lie in lists `is` and `as` at the
  first `is.length * as.length + 1` held steps holds only a world that is eventually periodic, with
  start and period bounded by `is.length * as.length`. `unreturning_needs_unlisted_agent` is the case
  of a world that never returns (checked by an `example` against its stated type).
* **The internal-model square** (`frozen_reading_steps`, `frozen_reading_square`,
  `frozen_reading_carried`, `exosystem_square`). The world read through the frozen orbit
  (`FrozenReading`, a `Readout.Reading`) is single-valued (`frozen_reading_single`, through
  `Readout.reading_single_iff`). Under holding the reading is carried from `(r, e)` to
  `(frozen b o r, b.nextExternal o r.2 e)`, and under `Detects` too, whatever world part the reading
  gives at `frozen b o r` is that one: the regulator's step read through the model is the world's
  step. Where the world steps by itself (`nextExternal s a e = α e`) the reading's graph is an
  `Invariant` of the product law, and the square is `e' = α e` (`exosystem_square`).
* **The model as a function, where the regulator is listed** (`listedModel`,
  `listed_model_decodes`, `listed_model_factors`). With the regulator's parts listed on the window
  and equality on `I` and `A` decided, the frozen orbit takes every value at a step within the
  window, so a search of those steps decodes the world with no choice: `listedModel` gives the
  world's part at every step `1 + k` from the `k`-th frozen iterate. Where the world steps by
  itself, the regulator's law on the states it reaches factors through this model into the world's
  law (`Experiment`'s `FactorsThrough`); off the orbit nothing is claimed.

**Standing.** Short compositions on `Blanket` and `RequisiteVariety`. `held_runs_frozen` is an
induction with `Law.orbit_add`; `agree_until_sensed_leaves` is one call of
`Blanket.Blanketed.agent_through_sensory`; `world_of_frozen` is one call of `model_of_held`;
`listed_orbit_returns` calls the stock pigeonhole `revisits_within`, and
`listed_world_eventually_periodic` adds `world_returns`; `listed_model_decodes` is a search by
decided equality (`search`, `decoder_reads`) with `orbit_below` and `world_of_frozen`; `frozen_reading_single` calls `Readout.reading_single_iff`. `model_steps` is not
called: its third conjunct, at one course and one step, is the step's definition with holding, and
it carries a `Detects` premise that `frozen_reading_steps` does not need; the single-valuedness the
square needs comes from `model_of_held` through `world_of_frozen`. Witnesses: `not_frozen_from_zero`,
`first_differs_one_after`, `holding_sensed_needed`; tests at `RequisiteVariety.Ramp` and at a
listed regulator (`Follower`) by `rfl`. Every
declaration has an empty axiom report.

**Readings** [AI reading]. The frozen map makes the stock reading literal: where the blanket detects
the world, a regulator whose sensed value stays at `o` generates the world's course from its own dynamics, the world's parts a reading
of its frozen orbit. Not the linear, structurally stable statement of Francis and Wonham, and no
robustness is proved. Blindness reads on alignment: a regulator whose sensed value stays fixed
receives nothing through its sensors, so where the world changes its law, the regulator has no
signal until a sensed value leaves `o`. Whether an actual regulator meets these premises is not
claimed.

**Not proved here.** The sufficiency half of the principle; robustness under perturbation of the
law; a model as a function on the regulator's states where the regulator is not listed (the
relation is single-valued on the reached orbit; where the regulator is listed and equality is
decided, `listedModel` is a function with no choice; for an unlisted regulator the module
constructs no function in general, since a search needs a bound on the step at which each state is
first reached, which listing supplies, though for a particular law one may be given by hand, as
`Ramp`'s internal part is); linear systems.

**Since proved, in `Becoming.InternalModelSufficiency`.** The sufficiency half: a start whose
sensed value is `o` and whose world part is a model's value, where the model commutes with the
world's step and keeps the sensed value along the frozen orbit, holds `o` (`holds_of_model_along`).
With it an equivalence: for a detecting blanket whose regulator parts are listed on the window with
decided equality, holding from step one is carrying such a model from step one
(`held_iff_model_from_one`). And the reason for the list: a model as a function for every held,
detecting regulator with decided equality of its parts gives the limited principle of omniscience
(`lpo_of_held_extension`). Outside the core, `LinearInternalModel` has a linear form under exact
regulation on one course. Robustness is proved in neither.
-/

namespace Becoming

namespace InternalModel

open Generative Blanket RequisiteVariety BlanketCouplings

variable {I S A E : Type}

/-! ## 1. The frozen regulator -/

/-- **The regulator's own step with the sensed value fixed at `o`**: the internal and active parts
move as they would from the sensed value `o`. It reads nothing of the external part. -/
def frozen (b : Blanketed I S A E) (o : S) (r : I × A) : I × A :=
  (b.nextInternal r.1 o r.2, b.nextActive r.1 o r.2)

/-- At a configuration whose sensed value is `o`, the step moves the regulator's parts by
`frozen b o`. -/
theorem step_agentParts (b : Blanketed I S A E) {o : S} {x : Parts I S A E}
    (sensed : x.sensory = o) : agentParts (b.step x) = frozen b o (agentParts x) :=
  congrArg (fun s => (b.nextInternal x.internal s x.active, b.nextActive x.internal s x.active))
    sensed

/-- A course whose sensed value is `o` at every step, the start included, moves its regulator's
parts along the orbit of `frozen b o`. -/
theorem runs_frozen_of_sensed (b : Blanketed I S A E) {o : S} {z : Parts I S A E}
    (sensed : ∀ n, (b.course z n).sensory = o) :
    ∀ k, agentParts (b.course z k) = Law.orbit (frozen b o) (agentParts z) k
  | 0 => rfl
  | k + 1 => (step_agentParts b (sensed k)).trans
      (congrArg (frozen b o) (runs_frozen_of_sensed b sensed k))

/-- A course holding the sensed value at `o` has, from step `1` on, the sensed value `o` at every
step. -/
theorem sensed_from_one (b : Blanketed I S A E) {o : S} {x : Parts I S A E}
    (held : HeldAt b o x) : ∀ n, (b.course (b.course x 1) n).sensory = o
  | 0 => held 0
  | n + 1 => held_from b held 1 n

/-- Step `1 + t` is step `t + 1`. -/
theorem course_one_add (b : Blanketed I S A E) (x : Parts I S A E) (t : Nat) :
    b.course x (1 + t) = b.course x (t + 1) :=
  congrArg (b.course x) (Nat.add_comm 1 t)

/-- **The held regulator runs frozen.** Under `HeldAt b o x`, the regulator's parts at step `1 + k`
are the `k`-th iterate of `frozen b o` on its parts at step `1`, for every `k`. It holds from step
`1` on; the step from `0` reads the start's sensed value, which need not be `o`
(`not_frozen_from_zero`). -/
theorem held_runs_frozen (b : Blanketed I S A E) {o : S} {x : Parts I S A E}
    (held : HeldAt b o x) (k : Nat) :
    agentParts (b.course x (1 + k)) = Law.orbit (frozen b o) (agentParts (b.course x 1)) k :=
  (congrArg agentParts (Law.orbit_add b.step x 1 k)).trans
    (runs_frozen_of_sensed b (sensed_from_one b held) k)

/-- A one-state regulator whose active part copies the sensed value, beside a sensory part that
reads `false` whatever it is given. -/
def settle : Blanketed Unit Bool Bool Unit where
  nextInternal := fun _ _ _ => ()
  nextSensory := fun _ _ _ => false
  nextActive := fun _ s _ => s
  nextExternal := fun _ _ _ => ()

/-- **The frozen run starts at step `1`, not `0`.** On `settle` from a start sensing `true`, the
sensed value is held at `false`, and the regulator's parts at step `1` are not the first iterate of
`frozen settle false` on its parts at step `0`. -/
theorem not_frozen_from_zero :
    HeldAt settle false ⟨(), true, false, ()⟩ ∧
      agentParts (settle.course ⟨(), true, false, ()⟩ 1) ≠
        Law.orbit (frozen settle false) (agentParts (⟨(), true, false, ()⟩ : Parts Unit Bool Bool Unit)) 1 :=
  ⟨fun _ => rfl, fun same => nomatch (congrArg Prod.snd same : true = false)⟩

/-! ## 2. Blindness -/

/-- **Agreement while both sense `o`.** Two courses whose regulators' parts agree at step `1`, and
whose sensed values are both `o` at the steps `1 + k` for `k < n` (the steps `1` to `n`), have
regulators' parts that agree at step `1 + n`; the sensed value at `1 + n` is not used. Equal sensed
values suffice for the proof: this is `Blanket.Blanketed.agent_through_sensory` from step `1`,
stated at `o`. -/
theorem agree_until_sensed_leaves (b : Blanketed I S A E) {o : S} {x y : Parts I S A E}
    (start : agentParts (b.course x 1) = agentParts (b.course y 1)) (n : Nat)
    (sensed : ∀ k, k < n → (b.course x (1 + k)).sensory = o ∧ (b.course y (1 + k)).sensory = o) :
    agentParts (b.course x (1 + n)) = agentParts (b.course y (1 + n)) :=
  match b.agent_through_sensory (x := b.course x 1) (y := b.course y 1)
      (congrArg Prod.fst start) (congrArg Prod.snd start) n
      (fun k lt => (congrArg Parts.sensory (Law.orbit_add b.step x 1 k)).symm.trans
        ((sensed k lt).1.trans ((sensed k lt).2.symm.trans
          (congrArg Parts.sensory (Law.orbit_add b.step y 1 k))))) with
  | ⟨internal, active⟩ =>
    (congrArg agentParts (Law.orbit_add b.step x 1 n)).trans
      ((show ((b.course (b.course x 1) n).internal, (b.course (b.course x 1) n).active) =
            ((b.course (b.course y 1) n).internal, (b.course (b.course y 1) n).active) from
          congr (congrArg Prod.mk internal) active).trans
        (congrArg agentParts (Law.orbit_add b.step y 1 n)).symm)

/-- **Held regulators are blind.** Two courses holding the sensed value at `o`, whose regulators'
parts agree at step `1`, have regulators' parts that agree at every step `1 + k`. No premise is put
on their worlds, and `Detects` is not assumed. `agree_until_sensed_leaves` at every `k`. -/
theorem held_blind (b : Blanketed I S A E) {o : S} {x y : Parts I S A E}
    (heldX : HeldAt b o x) (heldY : HeldAt b o y)
    (start : agentParts (b.course x 1) = agentParts (b.course y 1)) (k : Nat) :
    agentParts (b.course x (1 + k)) = agentParts (b.course y (1 + k)) :=
  agree_until_sensed_leaves b start k fun j _ =>
    ⟨(congrArg Parts.sensory (course_one_add b x j)).trans (heldX j),
     (congrArg Parts.sensory (course_one_add b y j)).trans (heldY j)⟩

/-- **A change in the world reaches the regulator no earlier than through a sensed value that leaves
`o`.** Where two courses' regulators' parts agree at step `1` and differ at step `1 + n`, it is not
the case that both courses sense `o` at every step from `1` to `n`. -/
theorem differs_after_sensed_leaves (b : Blanketed I S A E) {o : S} {x y : Parts I S A E}
    (start : agentParts (b.course x 1) = agentParts (b.course y 1)) (n : Nat)
    (differ : agentParts (b.course x (1 + n)) ≠ agentParts (b.course y (1 + n))) :
    ¬ ∀ k, k < n → (b.course x (1 + k)).sensory = o ∧ (b.course y (1 + k)).sensory = o :=
  fun sensed => differ (agree_until_sensed_leaves b start n sensed)

/-- Whether a number is zero. -/
def isZero : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- The number before, stopping at zero. -/
def before : Nat → Nat
  | 0 => 0
  | n + 1 => n

/-- **An alarm on a countdown.** The world counts down to zero; the sensory part reads whether it is
zero; the active part copies the sensed value; the internal part is `()`. -/
def alarm : Blanketed Unit Bool Bool Nat where
  nextInternal := fun _ _ _ => ()
  nextSensory := fun _ _ e => isZero e
  nextActive := fun _ s _ => s
  nextExternal := fun _ _ e => before e

/-- A quiet configuration with world `w`. -/
def quiet (w : Nat) : Parts Unit Bool Bool Nat := ⟨(), false, false, w⟩

/-- From world `n + k`, the alarm stays quiet for `k` steps. -/
theorem alarm_counts : ∀ k n, alarm.course (quiet (n + k)) k = quiet n
  | 0, _ => rfl
  | k + 1, n => (Law.orbit_shift alarm.step (quiet (n + (k + 1))) k).trans (alarm_counts k n)

/-- From world `w`, the alarm senses `false` at every step `1 + k` with `k < w`. -/
theorem alarm_quiet (w k : Nat) (lt : k < w) : (alarm.course (quiet w) (1 + k)).sensory = false :=
  match le_dest lt with
  | ⟨d, same⟩ =>
    Eq.subst (motive := fun v => (alarm.course (quiet v) (1 + k)).sensory = false)
      ((same.trans ((Nat.add_comm (k + 1) d).trans
        (congrArg (d + ·) (Nat.add_comm k 1)))).symm)
      (congrArg Parts.sensory (alarm_counts (1 + k) d))

/-- **The bound is reached at every step: a change can reach the regulator exactly one step after
the sensed value leaves `o`.** For every `m`, two courses of `alarm` agree on the regulator's parts
at step `1`, both sense `false` at the steps `1` to `m`, agree on the regulator's parts at step
`1 + m`, where the first senses `true`, and differ at step `1 + m + 1`. -/
theorem first_differs_one_after (m : Nat) :
    ∃ (b : Blanketed Unit Bool Bool Nat) (x y : Parts Unit Bool Bool Nat),
      agentParts (b.course x 1) = agentParts (b.course y 1) ∧
      (∀ k, k < m → (b.course x (1 + k)).sensory = false ∧ (b.course y (1 + k)).sensory = false) ∧
      agentParts (b.course x (1 + m)) = agentParts (b.course y (1 + m)) ∧
      (b.course x (1 + m)).sensory = true ∧
      agentParts (b.course x (1 + m + 1)) ≠ agentParts (b.course y (1 + m + 1)) :=
  have sensed : ∀ k, k < m →
      (alarm.course (quiet m) (1 + k)).sensory = false ∧
        (alarm.course (quiet (2 + m)) (1 + k)).sensory = false :=
    fun k lt => ⟨alarm_quiet m k lt,
      alarm_quiet (2 + m) k (Nat.lt_of_lt_of_le lt (Nat.le_add_left m 2))⟩
  have atX : alarm.course (quiet m) m = quiet 0 :=
    Eq.subst (motive := fun v => alarm.course (quiet v) m = quiet 0) (Nat.zero_add m)
      (alarm_counts m 0)
  have xRings : (alarm.course (quiet m) (1 + m)).sensory = true :=
    (congrArg Parts.sensory (course_one_add alarm (quiet m) m)).trans
      (congrArg (fun p => (alarm.step p).sensory) atX)
  have yQuiet : (alarm.course (quiet (2 + m)) (1 + m)).sensory = false :=
    (congrArg Parts.sensory (course_one_add alarm (quiet (2 + m)) m)).trans
      (congrArg (fun p => (alarm.step p).sensory) (alarm_counts m 2))
  ⟨alarm, quiet m, quiet (2 + m), rfl, sensed,
   agree_until_sensed_leaves alarm (x := quiet m) (y := quiet (2 + m)) rfl m sensed, xRings,
   fun same => nomatch (xRings.symm.trans ((congrArg Prod.snd same).trans yQuiet))⟩

/-! ## 3. The world read off the frozen regulator -/

/-- **The world is read off the frozen regulator.** Where the blanket detects the world and two
courses hold the sensed value at `o`, if the `i`-th iterate of `frozen b o` from the first
regulator's parts at step `1` equals the `j`-th from the second's, the world's parts at steps
`1 + i` and `1 + j` are equal. `held_runs_frozen` and `RequisiteVariety.model_of_held`. -/
theorem world_of_frozen (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x y : Parts I S A E} (heldX : HeldAt b o x) (heldY : HeldAt b o y) (i j : Nat)
    (same : Law.orbit (frozen b o) (agentParts (b.course x 1)) i =
      Law.orbit (frozen b o) (agentParts (b.course y 1)) j) :
    (b.course x (1 + i)).external = (b.course y (1 + j)).external :=
  have parts : agentParts (b.course x (i + 1)) = agentParts (b.course y (j + 1)) :=
    (congrArg agentParts (course_one_add b x i)).symm.trans
      ((held_runs_frozen b heldX i).trans
        (same.trans ((held_runs_frozen b heldY j).symm.trans
          (congrArg agentParts (course_one_add b y j)))))
  (congrArg Parts.external (course_one_add b x i)).trans
    ((model_of_held b detects heldX heldY i j (congrArg Prod.fst parts)
        (congrArg Prod.snd parts)).trans
      (congrArg Parts.external (course_one_add b y j)).symm)

/-! ## 4. Return and eventual periodicity -/

/-- **If the frozen regulator returns from step `1 + i` after `k` steps, so does the world.** Where
the blanket detects the world and the course holds the sensed value at `o`, if the `(i + k)`-th
iterate of `frozen b o` from the regulator's parts at step `1` is its `i`-th, the world's part at
step `1 + (i + m + k)` is its part at step `1 + (i + m)`, for every `m`. -/
theorem world_returns (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) {i k : Nat}
    (back : Law.orbit (frozen b o) (agentParts (b.course x 1)) (i + k) =
      Law.orbit (frozen b o) (agentParts (b.course x 1)) i)
    (m : Nat) : (b.course x (1 + (i + m + k))).external = (b.course x (1 + (i + m))).external :=
  world_of_frozen b detects held held (i + m + k) (i + m)
    ((congrArg (Law.orbit (frozen b o) (agentParts (b.course x 1))) (Nat.add_right_comm i m k)).trans
      ((Law.orbit_add (frozen b o) _ (i + k) m).trans
        ((congrArg (fun r => Law.orbit (frozen b o) r m) back).trans
          (Law.orbit_add (frozen b o) _ i m).symm)))

/-- **If the frozen regulator returns after `k` steps, the world's course from step `1` has period
`k`**: `world_returns` at `i = 0`. -/
theorem world_period (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) {k : Nat}
    (back : Law.orbit (frozen b o) (agentParts (b.course x 1)) k = agentParts (b.course x 1))
    (m : Nat) : (b.course x (1 + (m + k))).external = (b.course x (1 + m)).external :=
  have back0 : Law.orbit (frozen b o) (agentParts (b.course x 1)) (0 + k) =
      Law.orbit (frozen b o) (agentParts (b.course x 1)) 0 :=
    (congrArg (Law.orbit (frozen b o) (agentParts (b.course x 1))) (Nat.zero_add k)).trans back
  (congrArg (fun t => (b.course x (1 + (t + k))).external) (Nat.zero_add m)).symm.trans
    ((world_returns b detects held back0 m).trans
      (congrArg (fun t => (b.course x (1 + t)).external) (Nat.zero_add m)))

/-- **A listed regulator's frozen orbit returns within the window.** Where the course holds the
sensed value at `o` and the regulator's parts lie in `is` and `as` at the steps `1 + n`,
`n ≤ is.length * as.length`, there are `i` and `k` with `0 < k` and
`i + k ≤ is.length * as.length` at which the frozen orbit from the regulator's parts at step `1`
returns: its `(i + k)`-th iterate is its `i`-th. The stock pigeonhole `revisits_within`;
`Detects` is not used. -/
theorem listed_orbit_returns (b : Blanketed I S A E) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) (is : List I) (as : List A)
    (listed : ∀ n, n ≤ is.length * as.length →
      (b.course x (1 + n)).internal ∈ is ∧ (b.course x (1 + n)).active ∈ as) :
    ∃ i k, 0 < k ∧ i + k ≤ is.length * as.length ∧
      Law.orbit (frozen b o) (agentParts (b.course x 1)) (i + k) =
        Law.orbit (frozen b o) (agentParts (b.course x 1)) i :=
  have size : (pairsOf is as).length = is.length * as.length :=
    (length_pairsOf as is).trans (Nat.mul_comm _ _)
  match revisits_within (pairsOf is as) (fun n => agentParts (b.course x (1 + n)))
      (fun n le => mem_pairsOf (listed n (Nat.le_trans le (Nat.le_of_eq size))).1
        (listed n (Nat.le_trans le (Nat.le_of_eq size))).2) with
  | ⟨i, j, lt, le, same⟩ =>
    match le_dest lt with
    | ⟨d, jeq⟩ =>
      have toJ : i + (d + 1) = j := (Nat.add_right_comm i 1 d).symm.trans jeq.symm
      have orbits : Law.orbit (frozen b o) (agentParts (b.course x 1)) (i + (d + 1)) =
          Law.orbit (frozen b o) (agentParts (b.course x 1)) i :=
        (congrArg (Law.orbit (frozen b o) (agentParts (b.course x 1))) toJ).trans
          ((held_runs_frozen b held j).symm.trans (same.symm.trans (held_runs_frozen b held i)))
      ⟨i, d + 1, Nat.succ_pos d,
       Nat.le_trans (Nat.le_of_eq toJ) (Nat.le_trans le (Nat.le_of_eq size)), orbits⟩

/-- **A regulator with listed states holds only an eventually periodic world.** Where the blanket
detects the world and the course holds the sensed value at `o`, if the regulator's internal parts
lie in `is` and its active parts in `as` at the steps `1 + n`, `n ≤ is.length * as.length`, then
there are `i` and `k` with `0 < k` and `i + k ≤ is.length * as.length` such that the world's part
at step `1 + (i + m + k)` is its part at step `1 + (i + m)` for every `m`: from step `1 + i` on the
world has period `k`. `listed_orbit_returns` finds the frozen orbit's return within the window, and
`world_returns` carries it to the world at every later step. Of listing,
only the window is used; holding and `Detects` are used at every step.
`RequisiteVariety.unreturning_needs_unlisted_agent` is the case of a world that never returns (the
`example` below). -/
theorem listed_world_eventually_periodic (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) (is : List I) (as : List A)
    (listed : ∀ n, n ≤ is.length * as.length →
      (b.course x (1 + n)).internal ∈ is ∧ (b.course x (1 + n)).active ∈ as) :
    ∃ i k, 0 < k ∧ i + k ≤ is.length * as.length ∧
      ∀ m, (b.course x (1 + (i + m + k))).external = (b.course x (1 + (i + m))).external :=
  match listed_orbit_returns b held is as listed with
  | ⟨i, k, pos, le, back⟩ => ⟨i, k, pos, le, world_returns b detects held back⟩

/-- The stock obstruction `RequisiteVariety.unreturning_needs_unlisted_agent`, at its stated type,
is the case of `listed_world_eventually_periodic` where the world never returns. -/
example : type_of% @RequisiteVariety.unreturning_needs_unlisted_agent :=
  fun {_ _ _ _} b detects {_} {_} held unreturning is as listed =>
    match listed_world_eventually_periodic b detects held is as (fun n _ => listed (1 + n)) with
    | ⟨i, k, pos, _, period⟩ =>
      unreturning (1 + i) (1 + (i + k)) (Nat.add_lt_add_left (Nat.add_lt_add_left pos i) 1)
        (period 0).symm

/-! ## 5. The internal-model square -/

/-- **The world read through the frozen orbit**: some step `k` at which the `k`-th iterate of
`frozen b o` from the regulator's parts at step `1` is `r` and the world's part at step `1 + k` is
`e`. A `Readout.Reading` of the world's course through the frozen orbit, both indexed by steps. -/
def FrozenReading (b : Blanketed I S A E) (o : S) (x : Parts I S A E) : I × A → E → Prop :=
  Readout.Reading (fun k => Law.orbit (frozen b o) (agentParts (b.course x 1)) k)
    (fun k => (b.course x (1 + k)).external)

/-- Along a held course, the regulator's parts and the world's part at every step `1 + k` are in
the reading. -/
theorem held_in_reading (b : Blanketed I S A E) {o : S} {x : Parts I S A E}
    (held : HeldAt b o x) (k : Nat) :
    FrozenReading b o x (agentParts (b.course x (1 + k))) (b.course x (1 + k)).external :=
  ⟨k, (held_runs_frozen b held k).symm, rfl⟩

/-- **The model is single-valued.** Where the blanket detects the world and the course holds the
sensed value at `o`, the world read through the frozen orbit gives at most one world part for each
regulator state: `world_of_frozen` at one course, read as `Learning.Lumped` and turned by
`Readout.reading_single_iff`. -/
theorem frozen_reading_single (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) : Readout.SingleValued (FrozenReading b o x) :=
  Readout.reading_single_iff.mpr fun i j same => world_of_frozen b detects held held i j same

/-- **The reading is carried by the regulator's step and the world's step.** Where the course holds
the sensed value at `o`, if the reading relates `r` to `e`, it relates `frozen b o r` to
`b.nextExternal o r.2 e`, the world's next part from the sensed value `o`, the active part of `r`
and `e`. `Detects` is not used. -/
theorem frozen_reading_steps (b : Blanketed I S A E) {o : S} {x : Parts I S A E}
    (held : HeldAt b o x) {r : I × A} {e : E} (rel : FrozenReading b o x r e) :
    FrozenReading b o x (frozen b o r) (b.nextExternal o r.2 e) :=
  match rel with
  | ⟨k, atR, atE⟩ =>
    ⟨k + 1, congrArg (frozen b o) atR,
     congr3 b.nextExternal ((congrArg Parts.sensory (course_one_add b x k)).trans (held k))
       (congrArg Prod.snd ((held_runs_frozen b held k).trans atR)) atE⟩

/-- **The internal-model square.** Where the blanket detects the world and the course holds the
sensed value at `o`, if the reading relates `r` to `e` and `frozen b o r` to `e'`, then
`e' = b.nextExternal o r.2 e`: the regulator's own step, read through the model, is the world's
step. `frozen_reading_steps` and `frozen_reading_single`. -/
theorem frozen_reading_square (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) {r : I × A} {e e' : E}
    (rel : FrozenReading b o x r e) (rel' : FrozenReading b o x (frozen b o r) e') :
    e' = b.nextExternal o r.2 e :=
  frozen_reading_single b detects held _ _ _ rel' (frozen_reading_steps b held rel)

/-- **Where the world steps by itself, the reading's graph is an invariant of the product law.** If
the world's next part is `α e` whatever the sensed and active parts, the relation
`FrozenReading b o x` is carried from `(r, e)` to `(frozen b o r, α e)`: its graph is an
`Invariant` of the product law. Neither holding nor `Detects` is used. -/
theorem frozen_reading_carried (b : Blanketed I S A E) (o : S) (x : Parts I S A E) {α : E → E}
    (alone : ∀ s a e, b.nextExternal s a e = α e) :
    Invariant (Law.process (fun p : (I × A) × E => (frozen b o p.1, α p.2)))
      (fun p => FrozenReading b o x p.1 p.2) :=
  fun p _ q (step : q = (frozen b o p.1, α p.2)) ⟨k, atR, atE⟩ =>
    Eq.subst (motive := fun q : (I × A) × E => FrozenReading b o x q.1 q.2) step.symm
      ⟨k + 1, congrArg (frozen b o) atR,
       (alone (b.course x (1 + k)).sensory (b.course x (1 + k)).active
          (b.course x (1 + k)).external).trans (congrArg α atE)⟩

/-- **The exosystem square.** Where the blanket detects the world, the course holds the sensed
value at `o` and the world steps by itself (`nextExternal s a e = α e`), if the reading relates `r`
to `e` and `frozen b o r` to `e'`, then `e' = α e`. `frozen_reading_carried` and
`frozen_reading_single`. -/
theorem exosystem_square (b : Blanketed I S A E) (detects : Detects b) {o : S}
    {x : Parts I S A E} (held : HeldAt b o x) {α : E → E}
    (alone : ∀ s a e, b.nextExternal s a e = α e) {r : I × A} {e e' : E}
    (rel : FrozenReading b o x r e) (rel' : FrozenReading b o x (frozen b o r) e') : e' = α e :=
  frozen_reading_single b detects held _ _ _ rel'
    (frozen_reading_carried b o x alone (r, e) () (frozen b o r, α e) rfl rel)

/-! ## 6. The model as a function, where the regulator is listed -/

/-- **An orbit that returns takes every value below the return.** If `orbit F r (i + k)` is
`orbit F r i` with `0 < k`, every iterate equals one at a step below `i + k`. -/
theorem orbit_below {T : Type} {F : T → T} {r : T} {i k : Nat} (pos : 0 < k)
    (back : Law.orbit F r (i + k) = Law.orbit F r i) :
    ∀ n j, j ≤ n → ∃ j', j' < i + k ∧ Law.orbit F r j' = Law.orbit F r j
  | 0, j, le => ⟨j, Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le pos (Nat.le_add_left k i)), rfl⟩
  | n + 1, j, le => match Nat.lt_or_ge j (i + k) with
    | .inl lt => ⟨j, lt, rfl⟩
    | .inr ge => match le_dest ge with
      | ⟨t, jeq⟩ =>
        have below : i + t ≤ n := Nat.le_of_succ_le_succ (Nat.le_trans
          (Nat.add_le_add_left pos (i + t))
          (Nat.le_trans (Nat.le_of_eq ((Nat.add_right_comm i t k).trans jeq.symm)) le))
        match orbit_below pos back n (i + t) below with
        | ⟨j', lt, same⟩ => ⟨j', lt, same.trans ((Law.orbit_add F r i t).trans
            ((congrArg (fun s => Law.orbit F s t) back.symm).trans
              ((Law.orbit_add F r (i + k) t).symm.trans (congrArg (Law.orbit F r) jeq.symm))))⟩

/-- One step of the search: `n` where `f n = r` is decided true, else what was found before. -/
def searchStep {T : Type} (f : Nat → T) (r : T) (n : Nat) :
    Decidable (f n = r) → Option {k : Nat // f k = r} → Option {k : Nat // f k = r}
  | isTrue h, _ => some ⟨n, h⟩
  | isFalse _, rest => rest

/-- **Search of the steps `0 .. n`** for one at which `f` is `r`, with decided equality. -/
def search {T : Type} [DecidableEq T] (f : Nat → T) (r : T) : Nat → Option {k : Nat // f k = r}
  | 0 => searchStep f r 0 (decEq (f 0) r) none
  | n + 1 => searchStep f r (n + 1) (decEq (f (n + 1)) r) (search f r n)

/-- One step of the search finds a step where `f n = r`, whatever the earlier steps gave. -/
theorem searchStep_found {T : Type} {f : Nat → T} {r : T} {n : Nat} :
    ∀ (d : Decidable (f n = r)) rest, f n = r → ∃ s, searchStep f r n d rest = some s
  | isTrue _, _, _ => ⟨_, rfl⟩
  | isFalse ne, _, e => absurd e ne

/-- One step of the search keeps a find: if the earlier steps gave one, so does this step. -/
theorem searchStep_keeps {T : Type} {f : Nat → T} {r : T} {n : Nat} :
    ∀ (d : Decidable (f n = r)) rest s, rest = some s → ∃ s', searchStep f r n d rest = some s'
  | isTrue _, _, _, _ => ⟨_, rfl⟩
  | isFalse _, _, s, e => ⟨s, e⟩

/-- **The search finds what is there**: if `f j = r` for some `j ≤ n`, the search of `0 .. n`
finds a step. -/
theorem search_finds {T : Type} [DecidableEq T] (f : Nat → T) (r : T) :
    ∀ n j, j ≤ n → f j = r → ∃ s, search f r n = some s
  | 0, _, le, e => searchStep_found _ _
      (Eq.subst (motive := fun j => f j = r) (Nat.eq_zero_of_le_zero le) e)
  | n + 1, j, le, e => match le_succ_cases le with
    | .inl le => match search_finds f r n j le e with
      | ⟨s, h⟩ => searchStep_keeps _ _ s h
    | .inr same => searchStep_found _ _ (Eq.subst (motive := fun j => f j = r) same e)

/-- What a search's result reads: `w` at the step found, else `d`. -/
def readFound {T V : Type} {f : Nat → T} {r : T} (w : Nat → V) (d : V) :
    Option {k : Nat // f k = r} → V
  | some s => w s.1
  | none => d

/-- **The decoder by search**: at `r`, `w` at a step among `0 .. L` where `f` is `r`. -/
def decoder {T V : Type} [DecidableEq T] (f : Nat → T) (w : Nat → V) (L : Nat) (r : T) : V :=
  readFound w (w 0) (search f r L)

/-- **The decoder reads `w` off `f`** where `w` goes alike across what `f` merges and every value
of `f` is taken at a step among `0 .. L`. -/
theorem decoder_reads {T V : Type} [DecidableEq T] {f : Nat → T} {w : Nat → V} {L : Nat}
    (lumped : ∀ j j', f j = f j' → w j = w j') (reach : ∀ j, ∃ j', j' ≤ L ∧ f j' = f j)
    (j : Nat) : decoder f w L (f j) = w j :=
  match reach j with
  | ⟨j', le, same⟩ => match search_finds f (f j) L j' le same with
    | ⟨s, h⟩ => (congrArg (readFound w (w 0)) h).trans (lumped s.1 j s.2)

/-- **The model of a listed regulator**: the decoder by search of the world's course through the
frozen orbit, over the steps `0 .. L`. -/
def listedModel [DecidableEq I] [DecidableEq A] (b : Blanketed I S A E) (o : S)
    (x : Parts I S A E) (L : Nat) : I × A → E :=
  decoder (Law.orbit (frozen b o) (agentParts (b.course x 1)))
    (fun k => (b.course x (1 + k)).external) L

/-- **The model, constructed.** Where the blanket detects the world, the course holds the sensed
value at `o`, the regulator's parts lie in `is` and `as` at the steps `1 + n`,
`n ≤ is.length * as.length`, and equality on `I` and `A` is decided, `listedModel` over the window
gives the world's part at step `1 + k` from the `k`-th frozen iterate, for every `k`: the orbit
takes all its values within the window (`listed_orbit_returns`, `orbit_below`), and the world goes
alike across equal iterates (`world_of_frozen`). No choice is used. -/
theorem listed_model_decodes [DecidableEq I] [DecidableEq A] (b : Blanketed I S A E)
    (detects : Detects b) {o : S} {x : Parts I S A E} (held : HeldAt b o x) (is : List I)
    (as : List A) (listed : ∀ n, n ≤ is.length * as.length →
      (b.course x (1 + n)).internal ∈ is ∧ (b.course x (1 + n)).active ∈ as) (k : Nat) :
    listedModel b o x (is.length * as.length)
        (Law.orbit (frozen b o) (agentParts (b.course x 1)) k) = (b.course x (1 + k)).external :=
  match listed_orbit_returns b held is as listed with
  | ⟨_, _, pos, le, back⟩ =>
    decoder_reads (fun j j' same => world_of_frozen b detects held held j j' same)
      (fun j => match orbit_below pos back j j (Nat.le_refl j) with
        | ⟨j', lt, same⟩ => ⟨j', Nat.le_trans (Nat.le_of_lt lt) le, same⟩) k

/-- **The regulator's law on what it reaches**: the frozen step, at the states of the frozen orbit
from the regulator's parts at step `1`. -/
def reached (b : Blanketed I S A E) (o : S) (x : Parts I S A E) : Process (I × A) Unit :=
  ⟨fun s _ t => (∃ k, Law.orbit (frozen b o) (agentParts (b.course x 1)) k = s) ∧
    t = frozen b o s⟩

/-- **The regulator's law factors through the model into the world's.** Under the premises of
`listed_model_decodes`, where the world steps by itself (`nextExternal s a e = α e`), the frozen
step on the states the regulator reaches factors through `listedModel` into `α`
(`FactorsThrough`): `model (frozen b o r) = α (model r)` for every reached `r`. Off the orbit nothing
is claimed. -/
theorem listed_model_factors [DecidableEq I] [DecidableEq A] (b : Blanketed I S A E)
    (detects : Detects b) {o : S} {x : Parts I S A E} (held : HeldAt b o x) (is : List I)
    (as : List A) (listed : ∀ n, n ≤ is.length * as.length →
      (b.course x (1 + n)).internal ∈ is ∧ (b.course x (1 + n)).active ∈ as) {α : E → E}
    (alone : ∀ s a e, b.nextExternal s a e = α e) :
    FactorsThrough (reached b o x) (listedModel b o x (is.length * as.length)) (Law.process α) :=
  have decodes := listed_model_decodes b detects held is as listed
  fun _ _ _ ⟨⟨k, atK⟩, step⟩ =>
    (congrArg (listedModel b o x (is.length * as.length)) step).trans
      (Eq.subst (motive := fun s => listedModel b o x (is.length * as.length) (frozen b o s) =
          α (listedModel b o x (is.length * as.length) s)) atK
        ((decodes (k + 1)).trans ((alone (b.course x (1 + k)).sensory (b.course x (1 + k)).active
          (b.course x (1 + k)).external).trans (congrArg α (decodes k).symm))))

/-! ## 7. Wall: holding what it senses does work -/

/-- Parity, by two-step recursion. -/
def parity : Nat → Bool
  | 0 => false
  | 1 => true
  | n + 2 => parity n

/-- Every Boolean is in `[false, true]`. -/
theorem bool_listed : ∀ v : Bool, v ∈ [false, true]
  | false => .head _
  | true => .tail _ (.head _)

/-- **A memoryless parity tracker beside a counting world.** The sensory part passes the world
through; the internal part is `()`; the active part is the parity of the sensed value; the world
counts up by one. -/
def tracker : Blanketed Unit Nat Bool Nat where
  nextInternal := fun _ _ _ => ()
  nextSensory := fun _ _ e => e
  nextActive := fun _ s _ => parity s
  nextExternal := fun _ _ e => e + 1

/-- The tracker's aligned start. -/
def trackerStart : Parts Unit Nat Bool Nat := ⟨(), 0, true, 1⟩

/-- The tracker's course: at step `t` it senses `t`, acts `parity (t + 1)`, and the world is
`t + 1`. -/
theorem tracker_course : ∀ t, tracker.course trackerStart t = ⟨(), t, parity (t + 1), t + 1⟩
  | 0 => rfl
  | t + 1 => congrArg tracker.step (tracker_course t)

/-- **Wall: without holding the sensed value, no unbounded model is needed.** A blanket whose
sensory part passes the world through, so that it detects the world; the world never returns; the
regulator's internal part lies in `[()]` and its active part in `[false, true]` at every step; the
regulator holds another outcome fixed, its active part equal to the parity of the world at every
step; and no sensed value is held. Every premise of `unreturning_needs_unlisted_agent` but holding
is met, with its conclusion false. The parity table is itself a small model of the world's law
(the world moves by two in the two steps from world to action), so the wall shows that no
unbounded model is needed, not that no model is. -/
theorem holding_sensed_needed :
    ∃ (b : Blanketed Unit Nat Bool Nat) (x : Parts Unit Nat Bool Nat),
      (∀ s a e, b.nextSensory s a e = e) ∧ Detects b ∧
      (∀ t t', t < t' → (b.course x t).external ≠ (b.course x t').external) ∧
      (∀ t, (b.course x t).internal ∈ [()] ∧ (b.course x t).active ∈ [false, true]) ∧
      (∀ t, (b.course x t).active = parity (b.course x t).external) ∧
      ∀ o, ¬ HeldAt b o x :=
  have detects : Detects tracker := detects_of_apart tracker fun _ _ _ _ same => same
  have unreturning := counting_unreturning tracker (fun _ _ _ => rfl) trackerStart
  have listed : ∀ t, (tracker.course trackerStart t).internal ∈ [()] ∧
      (tracker.course trackerStart t).active ∈ [false, true] :=
    fun _ => ⟨.head [], bool_listed _⟩
  ⟨tracker, trackerStart, fun _ _ _ => rfl, detects, unreturning, listed,
   fun t => (congrArg Parts.active (tracker_course t)).trans
     (congrArg (fun p : Parts Unit Nat Bool Nat => parity p.external) (tracker_course t)).symm,
   fun _ held =>
     unreturning_needs_unlisted_agent tracker detects held unreturning [()] [false, true] listed⟩

/-! ## 8. Tests at `RequisiteVariety.Ramp` -/

namespace Ramp

open RequisiteVariety.Ramp

/-- The counter regulator's frozen step adds one to its internal part, in both places. -/
theorem frozen_eq (i a : Nat) : frozen law none (i, a) = (i + 1, i + 1) := rfl

/-- The frozen orbit from `(1, 1)`. -/
theorem orbit_eq : ∀ k, Law.orbit (frozen law none) (1, 1) k = (k + 1, k + 1)
  | 0 => rfl
  | k + 1 => congrArg (frozen law none) (orbit_eq k)

/-- **Target 2 at computed values**: the held regulator's parts at step `1 + 3` are the third
iterate of the frozen step from its parts `(1, 1)` at step `1`, namely `(4, 4)`. -/
theorem runs_frozen_at :
    agentParts (law.course start (1 + 3)) = Law.orbit (frozen law none) (1, 1) 3 ∧
      Law.orbit (frozen law none) (1, 1) 3 = (4, 4) :=
  ⟨held_runs_frozen law held 3, rfl⟩

/-- **Target 4 at computed values**: the frozen orbit at `(3, 3)` reads the world `3`, and only
`3`. -/
theorem reads_world_at :
    FrozenReading law none start (3, 3) 3 ∧
      ∀ e, FrozenReading law none start (3, 3) e → e = 3 :=
  ⟨⟨2, rfl, rfl⟩,
   fun e rel => frozen_reading_single law detects held (3, 3) e 3 rel ⟨2, rfl, rfl⟩⟩

/-- **The counter world steps by itself, and the reading is carried**: from `((3, 3), 3)` to
`((4, 4), 4)`. -/
theorem carried_at : FrozenReading law none start (4, 4) 4 :=
  frozen_reading_carried law none start (α := fun e => e + 1) (fun _ _ _ => rfl)
    ((3, 3), 3) () ((4, 4), 4) rfl ⟨2, rfl, rfl⟩

/-- **The exosystem square at Ramp**: whatever the reading gives at `(4, 4)` is `3 + 1`. -/
theorem square_at (e' : Nat) (rel' : FrozenReading law none start (4, 4) e') : e' = 3 + 1 :=
  exosystem_square law detects held (α := fun e => e + 1) (fun _ _ _ => rfl)
    (r := (3, 3)) ⟨2, rfl, rfl⟩ rel'

end Ramp

namespace Follower

/-- Exclusive or. -/
def xorB : Bool → Bool → Bool
  | false, e => e
  | true, e => !e

theorem xorB_self : ∀ e, xorB e e = false
  | false => rfl
  | true => rfl

theorem xorB_apart : ∀ a e e', xorB a e = xorB a e' → e = e'
  | false, _, _, h => h
  | true, false, false, _ => rfl
  | true, false, true, h => nomatch h
  | true, true, false, h => nomatch h
  | true, true, true, _ => rfl

/-- **A listed regulator beside a flipping world.** The world flips; the active part flips; the
sensed value is their exclusive or, the error; the internal part is `()`. Like `Ramp`, it is
open-loop: its active part does not read what it senses, and it holds only because its start is
aligned. -/
def law : Blanketed Unit Bool Bool Bool where
  nextInternal := fun _ _ _ => ()
  nextSensory := fun _ a e => xorB a e
  nextActive := fun _ _ a => !a
  nextExternal := fun _ _ e => !e

/-- The aligned start. -/
def start : Parts Unit Bool Bool Bool := ⟨(), false, false, false⟩

/-- Along the course the error is `false` and the active part is the world. -/
theorem course_aligned : ∀ t, (law.course start t).sensory = false ∧
    (law.course start t).active = (law.course start t).external
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => match course_aligned t with
    | ⟨_, same⟩ =>
      ⟨(congrArg (fun a => xorB a (law.course start t).external) same).trans (xorB_self _),
       congrArg not same⟩

theorem held : HeldAt law false start := fun n => (course_aligned (n + 1)).1

theorem detects : Detects law := detects_of_apart law fun _ a e e' same => xorB_apart a e e' same

theorem listed : ∀ n, n ≤ [()].length * [false, true].length →
    (law.course start (1 + n)).internal ∈ [()] ∧ (law.course start (1 + n)).active ∈ [false, true] :=
  fun _ _ => ⟨.head [], bool_listed _⟩

/-- **The constructed model at computed values**: at the regulator state `((), true)` it reads the
world `true`, and at `((), false)` the world `false`. -/
theorem model_at :
    listedModel law false start ([()].length * [false, true].length) ((), true) = true ∧
      listedModel law false start ([()].length * [false, true].length) ((), false) = false :=
  ⟨rfl, rfl⟩

/-- **The regulator's law factors through the constructed model into the world's flip.** -/
theorem factors :
    FactorsThrough (reached law false start)
      (listedModel law false start ([()].length * [false, true].length)) (Law.process not) :=
  listed_model_factors law detects held [()] [false, true] listed (fun _ _ _ => rfl)

end Follower

end InternalModel

end Becoming
