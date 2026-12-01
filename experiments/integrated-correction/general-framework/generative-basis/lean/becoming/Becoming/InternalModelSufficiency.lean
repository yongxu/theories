import Becoming.InternalModel
import Becoming.Change
import Becoming.Onward
import Becoming.Likeness

/-!
# Holding a sensed value by an internal model

From a start with matching sensor and world, a model that commutes with the world step
and keeps the next sensor fixed along the frozen regulator orbit decodes the world and
keeps the sensor fixed from step zero. For a detecting blanket with decidable equality
of both regulator parts, let lists cover the parts at each actual step `1 + n` up to
and including `n = is.length * as.length`. Then holding from step one is equivalent to
matching the sensor and modelled world at one and satisfying the two
step equations on the orbit from one. The model then decodes every world from one.

Two detecting blankets with the same regulator step functions, equal initial regulator
parts and sensors, and courses holding the same value from one share every frozen return:
both worlds return after the same number of steps, at every further offset.
**Reading.** Under these premises, a regulator's returns constrain each world it holds against.

Total extension of single-valued readings of every decidable-equality orbit is equivalent
to total decoding of every held, detecting blanket with decidable regulator equality.
Both principles range over all world types and each implies `Becoming.LPO`. Already on
`Option Nat` states, extension for Boolean worlds gives `Becoming.LLPO`, and extension
for `Nat` worlds gives `Becoming.LPO`.

**Not proved.** This module neither derives nor refutes the implication from propositional
LPO to universal orbit extension.
Robustness under perturbations of the law remains unproved. Francis and Wonham's linear,
structurally stable theorem lies outside these deterministic orbit results.
-/

namespace Becoming
namespace InternalModelSufficiency

open Generative Blanket BlanketCouplings RequisiteVariety InternalModel

variable {I S A E : Type}

/-- The two equations for one modelled step, at each state of the specified frozen orbit. -/
def ModelAlong (b : Blanketed I S A E) (o : S) (m : I × A → E) (start : I × A) : Prop :=
  ∀ k, let r := Law.orbit (frozen b o) start k
       b.nextExternal o r.2 (m r) = m (frozen b o r) ∧ b.nextSensory o r.2 (m r) = o

/-- From an initially matching sensor and world, a model satisfying both equations on
the frozen orbit holds the sensor after each step. From step zero the sensor is at the
specified value and the world is the model of the frozen iterate. -/
theorem holds_of_model_along (b : Blanketed I S A E) (o : S) (m : I × A → E)
    (x : Parts I S A E) (sensor : x.sensory = o) (world : x.external = m (agentParts x))
    (along : ModelAlong b o m (agentParts x)) :
    HeldAt b o x ∧ ∀ k, (b.course x k).sensory = o ∧
      (b.course x k).external = m (Law.orbit (frozen b o) (agentParts x) k) := by
  let r := Law.orbit (frozen b o) (agentParts x)
  have run (k : Nat) : agentParts (b.course x k) = r k ∧ (b.course x k).sensory = o ∧
      (b.course x k).external = m (r k) := by
    induction k with
    | zero => exact ⟨rfl, sensor, world⟩
    | succ k ih =>
      obtain ⟨parts, sensed, ext⟩ := ih
      have active := congrArg Prod.snd parts
      exact ⟨(step_agentParts b sensed).trans (congrArg (frozen b o) parts),
        (congr3 b.nextSensory sensed active ext).trans (along k).2,
        (congr3 b.nextExternal sensed active ext).trans (along k).1⟩
  exact ⟨fun n => (run (n + 1)).2.1, fun k => (run k).2⟩

/-- A model satisfying both step equations everywhere gives the same holding and decoding
from any start with matching sensor and world. -/
theorem holds_of_model (b : Blanketed I S A E) (o : S) (m : I × A → E)
    (steps : ∀ r, b.nextExternal o r.2 (m r) = m (frozen b o r))
    (keeps : ∀ r, b.nextSensory o r.2 (m r) = o)
    (x : Parts I S A E) (sensor : x.sensory = o) (world : x.external = m (agentParts x)) :
    HeldAt b o x ∧ ∀ k, (b.course x k).sensory = o ∧
      (b.course x k).external = m (Law.orbit (frozen b o) (agentParts x) k) :=
  holds_of_model_along b o m x sensor world fun _ => ⟨steps _, keeps _⟩

/-- The active bit models the flipping world from the aligned Follower start. -/
theorem follower_holds_and_decodes : HeldAt Follower.law false Follower.start ∧
    (Follower.law.course Follower.start 3).external = true ∧
    (Follower.law.course Follower.start 4).external = false := by
  have h := holds_of_model Follower.law false Prod.snd (fun _ => rfl)
    (fun r => Follower.xorB_self r.2) Follower.start rfl rfl
  exact ⟨h.1, (h.2 3).2.trans (by rfl), (h.2 4).2.trans (by rfl)⟩

namespace Walls

/-- A fixed regulator, a sensor that copies the world and a world with the given step. -/
def copySensor (g : Bool → Bool) : Blanketed Unit Bool Unit Bool where
  nextInternal _ _ _ := ()
  nextActive _ _ _ := ()
  nextSensory _ _ e := e
  nextExternal _ _ e := g e

/-- From a matching start with constant model true and identity world step, the world
equation holds everywhere. The sensor equation fails at the start and the sensor leaves at one. -/
theorem sensor_equation_needed :
    let b := copySensor id
    let m := fun _ : Unit × Unit => true
    let x : Parts Unit Bool Unit Bool := ⟨(), false, (), true⟩
    x.sensory = false ∧ x.external = m (agentParts x) ∧
    (∀ r, b.nextExternal false r.2 (m r) = m (frozen b false r)) ∧
    b.nextSensory false x.active (m (agentParts x)) ≠ false ∧
    (b.course x 1).sensory ≠ false ∧ ¬ HeldAt b false x :=
  ⟨rfl, rfl, fun _ => rfl, (fun eq => Bool.noConfusion eq), (fun eq => Bool.noConfusion eq),
    fun held => Bool.noConfusion (held 0)⟩

/-- From a matching start with constant model false and flipping world, the sensor equation
holds everywhere on the model. The world equation fails at the start, the actual sensor holds
at one, and it leaves at two. -/
theorem world_equation_needed :
    let b := copySensor not
    let m := fun _ : Unit × Unit => false
    let x : Parts Unit Bool Unit Bool := ⟨(), false, (), false⟩
    x.sensory = false ∧ x.external = m (agentParts x) ∧
    (∀ r, b.nextSensory false r.2 (m r) = false) ∧
    b.nextExternal false x.active (m (agentParts x)) ≠ m (frozen b false (agentParts x)) ∧
    (b.course x 1).sensory = false ∧ (b.course x 2).sensory ≠ false ∧ ¬ HeldAt b false x :=
  ⟨rfl, rfl, fun _ => rfl, (fun eq => Bool.noConfusion eq), rfl, (fun eq => Bool.noConfusion eq),
    fun held => Bool.noConfusion (held 1)⟩

/-- With an identity world, the sensor remembers a true bit in either its own or the
world's part. The aligned false model satisfies both step equations. -/
def latch : Blanketed Unit Bool Unit Bool where
  nextInternal _ _ _ := ()
  nextActive _ _ _ := ()
  nextSensory s _ e := s || e
  nextExternal _ _ e := e

/-- Both equations hold everywhere for the false model. Changing only the initial
sensor, or only the initial world, makes the sensor true at step one. -/
theorem initial_matches_needed :
    let m := fun _ : Unit × Unit => false
    let wrongSensor : Parts Unit Bool Unit Bool := ⟨(), true, (), false⟩
    let wrongWorld : Parts Unit Bool Unit Bool := ⟨(), false, (), true⟩
    (∀ r, latch.nextExternal false r.2 (m r) = m (frozen latch false r) ∧
      latch.nextSensory false r.2 (m r) = false) ∧
    wrongSensor.sensory = true ∧ wrongSensor.external = m (agentParts wrongSensor) ∧
    (latch.course wrongSensor 1).sensory = true ∧
    wrongWorld.sensory = false ∧ wrongWorld.external = true ∧
    (latch.course wrongWorld 1).sensory = true :=
  ⟨fun _ => ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Walls

/-- For every blanket, if the sensor and model match at one and both step equations hold
on the frozen orbit from one, the course holds and that model decodes every world from one. -/
theorem holds_of_model_from_one (b : Blanketed I S A E) (o : S) (x : Parts I S A E)
    (m : I × A → E) (sensed : (b.course x 1).sensory = o)
    (world : m (agentParts (b.course x 1)) = (b.course x 1).external)
    (along : ModelAlong b o m (agentParts (b.course x 1))) :
    HeldAt b o x ∧ ∀ k, m (Law.orbit (frozen b o) (agentParts (b.course x 1)) k) =
      (b.course x (1 + k)).external := by
  have run := holds_of_model_along b o m (b.course x 1) sensed world.symm along
  constructor
  · intro k
    exact (congrArg Parts.sensory ((course_one_add b x k).symm.trans
      (Law.orbit_add b.step x 1 k))).trans (run.2 k).1
  · intro k
    exact (run.2 k).2.symm.trans (congrArg Parts.external (Law.orbit_add b.step x 1 k)).symm

/-- Holding from one is equivalent to a matching sensor and modelled world at one and the
two step equations on the frozen orbit from one. Detection, decidable equality of the two
regulator parts, and their listing over the actual window serve only the forward direction.
The reverse and all later decoding by the supplied model hold for every blanket. -/
theorem held_iff_model_from_one [DecidableEq I] [DecidableEq A] (b : Blanketed I S A E)
    (detects : Detects b) (o : S) (x : Parts I S A E) (is : List I) (as : List A)
    (listed : ∀ n, n ≤ is.length * as.length →
      (b.course x (1 + n)).internal ∈ is ∧ (b.course x (1 + n)).active ∈ as) :
    HeldAt b o x ↔ (b.course x 1).sensory = o ∧ ∃ m : I × A → E,
      m (agentParts (b.course x 1)) = (b.course x 1).external ∧
      ModelAlong b o m (agentParts (b.course x 1)) := by
  constructor
  · intro held
    have decodes := listed_model_decodes b detects held is as listed
    refine ⟨held 0, listedModel b o x (is.length * as.length), decodes 0, ?_⟩
    intro k
    have sensed := (congrArg Parts.sensory (course_one_add b x k)).trans (held k)
    have active := congrArg Prod.snd (held_runs_frozen b held k)
    exact ⟨(congr3 b.nextExternal sensed.symm active.symm (decodes k)).trans (decodes (k + 1)).symm,
      (congr3 b.nextSensory sensed.symm active.symm (decodes k)).trans (held (1 + k))⟩
  · rintro ⟨sensed, m, world, along⟩
    exact (holds_of_model_from_one b o x m sensed world along).1

/-- Equal internal and active step functions give equal frozen maps for each sensor value,
even when the external types differ. -/
theorem frozen_eq_of_regulator_steps {E' : Type} (b : Blanketed I S A E)
    (c : Blanketed I S A E') (o : S) (hi : b.nextInternal = c.nextInternal)
    (ha : b.nextActive = c.nextActive) : frozen b o = frozen c o := by
  unfold frozen
  rw [hi, ha]

/-- Two laws with equal regulator step functions, started with equal regulator parts
and equal sensor values, have equal regulator parts at step one for any initial worlds. -/
theorem same_parts_at_one {E' : Type} (b : Blanketed I S A E) (c : Blanketed I S A E')
    (hi : b.nextInternal = c.nextInternal) (ha : b.nextActive = c.nextActive)
    (x : Parts I S A E) (y : Parts I S A E') (parts : agentParts x = agentParts y)
    (sensed : x.sensory = y.sensory) : agentParts (b.course x 1) = agentParts (c.course y 1) := by
  calc
    agentParts (b.course x 1) = frozen b y.sensory (agentParts x) := step_agentParts b sensed
    _ = frozen c y.sensory (agentParts x) :=
      congrFun (frozen_eq_of_regulator_steps b c y.sensory hi ha) _
    _ = frozen c y.sensory (agentParts y) := congrArg _ parts
    _ = agentParts (c.course y 1) := (step_agentParts c rfl).symm

/-- When both blankets detect their worlds, both courses hold the same sensor value,
the regulator steps agree and the parts coincide at one, a frozen return from i after k
steps gives a return in each world at every further offset. -/
theorem both_worlds_return {E' : Type} (b : Blanketed I S A E) (c : Blanketed I S A E')
    (db : Detects b) (dc : Detects c) {o : S} {x : Parts I S A E} {y : Parts I S A E'}
    (hx : HeldAt b o x) (hy : HeldAt c o y) (hi : b.nextInternal = c.nextInternal)
    (ha : b.nextActive = c.nextActive) (start : agentParts (b.course x 1) = agentParts (c.course y 1))
    {i k : Nat} (back : Law.orbit (frozen b o) (agentParts (b.course x 1)) (i + k) =
      Law.orbit (frozen b o) (agentParts (b.course x 1)) i) (n : Nat) :
    (b.course x (1 + (i + n + k))).external = (b.course x (1 + (i + n))).external ∧
    (c.course y (1 + (i + n + k))).external = (c.course y (1 + (i + n))).external := by
  refine ⟨world_returns b db hx back n, world_returns c dc hy ?_ n⟩
  rw [← frozen_eq_of_regulator_steps b c o hi ha, ← start]
  exact back

/-- When two detecting blankets with the same regulator step functions begin with the
same regulator parts and sensor, and both courses hold o from one, each frozen return
from iterate i after k steps recurs in both worlds at every further offset. -/
theorem both_worlds_return_from_common_start {E' : Type} (b : Blanketed I S A E)
    (c : Blanketed I S A E') (db : Detects b) (dc : Detects c) {o : S}
    {x : Parts I S A E} {y : Parts I S A E'} (hx : HeldAt b o x) (hy : HeldAt c o y)
    (hi : b.nextInternal = c.nextInternal) (ha : b.nextActive = c.nextActive)
    (parts : agentParts x = agentParts y) (sensed : x.sensory = y.sensory)
    {i k : Nat} (back : Law.orbit (frozen b o) (agentParts (b.course x 1)) (i + k) =
      Law.orbit (frozen b o) (agentParts (b.course x 1)) i) (n : Nat) :
    (b.course x (1 + (i + n + k))).external = (b.course x (1 + (i + n))).external ∧
    (c.course y (1 + (i + n + k))).external = (c.course y (1 + (i + n))).external :=
  both_worlds_return b c db dc hx hy hi ha (same_parts_at_one b c hi ha x y parts sensed) back n

/-- For a fixed pair of state and world types, every single-valued orbit reading has a
total decoder agreeing at every iterate. -/
def OrbitExtensionAt (T E : Type) : Prop :=
  ∀ (F : T → T) (r : T) (w : Nat → E),
    (∀ j k, Law.orbit F r j = Law.orbit F r k → w j = w k) →
    ∃ f : T → E, ∀ k, f (Law.orbit F r k) = w k

/-- Extension on every decidable-equality state type, for every world type, including
types whose values carry proofs. The universal LPO proof uses a world carrying visit proofs. -/
def OrbitExtension : Prop :=
  ∀ {T E : Type} [DecidableEq T], OrbitExtensionAt T E

section Orbit
variable {T V : Type} [DecidableEq T] (F : T → T) (r : T)

/-- The world's possible values for the calibration, each carrying evidence of a visit. -/
abbrev Visited := {t : T // ∃ k, Law.orbit F r k = t}

/-- The world reading of step k, with k itself witnessing the visit. -/
def visit (k : Nat) : Visited F r := ⟨Law.orbit F r k, k, rfl⟩

/-- A decoder of the visited-state reading decides membership as data by comparing the
decoded state's underlying value with the queried state. -/
def membershipOfDecoder (f : T → Visited F r) (reads : ∀ k, f (Law.orbit F r k) = visit F r k)
    (t : T) : Decidable (∃ k, Law.orbit F r k = t) :=
  match decEq (f t).val t with
  | .isTrue eq => .isTrue (eq ▸ (f t).property)
  | .isFalse ne => .isFalse fun ⟨k, eq⟩ =>
      ne (eq ▸ (congrArg Subtype.val (reads k) : (f (Law.orbit F r k)).val = Law.orbit F r k))

/-- With membership decided as data, search the decidable step test on a positive branch
and use step zero's reading elsewhere. Propositional LPO supplies a disjunction in Prop.
Lean's elimination rule for that disjunction does not produce the Decidable data used here.
Whether propositional LPO implies extension by another argument remains open here. -/
def orbitDecoder (member : ∀ t, Decidable (∃ k, Law.orbit F r k = t)) (w : Nat → V) (t : T) : V :=
  match member t with
  | .isTrue found =>
    w (Onward.search (fun k => decide (Law.orbit F r k = t))
      (found.elim fun k eq => ⟨k, decide_eq_true eq⟩)).val
  | .isFalse _ => w 0

/-- With decidable orbit membership and a single-valued reading, the search decoder agrees
with the reading at every iterate. -/
theorem orbitDecoder_reads (member : ∀ t, Decidable (∃ k, Law.orbit F r k = t)) (w : Nat → V)
    (single : ∀ j k, Law.orbit F r j = Law.orbit F r k → w j = w k) (k : Nat) :
    orbitDecoder F r member w (Law.orbit F r k) = w k := by
  unfold orbitDecoder
  cases member (Law.orbit F r k) with
  | isTrue found =>
    let test := fun j => decide (Law.orbit F r j = Law.orbit F r k)
    have hit : ∃ j, test j = true := found.elim fun j eq => ⟨j, decide_eq_true eq⟩
    exact single _ k (of_decide_eq_true (Onward.search test hit).property)
  | isFalse no => exact (no ⟨k, rfl⟩).elim

end Orbit

namespace Hit

/-- Count until a tested bit is true, then stay at none. -/
def step (s : Nat → Bool) : Option Nat → Option Nat
  | some n => if s n = true then none else some (n + 1)
  | none => none

/-- At time n the counter is either n or has stopped with evidence of a true bit. -/
theorem counter_spec (s : Nat → Bool) (n : Nat) :
    match Law.orbit (step s) (some 0) n with
    | some j => j = n
    | none => ∃ j, s j = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change match step s (Law.orbit (step s) (some 0) n) with
           | some j => j = n + 1
           | none => ∃ j, s j = true
    cases h : Law.orbit (step s) (some 0) n with
    | none => rw [h] at ih; exact ih
    | some j =>
      rw [h] at ih
      change j = n at ih
      subst j
      change match (if s n = true then none else some (n + 1)) with
             | some j => j = n + 1
             | none => ∃ j, s j = true
      cases decEq (s n) true with
      | isTrue yes => rw [if_pos yes]; exact ⟨n, yes⟩
      | isFalse no => rw [if_neg no]

/-- The absorbing state is reached exactly when some tested bit is true. -/
theorem visits_none_iff (s : Nat → Bool) :
    (∃ k, Law.orbit (step s) (some 0) k = none) ↔ ∃ n, s n = true := by
  constructor
  · rintro ⟨k, atNone⟩
    have h := counter_spec s k
    rw [atNone] at h
    exact h
  · rintro ⟨n, yes⟩
    refine ⟨n + 1, ?_⟩
    change step s (Law.orbit (step s) (some 0) n) = none
    cases h : Law.orbit (step s) (some 0) n with
    | none => rfl
    | some j =>
      have hj := counter_spec s n
      rw [h] at hj
      change j = n at hj
      exact hj ▸ (if_pos yes : step s (some n) = none)

/-- Under orbit extension for Option Nat states and a fixed world V, any labelling
of indices with values in V and any default give a value v. Whenever a bit is true
somewhere, v is the label of the hit found by the same search. -/
theorem stopped_label {V : Type} (extend : OrbitExtensionAt (Option Nat) V)
    (s : Nat → Bool) (label : Nat → V) (initial : V) :
    ∃ v : V, ∀ hit : ∃ n, s n = true, v = label (Onward.search s hit).val := by
  let read : Visited (step s) (some 0) → V
    | ⟨some _, _⟩ => initial
    | ⟨none, reached⟩ => label (Onward.search s ((visits_none_iff s).mp reached)).val
  let w := fun k => read (visit (step s) (some 0) k)
  obtain ⟨f, reads⟩ := extend (step s) (some 0) w
    (fun _ _ eq => congrArg read (Subtype.ext eq))
  refine ⟨f none, ?_⟩
  intro hit
  obtain ⟨k, eq⟩ := (visits_none_iff s).mpr hit
  have atStop : visit (step s) (some 0) k = ⟨none, ⟨k, eq⟩⟩ := Subtype.ext eq
  exact (congrArg f eq).symm.trans ((reads k).trans (congrArg read atStop))

end Hit

/-- With Option Nat states, extension for Boolean-valued readings gives LLPO.
The stopped bit is the parity of the unique true index if it exists. -/
theorem llpo_of_bool_orbit_extension (extend : OrbitExtensionAt (Option Nat) Bool) : LLPO := by
  intro s once
  obtain ⟨v, reads⟩ := Hit.stopped_label extend s Pulse.even false
  have parity (j : Nat) (yes : s j = true) : v = Pulse.even j := by
    have hit : ∃ n, s n = true := ⟨j, yes⟩
    exact (reads hit).trans (congrArg Pulse.even (once _ j (Onward.search s hit).property yes))
  cases v with
  | false => exact .inl fun n => Clear.false_of_not _ fun yes =>
      Bool.noConfusion ((parity _ yes).trans (Pulse.even_even n))
  | true => exact .inr fun n => Clear.false_of_not _ fun yes =>
      Bool.noConfusion ((parity _ yes).trans (Pulse.even_odd n))

/-- With Option Nat states and Nat worlds, extension gives full LPO. Whenever a hit exists,
the decoder at the stopped state gives a hit index. Testing the bit at that index decides
whether the sequence contains a true bit. -/
theorem lpo_of_nat_orbit_extension (extend : OrbitExtensionAt (Option Nat) Nat) : LPO := by
  intro s
  obtain ⟨v, reads⟩ := Hit.stopped_label extend s id 0
  cases Clear.cases (s v) with
  | inr yes => exact .inl ⟨v, yes⟩
  | inl no =>
    refine .inr fun j => Clear.false_of_not _ fun yes => ?_
    have hit : ∃ n, s n = true := ⟨j, yes⟩
    exact Clear.not_both no ((congrArg s (reads hit)).trans (Onward.search s hit).property)

/-- Universal extension of single-valued orbit readings for all decidable-equality state types and all world
types gives LPO. The proof specializes the world to a subtype carrying a visit proof
and tests the decoder at the absorbing counter state. -/
theorem lpo_of_orbit_extension (extend : OrbitExtension) : LPO := by
  intro s
  let F := Hit.step s
  obtain ⟨f, reads⟩ := extend F (some 0) (visit F (some 0))
    (fun _ _ eq => Subtype.ext eq)
  cases membershipOfDecoder F (some 0) f reads none with
  | isTrue hit => exact .inl ((Hit.visits_none_iff s).mp hit)
  | isFalse no =>
    exact .inr fun n => Clear.false_of_not _ fun yes => no ((Hit.visits_none_iff s).mpr ⟨n, yes⟩)

namespace OrbitBlanket

variable {T : Type} [DecidableEq T] (F : T → T) (r : T)

/-- Advance a visited state, carrying the successor visit. -/
def advance (e : Visited F r) : Visited F r :=
  ⟨F e.val, e.property.elim fun k eq => ⟨k + 1, congrArg F eq⟩⟩

/-- The sensor marks a disagreement between active and world values. A present sensory
value resets both steps to the start. At none both take the specified orbit step. -/
def law : Blanketed Unit (Option T) T (Visited F r) where
  nextInternal _ _ _ := ()
  nextActive _ s a := match s with | some _ => r | none => F a
  nextSensory _ a e := RequisiteVariety.mark e.val a
  nextExternal s _ e := match s with | some _ => visit F r 0 | none => advance F r e

/-- A reset at zero aligns the first held step with iterate zero. -/
def start : Parts Unit (Option T) T (Visited F r) := ⟨(), some r, r, visit F r 0⟩

/-- Every pair of configurations with equal blanket histories has equal initial world,
since each column of the sensory comparison distinguishes all visited values. -/
theorem detects : Detects (law F r) :=
  detects_of_apart _ fun _ a e e' eq => Subtype.ext (mark_apart a e.val e'.val eq)

/-- At step one plus k the sensor is none, the active part is iterate k, and the world
is precisely that visit. -/
theorem course_at (k : Nat) :
    (law F r).course (start F r) (1 + k) =
      ⟨(), none, Law.orbit F r k, visit F r k⟩ := by
  induction k with
  | zero =>
    change (Parts.mk () (RequisiteVariety.mark r r) r (visit F r 0)) = _
    rw [mark_self]
    rfl
  | succ k ih =>
    change (law F r).step ((law F r).course (start F r) (1 + k)) = _
    rw [ih]
    change (Parts.mk () (RequisiteVariety.mark (Law.orbit F r k) (Law.orbit F r k))
      (Law.orbit F r (k + 1)) (visit F r (k + 1))) = _
    rw [mark_self]

/-- The comparison sensor holds at none from step one. -/
theorem held : HeldAt (law F r) none (start F r) := fun k =>
  (congrArg Parts.sensory (course_one_add _ _ k)).symm.trans
    (congrArg Parts.sensory (course_at F r k))

/-- MP2's frozen reading for this held, detecting blanket is exactly the visited-state
reading, indexed by the active part of the regulator. -/
theorem frozen_reading_iff (a : T) (e : Visited F r) :
    FrozenReading (law F r) none (start F r) ((), a) e ↔
      ∃ k, Law.orbit F r k = a ∧ visit F r k = e := by
  have parts (k : Nat) : Law.orbit (frozen (law F r) none)
      (agentParts ((law F r).course (start F r) 1)) k = ((), Law.orbit F r k) :=
    (held_runs_frozen _ (held F r) k).symm.trans (congrArg agentParts (course_at F r k))
  have world (k : Nat) := congrArg Parts.external (course_at F r k)
  constructor
  · rintro ⟨k, atPair, atWorld⟩
    exact ⟨k, congrArg Prod.snd ((parts k).symm.trans atPair), (world k).symm.trans atWorld⟩
  · rintro ⟨k, atState, atWorld⟩
    exact ⟨k, (parts k).trans (congrArg (fun t => ((), t)) atState), (world k).trans atWorld⟩

end OrbitBlanket

/-- The principle asking for a total decoder of each held, detecting blanket with
decidable equality of regulator parts, for every world type including those whose parts
carry proofs. Agreement on the frozen reading at a world carrying visit proofs is used
in the deduction of LPO. -/
def HeldReadingExtension : Prop :=
  ∀ {I S A E : Type} [DecidableEq I] [DecidableEq A] (b : Blanketed I S A E) (o : S)
    (x : Parts I S A E), Detects b → HeldAt b o x →
    ∃ m : I × A → E, ∀ r e, FrozenReading b o x r e → m r = e

/-- Total decoding for every held, detecting blanket with decidable regulator equality
is equivalent to total extension of every single-valued orbit reading with decidable state
equality. The visited-state blanket turns a total model into a membership decision. -/
theorem held_extension_iff_orbit_extension : HeldReadingExtension ↔ OrbitExtension := by
  constructor
  · intro total T V inst F r w single
    obtain ⟨m, reads⟩ := total (OrbitBlanket.law F r) none (OrbitBlanket.start F r)
      (OrbitBlanket.detects F r) (OrbitBlanket.held F r)
    let member := membershipOfDecoder F r (fun t => m ((), t)) fun k =>
      reads _ _ ((OrbitBlanket.frozen_reading_iff F r _ _).mpr ⟨k, rfl, rfl⟩)
    exact ⟨orbitDecoder F r member w, orbitDecoder_reads F r member w single⟩
  · intro extend I S A E di da b o x detects held
    obtain ⟨m, reads⟩ := extend (frozen b o) (agentParts (b.course x 1))
      (fun k => (b.course x (1 + k)).external) (world_of_frozen b detects held held)
    exact ⟨m, fun _ _ ⟨k, eq, value⟩ => (congrArg m eq).symm.trans ((reads k).trans value)⟩

/-- A total model for every held, detecting blanket with decidable regulator equality gives LPO. -/
theorem lpo_of_held_extension (total : HeldReadingExtension) : LPO :=
  lpo_of_orbit_extension (held_extension_iff_orbit_extension.mp total)

/-- Universal extension of single-valued orbit readings with decidable state equality gives LLPO. -/
theorem llpo_of_orbit_extension (extend : OrbitExtension) : LLPO :=
  LLPO.of_lpo (lpo_of_orbit_extension extend)

/-- Total decoding for all held, detecting blankets with decidable regulator equality gives LLPO. -/
theorem llpo_of_held_extension (total : HeldReadingExtension) : LLPO :=
  LLPO.of_lpo (lpo_of_held_extension total)

end InternalModelSufficiency
end Becoming
