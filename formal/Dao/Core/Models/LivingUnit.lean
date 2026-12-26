import Dao.Core.Kernel.Unit

/-!
# A Unit Whose Body Holds Its Start and Keeps Moving

**Main theorem.** `stationBodyIff`: the body of `stationUnit` is exactly the set of states with a positive pooled store, holding its start while its window merges distinct states on one run.

**Two general facts about a `Unit.Triple`.** From every state of the body the triple's process
can step, and every state it reaches is again in the body and can step (`bodyLives`). If the
triple is `AsWhole` and its guard is constant on every fibre of the window, the invariance kernel
of the live guard lies in the body (`bodyOfLiveKernel`), so in `JointKernel.fourLevels` none of
the three inclusions is strict.

**Two stations.** A state is a pair of natural-number stores. A step moves one unit from one
station to the other: the two stations take opposite local moves (`localMove`), one gives a unit
and the other receives it. The window reads the pooled store and the parity of the left store;
the guard is "the pooled store is positive". As a `Unit.Triple` (`stationUnit`):

* the local balance equations give conservation of the pooled store, and every step flips the
  visible parity (`stationConserves`, `stationFlipsParity`);
* the body is exactly the set of states with a positive pooled store (`stationBodyIff`), so it
  contains the start `(2, 0)` (`stationCore`);
* the window merges distinct states of one run inside the body: `(2, 0)` reaches `(0, 2)` through
  `(1, 1)`, and both read `(2, false)` (`stationWindowLossy`);
* from every state of the body there is a run that never ends, never leaves the body, and changes
  the reading at every step (`stationRunsForever`); the body is every stocked state;
* it is `AsWhole` (`stationAsWhole`), and the observed process on readings steps from `(n, b)`
  exactly to `(n, !b)` when `n` is positive (`stationOuterStepIff`);
* the four sets of `JointKernel.fourLevels` for its live guard coincide, each being the set of
  stocked states (`stationLevels`), because the guard is preserved by every step, constant on
  every fibre, and implies a step.

What the unit does **not** show. The guard is not constant on the carrier
(`stationGuardNotConstant`), but it is preserved by every step and constant on every fibre, and
its only failing state `(0, 0)` has no step in or out (`stationGuardKept`). The pooled store is
conserved by every step and read by the window, so every level set of it is closed under steps
and under fibres in both directions. On everything the seed can reach, by steps or by jumps
inside fibres, the guard therefore holds. The unit shows a body that holds its start and keeps
moving under a window that merges states of one run; it does not show a guard that can be lost.
It is a mechanism sample, not a theorem about any `CoupledZiWeb`.

Everything here is built over the standard theory of knowledge and time on a transition system;
no new mathematics is claimed.
-/

namespace Dao.Core.Models.LivingUnit

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit

universe u v w

/-! ## 1. Two facts about every triple -/

section General

variable {S : Type u} {A : Type v} {O : Type w}

/-- From every state of the body the process can step, and every state it reaches is again in
the body and can step. -/
theorem bodyLives (T : Triple S A O) (s : S) (h : T.body s) :
    CanStep T.proc s ∧ ∀ t, Reach T.proc s t → T.body t ∧ CanStep T.proc t :=
  ⟨(T.bodyCert.1.within s h).2,
   fun t hr =>
     have ht : T.body t := T.bodyCert.1.closed.reach hr h
     ⟨ht, (T.bodyCert.1.within t ht).2⟩⟩

/-- If the triple is `AsWhole` and its guard is constant on every fibre of the window, the
invariance kernel of the live guard lies in the body. -/
theorem bodyOfLiveKernel (T : Triple S A O) (hI : T.AsWhole)
    (hG : Closed (fun a b => T.window a = T.window b) T.guard) :
    ∀ s, ViabilityKernel T.proc T.liveGuard s → T.body s :=
  (jointKernelExactIff T.proc T.window T.liveGuard).mpr
    (kernelClosedOfReachLift (reachLiftOfFiberLift hI)
      (fun a ha b e => ⟨hG a ha.1 b e, canStepClosedOfFiberLift hI a ha.2 b e⟩))

end General

/-! ## 2. Two stations -/

/-- One station's local move: `false` gives one unit away, `true` receives one. -/
def localMove : Bool → Nat → Nat → Prop
  | false, n, m => n = m + 1
  | true, n, m => m = n + 1

/-- The two stations take opposite local moves. -/
def stations : Process (Nat × Nat) Unit where
  step s _ t := ∃ d : Bool, localMove d s.1 t.1 ∧ localMove (!d) s.2 t.2

/-- The pooled store. -/
def pooled (s : Nat × Nat) : Nat := s.1 + s.2

/-- Parity of a natural number, `false` at `0`. -/
def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

/-- The window: the pooled store and the parity of the left store. -/
def reading (s : Nat × Nat) : Nat × Bool := (pooled s, parity s.1)

/-- The guard: the pooled store is positive. -/
def stocked (s : Nat × Nat) : Prop := 0 < pooled s

/-- The unit: process `stations`, window `reading`, guard `stocked`. -/
def stationUnit : Triple (Nat × Nat) Unit (Nat × Bool) := ⟨stations, reading, stocked⟩

/-- A step needs a positive pooled store and keeps the pooled store. -/
theorem stationConserves {s t : Nat × Nat} {a : Unit} (h : stations.step s a t) :
    0 < pooled s ∧ pooled t = pooled s := by
  obtain ⟨d, hl, hr⟩ := h
  cases d with
  | false =>
    have hl' : s.1 = t.1 + 1 := hl
    have hr' : t.2 = s.2 + 1 := hr
    have e : pooled s = pooled t := by
      unfold pooled
      rw [hl', hr', Nat.succ_add]
      exact (Nat.add_succ _ _).symm
    have pos : 0 < pooled s := by
      unfold pooled
      rw [hl', Nat.succ_add]
      exact Nat.zero_lt_succ _
    exact ⟨pos, e.symm⟩
  | true =>
    have hl' : t.1 = s.1 + 1 := hl
    have hr' : s.2 = t.2 + 1 := hr
    have e : pooled s = pooled t := by
      unfold pooled
      rw [hl', hr', Nat.succ_add]
      exact Nat.add_succ _ _
    have pos : 0 < pooled s := by
      unfold pooled
      rw [hr']
      exact Nat.zero_lt_succ _
    exact ⟨pos, e.symm⟩

/-- Every step flips the parity of the left store. -/
theorem stationFlipsParity {s t : Nat × Nat} {a : Unit} (h : stations.step s a t) :
    parity t.1 = !(parity s.1) := by
  obtain ⟨d, hl, _⟩ := h
  cases d with
  | false =>
    have hl' : s.1 = t.1 + 1 := hl
    rw [hl']
    change parity t.1 = !(!(parity t.1))
    cases parity t.1 <;> rfl
  | true =>
    have hl' : t.1 = s.1 + 1 := hl
    rw [hl']
    rfl

/-- Every step changes the reading from `(n, b)` to `(n, !b)`. -/
theorem stationReadingStep {s t : Nat × Nat} {a : Unit} (h : stations.step s a t) :
    reading t = (pooled s, !(parity s.1)) :=
  Prod.ext (stationConserves h).2 (stationFlipsParity h)

/-- Every step changes the reading. -/
theorem stationReadingMoves {s t : Nat × Nat} {a : Unit} (h : stations.step s a t) :
    reading t ≠ reading s :=
  fun e =>
    have flip : (!(parity s.1)) = parity s.1 :=
      congrArg Prod.snd ((stationReadingStep h).symm.trans e)
    match parity s.1, flip with
    | false, f => Bool.noConfusion f
    | true, f => Bool.noConfusion f

/-- The move chosen from a state: the left store gives if it can, else the right store gives. -/
def next : Nat × Nat → Nat × Nat
  | (l+1, r) => (l, r+1)
  | (0, r+1) => (1, r)
  | (0, 0) => (0, 0)

/-- From a positive pooled store, `next` is a step. -/
theorem nextStep : ∀ s : Nat × Nat, 0 < pooled s → stations.step s () (next s)
  | (_+1, _), _ => ⟨false, rfl, rfl⟩
  | (0, _+1), _ => ⟨true, rfl, rfl⟩
  | (0, 0), h => absurd h (Nat.lt_irrefl 0)

/-- With a positive pooled store the unit can step. -/
theorem stationCanStep {s : Nat × Nat} (h : stocked s) : CanStep stations s :=
  ⟨(), next s, nextStep s h⟩

/-! ## 3. The facts about the unit, and what it does not show -/

/-- The body is exactly the set of states with a positive pooled store. -/
theorem stationBodyIff (s : Nat × Nat) : stationUnit.body s ↔ stocked s :=
  ⟨fun h => ((stationUnit.bodyCert).1.within s h).1,
   stationUnit.bodyLargest (K := stocked)
     ⟨fun _ hx => ⟨hx, stationCanStep hx⟩,
      fun _ _ _ st _ => Eq.subst (motive := fun n => 0 < n) (stationConserves st).2.symm
        (stationConserves st).1⟩
     (fun _ hx _ e => Eq.subst (motive := fun n => 0 < n) (congrArg Prod.fst e) hx) s⟩

/-- The unit with the start `(2, 0)` in its body. -/
def stationCore : ZiCore (Nat × Nat) Unit (Nat × Bool) where
  toTriple := stationUnit
  seed := (2, 0)
  alive := (stationBodyIff (2, 0)).mpr (Nat.zero_lt_succ 1)

/-- The window merges two distinct states of one run inside the body: `(2, 0)` is in the body,
reaches `(0, 2)` through `(1, 1)`, and both read `(2, false)`. -/
theorem stationWindowLossy :
    ∃ s t : Nat × Nat, s ≠ t ∧ stationUnit.body s ∧ Reach stations s t ∧
      stationUnit.window s = stationUnit.window t :=
  have st1 : stations.step (2, 0) () (1, 1) := ⟨false, rfl, rfl⟩
  have st2 : stations.step (1, 1) () (0, 2) := ⟨false, rfl, rfl⟩
  ⟨(2, 0), (0, 2), fun e => Nat.noConfusion (congrArg Prod.fst e), stationCore.alive,
   Reach.trans (Reach.ofStep st1) (Reach.ofStep st2), rfl⟩

/-- The guard is not constant on the carrier: it holds at `(2, 0)` and fails at `(0, 0)`. -/
theorem stationGuardNotConstant :
    ∃ s t : Nat × Nat, stationUnit.guard s ∧ ¬ stationUnit.guard t :=
  ⟨(2, 0), (0, 0), Nat.zero_lt_succ 1, Nat.lt_irrefl 0⟩

/-- The guard cannot be lost: it is preserved by every step and constant on every fibre of the
window, and its only failing state is `(0, 0)`, which has no step out and no step in. -/
theorem stationGuardKept :
    (∀ s a t, stations.step s a t → (stocked s ↔ stocked t)) ∧
    (∀ s t, reading s = reading t → (stocked s ↔ stocked t)) ∧
    (∀ s, ¬ stocked s →
      s = (0, 0) ∧ (∀ a t, ¬ stations.step s a t) ∧ (∀ a t, ¬ stations.step t a s)) :=
  ⟨fun _ _ _ st =>
     ⟨fun _ => Eq.subst (motive := fun n => 0 < n) (stationConserves st).2.symm
        (stationConserves st).1,
      fun _ => (stationConserves st).1⟩,
   fun _ _ e =>
     ⟨fun h => Eq.subst (motive := fun n => 0 < n) (congrArg Prod.fst e) h,
      fun h => Eq.subst (motive := fun n => 0 < n) (congrArg Prod.fst e).symm h⟩,
   fun s hs =>
     ⟨match s, hs with
      | (0, 0), _ => rfl
      | (_+1, _), h => absurd (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right _ _)) h
      | (0, _+1), h => absurd (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_left _ _)) h,
      fun _ _ st => hs (stationConserves st).1,
      fun _ _ st => hs (Eq.subst (motive := fun n => 0 < n) (stationConserves st).2.symm
        (stationConserves st).1)⟩⟩

/-- The run that takes the move `next` at every step. -/
def nextRun (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | n+1 => next (nextRun s n)

/-- From every state of the body there is a run that steps at every time, never leaves the body,
and changes the reading at every step. -/
theorem stationRunsForever (s : Nat × Nat) (h : stationUnit.body s) :
    ∃ run : Nat → Nat × Nat, run 0 = s ∧
      ∀ n, stations.step (run n) () (run (n+1)) ∧ stationUnit.body (run n) ∧
        reading (run (n+1)) ≠ reading (run n) :=
  have inBody : ∀ n, stationUnit.body (nextRun s n) := fun n => by
    induction n with
    | zero => exact h
    | succ n ih =>
      exact (stationUnit.bodyCert).1.closed _ () _
        (nextStep _ ((stationBodyIff _).mp ih)) ih
  ⟨nextRun s, rfl, fun n =>
    have st := nextStep _ ((stationBodyIff _).mp (inBody n))
    ⟨st, inBody n, stationReadingMoves st⟩⟩

/-- The unit is `AsWhole`: states with equal reading have steps to equal readings. -/
theorem stationAsWhole : stationUnit.AsWhole := by
  intro s t e a t' st
  have e' : reading s = reading t := e
  have pos : 0 < pooled s :=
    Eq.subst (motive := fun n => 0 < n) (congrArg Prod.fst e').symm (stationConserves st).1
  refine ⟨next s, nextStep s pos, ?_⟩
  change reading (next s) = reading t'
  have h1 : pooled s = pooled t := congrArg Prod.fst e'
  have h2 : parity s.1 = parity t.1 := congrArg Prod.snd e'
  rw [stationReadingStep (nextStep s pos), stationReadingStep st, h1, h2]

/-- Where the unit sits in `JointKernel.fourLevels` for its live guard: the invariance kernel lies
in the body (`bodyOfLiveKernel`), so the four sets are equal, and each is the set of stocked
states. -/
theorem stationLevels (s : Nat × Nat) :
    (ViabilityKernel stationUnit.proc stationUnit.liveGuard s → stationUnit.body s) ∧
    (ViabilityKernel stationUnit.proc stationUnit.liveGuard s ↔ stocked s) ∧
    (KnowsAlways stationUnit.proc stationUnit.window stationUnit.liveGuard s ↔ stocked s) ∧
    (ViabilityKernel stationUnit.proc
        (KnowsAlways stationUnit.proc stationUnit.window stationUnit.liveGuard) s ↔
      stocked s) :=
  have toBody : ViabilityKernel stationUnit.proc stationUnit.liveGuard s →
      stationUnit.body s :=
    bodyOfLiveKernel stationUnit stationAsWhole
      (fun _ hx _ e => Eq.subst (motive := fun n => 0 < n) (congrArg Prod.fst e) hx) s
  have lv := fourLevels stationUnit.proc stationUnit.window stationUnit.liveGuard s
  have fromBody : stationUnit.body s →
      ViabilityKernel stationUnit.proc
        (KnowsAlways stationUnit.proc stationUnit.window stationUnit.liveGuard) s :=
    lv.1
  ⟨toBody,
   ⟨fun hk => (stationBodyIff s).mp (toBody hk),
    fun hs => lv.2.2 (lv.2.1 (fromBody ((stationBodyIff s).mpr hs)))⟩,
   ⟨fun hk => (stationBodyIff s).mp (toBody (lv.2.2 hk)),
    fun hs => lv.2.1 (fromBody ((stationBodyIff s).mpr hs))⟩,
   ⟨fun hk => (stationBodyIff s).mp (toBody (lv.2.2 (lv.2.1 hk))),
    fun hs => fromBody ((stationBodyIff s).mpr hs)⟩⟩

/-- A state with reading `(n+1, b)`. -/
def witnessOf (n : Nat) : Bool → Nat × Nat
  | false => (0, n+1)
  | true => (1, n)

/-- `witnessOf n b` reads `(n+1, b)`. -/
theorem witnessReading (n : Nat) : ∀ b, reading (witnessOf n b) = (n+1, b)
  | false => congrArg (fun k => (k, false)) (Nat.zero_add (n+1))
  | true => congrArg (fun k => (k, true)) (Nat.add_comm 1 n)

/-- The observed process on readings steps from `z` to `z'` if and only if the pooled reading is
positive and `z'` flips the parity of `z`. -/
theorem stationOuterStepIff (z z' : Nat × Bool) :
    stationUnit.outer.step z () z' ↔ 0 < z.1 ∧ z' = (z.1, !z.2) := by
  constructor
  · intro ⟨s, t, hs, st, ht⟩
    have r := stationReadingStep st
    subst hs
    subst ht
    exact ⟨(stationConserves st).1, r⟩
  · intro ⟨pos, hz'⟩
    obtain ⟨n, b⟩ := z
    cases n with
    | zero => exact absurd pos (Nat.lt_irrefl 0)
    | succ n =>
      have hw := witnessReading n b
      have hp : 0 < pooled (witnessOf n b) := Eq.subst (motive := fun k => 0 < k)
        (congrArg Prod.fst hw).symm (Nat.zero_lt_succ n)
      refine ⟨witnessOf n b, next (witnessOf n b), hw, nextStep _ hp, ?_⟩
      change reading (next (witnessOf n b)) = z'
      have h1 : pooled (witnessOf n b) = n + 1 := congrArg Prod.fst hw
      have h2 : parity (witnessOf n b).1 = b := congrArg Prod.snd hw
      rw [stationReadingStep (nextStep _ hp), hz', h1, h2]

end Dao.Core.Models.LivingUnit
