import Dao.Core.Kernel.Unit

set_option genInjectivity false

/-!
# A Unit Whose Guard Can Be Lost

**Main theorem.** `poolLevels`: in the four-level hierarchy of `JointKernel.fourLevels`, the body, `ViabilityKernel (KnowsAlways)`, and `KnowsAlways` coincide at `{high, low}`, while `ViabilityKernel` strictly includes `lull` (which shares a reading with doomed `ebb`).

The two literal units already in the library leave out what makes a `Unit.ZiCore` worth having.
On `Dao.Core.Models.LandedCatch` the body holds neither starting point; on `Dao.Core.Models.LivingUnit` the guard
is kept by every step and constant on every fibre, so the body is the whole live guard and nothing
can be lost. This module gives one small unit on which the body holds its seed and runs for ever,
the guard can be lost by stepping, the body is strictly smaller than the live guard, the window
merges states of the seed's own run, and the reader is blind to a state that persists. Every fact
is a theorem about the same unit, and the carrier is one weakly connected piece of its transition
graph (`poolLinked`), so no fact is witnessed in a piece the seed cannot touch.

**The unit** (`poolUnit`). Five states (`Pool`):

* `high` and `low` cycle: `high → low → high`;
* `ebb` drains: it may step back to `low` or lose its last unit and step to `dry`;
* `lull` looks like `ebb` but can only step back to `high`;
* `dry` has lost the guard and has no step.

There is no step from the cycling states to the draining ones. The window (`look`) shows whether
the unit is cycling, draining, or empty: `high` and `low` read `steady`, `ebb` and `lull` read
`waning`, `dry` reads `empty`. The guard (`filled`) is "not `dry`", so it is read through the window.
The seed is `high`.

**What it shows.**

1. The body is exactly `{high, low}` (`poolBodyIff`); it holds the seed (`poolCore`), and the run
   `high, low, high, …` steps for ever inside it (`poolRunsForever`).
2. The body is strictly inside the live guard: `ebb` satisfies the guard, can step, is linked to
   the seed, and is outside the body because the run `ebb → dry` loses the guard
   (`poolBodyStrict`).
3. The window is lossy on the body: `high` and `low` are distinct, both in the body, both on the
   seed's run, and read alike (`poolWindowLossy`).
4. The guard is not constant and is lost by the step `ebb → dry` (`poolGuardLost`).
5. In `JointKernel.fourLevels` for the live guard, the joint kernel, the invariance kernel of
   `KnowsAlways`, and `KnowsAlways` are all `{high, low}`, while the invariance kernel is
   `{high, low, lull}` (`poolLevels`). The last inclusion is strict at `lull`: it persists, but it
   reads like `ebb`, which does not (`poolBlindGap`). The first two inclusions are equalities here
   because `{high, low}` is closed under steps and is a whole fibre, so it is a certificate for the
   joint kernel; separating them needs a state that knows now and steps into the blind fibre, which
   `JointKernel.fourSeparates` and `JointKernel.sixSeparates` already supply.
6. The unit is not `AsWhole`: `ebb` and `lull` read alike, `ebb` steps to the reading `empty`, and
   `lull` has no step to it (`poolNotAsWhole`). The outer live kernel still recovers the body
   (`poolOuterExact`). A final variation changes one edge to test why this can happen.

Five states are the fewest for these facts with a strict blind gap: the body needs two distinct
states with one reading, and `ebb` (doomed but live), `dry` (guard lost) and `lull` (persists,
shares a reading with a doomed state) are each outside it and distinct from one another. This is an
argument, not a theorem.

What it does not show. The draining states are not reachable from the seed (no step leads from
cycling to draining), so the body is never left; the unit is a mechanism sample on a finite carrier
and says nothing about any `CoupledZiWeb`. Everything here is built over the standard theory of
knowledge and time on a transition system; no new mathematics is claimed.
-/

namespace Dao.Core.Models.LosableUnit

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit

universe u v

/-! ## 1. Weak connection -/

/-- `t` is joined to `s` by a zigzag of steps of `P`, each taken forward or backward. -/
inductive Linked {S : Type u} {A : Type v} (P : Process S A) (s : S) : S → Prop where
  | refl : Linked P s s
  | fwd {t t' : S} {a : A} : Linked P s t → P.step t a t' → Linked P s t'
  | bwd {t t' : S} {a : A} : Linked P s t → P.step t' a t → Linked P s t'

/-! ## 2. The unit -/

/-- Five states: two that cycle, two that drain, one that is empty. -/
inductive Pool where
  | high | low | ebb | lull | dry

/-- Three readings. -/
inductive Look where
  | steady | waning | empty

/-- Steps `high → low`, `low → high`, `ebb → low`, `ebb → dry`, `lull → high`. -/
inductive PoolStep : Pool → Pool → Prop where
  | fall : PoolStep .high .low
  | rise : PoolStep .low .high
  | recover : PoolStep .ebb .low
  | drain : PoolStep .ebb .dry
  | resume : PoolStep .lull .high

/-- The process with one action. -/
def pool : Process Pool Unit :=
  ⟨fun s _ t => PoolStep s t⟩

/-- The window: `steady` while cycling, `waning` while draining, `empty` when dry. -/
def look : Pool → Look
  | .high => .steady
  | .low => .steady
  | .ebb => .waning
  | .lull => .waning
  | .dry => .empty

/-- The guard: every state but `dry`. -/
def filled : Pool → Prop
  | .high => True
  | .low => True
  | .ebb => True
  | .lull => True
  | .dry => False

/-- The unit: process `pool`, window `look`, guard `filled`. -/
def poolUnit : Triple Pool Unit Look := ⟨pool, look, filled⟩

/-- `{high, low}`. -/
def steady : Pool → Prop
  | .high => True
  | .low => True
  | .ebb => False
  | .lull => False
  | .dry => False

/-- `{high, low, lull}`. -/
def persists : Pool → Prop
  | .high => True
  | .low => True
  | .ebb => False
  | .lull => True
  | .dry => False

/-- The guard is read through the window: it holds exactly when the reading is not `empty`. -/
theorem filledReadable (s : Pool) : filled s ↔ look s ≠ Look.empty :=
  match s with
  | .high => ⟨fun _ e => Look.noConfusion e, fun _ => trivial⟩
  | .low => ⟨fun _ e => Look.noConfusion e, fun _ => trivial⟩
  | .ebb => ⟨fun _ e => Look.noConfusion e, fun _ => trivial⟩
  | .lull => ⟨fun _ e => Look.noConfusion e, fun _ => trivial⟩
  | .dry => ⟨fun h => False.elim h, fun h => h rfl⟩

/-! ## 3. Connection, and two kernels by certificate -/

/-- Every state is linked to the seed `high`: the carrier is one weakly connected piece. -/
theorem poolLinked : ∀ s : Pool, Linked pool Pool.high s
  | .high => .refl
  | .low => .fwd (a := ()) .refl PoolStep.fall
  | .ebb => .bwd (a := ()) (.fwd (a := ()) .refl PoolStep.fall) PoolStep.recover
  | .lull => .bwd (a := ()) .refl PoolStep.resume
  | .dry => .fwd (a := ())
      (.bwd (a := ()) (.fwd (a := ()) .refl PoolStep.fall) PoolStep.recover) PoolStep.drain

/-- `{high, low, lull}` lies in the live guard and is preserved by every step. -/
theorem persistsCert : ViabilityCert pool poolUnit.liveGuard persists :=
  ⟨fun s hs => match s, hs with
     | .high, _ => ⟨trivial, (), Pool.low, PoolStep.fall⟩
     | .low, _ => ⟨trivial, (), Pool.high, PoolStep.rise⟩
     | .lull, _ => ⟨trivial, (), Pool.high, PoolStep.resume⟩
     | .ebb, h => False.elim h
     | .dry, h => False.elim h,
   fun s _ t st hs => match s, t, st, hs with
     | _, _, PoolStep.fall, _ => trivial
     | _, _, PoolStep.rise, _ => trivial
     | _, _, PoolStep.resume, _ => trivial
     | _, _, PoolStep.recover, h => False.elim h
     | _, _, PoolStep.drain, h => False.elim h⟩

/-- `{high, low}` lies in the live guard, is preserved by every step, and is closed under the
fibres of the window. -/
theorem steadyCert :
    ViabilityCert pool poolUnit.liveGuard steady ∧
      Closed (fun a b => look a = look b) steady :=
  ⟨⟨fun s hs => match s, hs with
      | .high, _ => ⟨trivial, (), Pool.low, PoolStep.fall⟩
      | .low, _ => ⟨trivial, (), Pool.high, PoolStep.rise⟩
      | .ebb, h => False.elim h
      | .lull, h => False.elim h
      | .dry, h => False.elim h,
    fun s _ t st hs => match s, t, st, hs with
      | _, _, PoolStep.fall, _ => trivial
      | _, _, PoolStep.rise, _ => trivial
      | _, _, PoolStep.resume, h => False.elim h
      | _, _, PoolStep.recover, h => False.elim h
      | _, _, PoolStep.drain, h => False.elim h⟩,
   fun s hs t e => match s, t, hs, e with
     | _, .high, _, _ => trivial
     | _, .low, _, _ => trivial
     | .high, .ebb, _, e => Look.noConfusion e
     | .high, .lull, _, e => Look.noConfusion e
     | .high, .dry, _, e => Look.noConfusion e
     | .low, .ebb, _, e => Look.noConfusion e
     | .low, .lull, _, e => Look.noConfusion e
     | .low, .dry, _, e => Look.noConfusion e
     | .ebb, _, h, _ => False.elim h
     | .lull, _, h, _ => False.elim h
     | .dry, _, h, _ => False.elim h⟩

/-- `ebb` is not in the invariance kernel of the live guard: it reaches `dry`. -/
theorem ebbDoomed : ¬ ViabilityKernel pool poolUnit.liveGuard Pool.ebb :=
  fun h => (h Pool.dry (Reach.ofStep (a := ()) PoolStep.drain)).1

/-- `dry` is not in the live guard. -/
theorem dryNotLive : ¬ poolUnit.liveGuard Pool.dry :=
  fun h => h.1

/-- The invariance kernel of the live guard is exactly `{high, low, lull}`. -/
theorem poolKernelIff (s : Pool) :
    ViabilityKernel pool poolUnit.liveGuard s ↔ persists s :=
  ⟨fun h => match s, h with
     | .high, _ => trivial
     | .low, _ => trivial
     | .lull, _ => trivial
     | .ebb, h => ebbDoomed h
     | .dry, h => dryNotLive (h Pool.dry (Reach.refl pool Pool.dry)),
   fun h => persistsCert.kernel h⟩

/-! ## 4. The six facts -/

/-- The body is exactly `{high, low}`. -/
theorem poolBodyIff (s : Pool) : poolUnit.body s ↔ steady s :=
  ⟨fun h =>
     have kern : ∀ t, poolUnit.body t → persists t := fun t ht =>
       (poolKernelIff t).mp (jointKernelSubKernel pool look poolUnit.liveGuard t ht)
     match s, h with
     | .high, _ => trivial
     | .low, _ => trivial
     | .ebb, h => kern Pool.ebb h
     | .dry, h => kern Pool.dry h
     | .lull, h => kern Pool.ebb ((poolUnit.bodyCert).2 Pool.lull h Pool.ebb rfl),
   poolUnit.bodyLargest steadyCert.1 steadyCert.2 s⟩

/-- The unit with the seed `high` in its body. -/
def poolCore : ZiCore Pool Unit Look where
  toTriple := poolUnit
  seed := Pool.high
  alive := (poolBodyIff Pool.high).mpr trivial

/-- The seed's run: `high` at even times, `low` at odd times. -/
def seedState : Nat → Pool
  | 0 => .high
  | 1 => .low
  | n+2 => seedState n

/-- Each time step of the seed's run is a step of `pool`. -/
theorem seedStep : ∀ n, pool.step (seedState n) () (seedState (n+1))
  | 0 => PoolStep.fall
  | 1 => PoolStep.rise
  | n+2 => seedStep n

/-- Every state of the seed's run is in `{high, low}`. -/
theorem seedSteady : ∀ n, steady (seedState n)
  | 0 => trivial
  | 1 => trivial
  | n+2 => seedSteady n

/-- The seed's run as a `Run` of `pool`. -/
def seedRun : Run pool where
  state := seedState
  act := fun _ => ()
  step := seedStep

/-- **Fact 1.** The body holds the seed, and the seed's run `high, low, high, …` starts at the seed,
steps at every time, and never leaves the body. -/
theorem poolRunsForever :
    poolUnit.body poolCore.seed ∧ seedRun.state 0 = poolCore.seed ∧
      ∀ n, pool.step (seedRun.state n) () (seedRun.state (n+1)) ∧ poolUnit.body (seedRun.state n) :=
  ⟨poolCore.alive, rfl, fun n => ⟨seedStep n, (poolBodyIff _).mpr (seedSteady n)⟩⟩

/-- **Fact 2.** The body is strictly inside the live guard: `ebb` is linked to the seed, satisfies
the guard, can step, is not in the body, and the run `ebb → dry` loses the guard. -/
theorem poolBodyStrict :
    (∀ s, poolUnit.body s → poolUnit.liveGuard s) ∧
    Linked pool poolCore.seed Pool.ebb ∧ poolUnit.liveGuard Pool.ebb ∧ ¬ poolUnit.body Pool.ebb ∧
      Trace pool Pool.ebb [()] Pool.dry ∧ ¬ poolUnit.guard Pool.dry :=
  ⟨(poolUnit.bodyCert).1.within, poolLinked Pool.ebb,
   ⟨trivial, (), Pool.low, PoolStep.recover⟩,
   fun h => (poolBodyIff Pool.ebb).mp h,
   .cons PoolStep.drain (.nil Pool.dry), fun h => h⟩

/-- **Fact 3.** The window is lossy on the body: `high` and `low` are distinct, both on the seed's
run, both in the body, and read alike. -/
theorem poolWindowLossy :
    Pool.high ≠ Pool.low ∧ seedRun.state 0 = Pool.high ∧ seedRun.state 1 = Pool.low ∧
      poolUnit.body Pool.high ∧ poolUnit.body Pool.low ∧
      poolUnit.window Pool.high = poolUnit.window Pool.low :=
  ⟨fun e => Pool.noConfusion e, rfl, rfl, (poolBodyIff _).mpr trivial,
   (poolBodyIff _).mpr trivial, rfl⟩

/-- **Fact 4.** The guard is not constant and is lost by a step: `ebb` satisfies it, steps to
`dry`, and `dry` does not. -/
theorem poolGuardLost :
    ∃ s a t, poolUnit.guard s ∧ poolUnit.proc.step s a t ∧ ¬ poolUnit.guard t :=
  ⟨Pool.ebb, (), Pool.dry, trivial, PoolStep.drain, fun h => h⟩

/-- **Fact 5, the levels.** For the live guard, the joint kernel (the body), the invariance kernel
of `KnowsAlways`, and `KnowsAlways` are each `{high, low}`; the invariance kernel is
`{high, low, lull}`. -/
theorem poolLevels (s : Pool) :
    (JointKernel pool look poolUnit.liveGuard s ↔ steady s) ∧
    (ViabilityKernel pool (KnowsAlways pool look poolUnit.liveGuard) s ↔ steady s) ∧
    (KnowsAlways pool look poolUnit.liveGuard s ↔ steady s) ∧
    (ViabilityKernel pool poolUnit.liveGuard s ↔ persists s) :=
  have lv := fourLevels pool look poolUnit.liveGuard s
  have knowsOnly : KnowsAlways pool look poolUnit.liveGuard s → steady s := fun h =>
    match s, h with
    | .high, _ => trivial
    | .low, _ => trivial
    | .ebb, h => ebbDoomed (h Pool.ebb rfl)
    | .lull, h => ebbDoomed (h Pool.ebb rfl)
    | .dry, h => dryNotLive (h Pool.dry rfl Pool.dry (Reach.refl pool Pool.dry))
  have fromSteady : steady s → JointKernel pool look poolUnit.liveGuard s :=
    (poolBodyIff s).mpr
  ⟨poolBodyIff s,
   ⟨fun h => knowsOnly (lv.2.1 h), fun h => lv.1 (fromSteady h)⟩,
   ⟨knowsOnly, fun h => lv.2.1 (lv.1 (fromSteady h))⟩,
   poolKernelIff s⟩

/-- **Fact 5, the strict inclusion (the blind gap).** `lull` is in the invariance kernel of the
live guard, reads like `ebb`, which is not, and so is not in `KnowsAlways`; hence the inclusion of
`KnowsAlways` in the invariance kernel is strict. -/
theorem poolBlindGap :
    ViabilityKernel pool poolUnit.liveGuard Pool.lull ∧ look Pool.lull = look Pool.ebb ∧
      ¬ ViabilityKernel pool poolUnit.liveGuard Pool.ebb ∧
      ¬ KnowsAlways pool look poolUnit.liveGuard Pool.lull :=
  ⟨(poolKernelIff _).mpr trivial, rfl, ebbDoomed, fun h => ebbDoomed (h Pool.ebb rfl)⟩

/-- **Fact 6.** The unit is not `AsWhole`: `lull` and `ebb` read alike, `ebb` steps to `dry`, and
no step of `lull` reaches the reading `empty`. -/
theorem poolNotAsWhole : ¬ poolUnit.AsWhole :=
  fun h => match h Pool.lull Pool.ebb rfl () Pool.dry PoolStep.drain with
    | ⟨.high, _, e⟩ => Look.noConfusion e
    | ⟨.low, st, _⟩ => nomatch st
    | ⟨.ebb, st, _⟩ => nomatch st
    | ⟨.lull, st, _⟩ => nomatch st
    | ⟨.dry, st, _⟩ => nomatch st

/-- The original pool needs no exact matching of labelled steps to recover its body. -/
theorem poolOuterExact (s : Pool) :
    poolUnit.body s ↔ poolUnit.outerLive (· ≠ .empty) (look s) := by
  refine (poolUnit.outerExactIff (· ≠ Look.empty) filledReadable).mpr ?_ s
  intro t h
  cases t with
  | high => exact ⟨(), .low, PoolStep.fall⟩
  | low => exact ⟨(), .high, PoolStep.rise⟩
  | ebb => exact ⟨(), .low, PoolStep.recover⟩
  | lull => exact ⟨(), .high, PoolStep.resume⟩
  | dry => exact False.elim ((h _ (Reach.refl _ _)).1 rfl)

/-- Replace `lull → high` by `ebb → lull`. Now the very same reading can hide a
stop one step later. It was already rejected because `ebb` can drain. The graph
stays weakly connected and the body still contains the seed. -/
theorem exactDespiteHiddenStop :
    let T : Triple Pool Unit Look :=
      ⟨⟨fun s a t => s ≠ .lull ∧ (pool.step s a t ∨ (s = .ebb ∧ t = .lull))⟩, look, filled⟩
    (∀ s, T.body s ↔ T.outerLive (· ≠ .empty) (look s)) ∧
      T.body .high ∧ (∀ s, Linked T.proc .high s) ∧
      ¬ Closed (fun a b => look a = look b) (CanStep T.proc) := by
  intro T
  have running : Pool.ebb ≠ .lull := fun e => Pool.noConfusion e
  have drain : T.proc.step .ebb () .dry := ⟨running, .inl PoolStep.drain⟩
  have stop : T.proc.step .ebb () .lull := ⟨running, .inr ⟨rfl, rfl⟩⟩
  have can : ∀ s, steady s → CanStep T.proc s := by
    intro s hs
    obtain ⟨a, t, st⟩ := (steadyCert.1.within _ hs).2
    exact ⟨a, t, fun e => Eq.subst (motive := steady) e hs, .inl st⟩
  refine ⟨(T.outerExactIff (· ≠ Look.empty) filledReadable).mpr ?_, ?_, ?_, ?_⟩
  · intro t h
    have loss : T.outer.step .waning () .empty := ⟨.ebb, .dry, rfl, drain, rfl⟩
    cases t with
    | high | low => exact can _ trivial
    | ebb | lull => exact False.elim ((h _ (Reach.ofStep loss)).1 rfl)
    | dry => exact False.elim ((h _ (Reach.refl _ _)).1 rfl)
  · refine T.bodyLargest (K := steady)
      ⟨fun t h => ⟨(steadyCert.1.within _ h).1, can t h⟩, ?_⟩ steadyCert.2 .high trivial
    rintro t a u ⟨_, st | ⟨rfl, _⟩⟩ h
    · exact steadyCert.1.closed t a u st h
    · exact False.elim h
  · have low : Linked T.proc .high .low :=
      .fwd (a := ()) .refl ⟨fun e => Pool.noConfusion e, .inl PoolStep.fall⟩
    have ebb : Linked T.proc .high .ebb :=
      .bwd (a := ()) low ⟨running, .inl PoolStep.recover⟩
    intro s
    cases s with
    | high => exact .refl
    | low => exact low
    | ebb => exact ebb
    | lull => exact .fwd ebb stop
    | dry => exact .fwd ebb drain
  · intro closed
    obtain ⟨_, _, st⟩ := closed .ebb ⟨(), .dry, drain⟩ .lull rfl
    exact st.1 rfl

end Dao.Core.Models.LosableUnit
