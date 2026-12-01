import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.Kernel.Enriched
import Becoming.GrammarMap
import Becoming.LobFrame
import Becoming.FitCheck.KeptTwoValued

/-!
# Fit check: one inequality at two kinds of value (scratch, not a module of the package)

The question (Ren, 30 November 2026): does one thing connect the whole picture?

**Result: this candidate does not.** The candidate was that the kernel's dissipation inequality
(`DiscreteDissipative.dissipative`) lies under both the keeping laws and the accounting laws, and
that what separates the two is when a loop is sound. An independent read (Opus, read-only) found
that it connects a small part and regroups the rest. This head is written after that read.

What the file proves, each with its premises:

1. **An unfolding.** Over the two-valued scale the inequality reads as an assume–guarantee step: if
   the state held and the assumption held, the next state holds and the guarantee holds
   (`dissipation_iff_assume_guarantee`, which is `and_true_iff'` twice; `step_assume_guarantee`;
   `contractSystem`).
2. **The two kinds of scale exclude each other.** An `OrderedScale` with `add a a = a` for every
   `a` that is also `RightCancellative` has every value both `≤ zero` and `≥ zero`
   (`idempotent_cancellative_trivial`; the standard fact that an idempotent cancellative monoid is
   trivial). `boolScale` is of the first kind (`boolScale_idempotent`); `Nat` of the second (the
   kernel's `natOrderedScale_rightCancellative`).
3. **Over truth values, `draw ≤ supply` at the same step does not keep the sublevel, even when the
   flows are not vacuous.** `selfConfirm` is one system whose assumption and guarantee are the same
   signal, true at time 0 only. It meets `draw ≤ supply` at every state, its invariant and its
   assumption hold at time 0, and its invariant fails at time 2
   (`selfConfirm_neutral_not_invariant`, `same_step_loop_unsound`). Over `Nat` the same premise
   keeps every sublevel, by cancellation (the kernel's `nat_neutral_pair_invariant`).
4. **Over truth values, the same wiring with one step of delay is sound along a run.** For two
   systems over the two-valued scale (at the same universe levels), each with a run: if both
   invariants AND both assumptions hold at time 0, and each one's guarantee at time `t` gives the
   other's assumption at time `t + 1`, then both invariants and both assumptions hold at every
   time (`delayed_loop_sound`; ordinary induction on time, using both wires). `selfConfirm` with
   `confirmRun`, taken for both systems, meets every premise of this law except the delayed wire.
5. **Beside it, not joined to it.** If `P` holds wherever `Q` holds at every successor and `Q`
   wherever `P` does, both hold at a point that ends on every branch
   (`circular_contracts_sound`, which is the Löb lane's `lob_rule_iff` at `fun y => P y ∧ Q y`);
   on one reflexive point the premise holds of a false predicate
   (`circular_contracts_unsound_at_loop`). No statement here has item 4 as a case of this one, and
   nothing in it mentions `DiscreteDissipative`.

How far the candidate reaches among the laws of the 29 November proposal (the reader's count, not
recounted): by unfolding, the one-step form of *kept along reach*; by proof in the kernel, the `≤`
relative of *balance over a stretch* (`nat_stretch_balance`) and the pair composition
(`coupledPair`). Not connected: the greatest kept region, the equality form of balance, descent,
drawdown of a family, the judge through a summary, alike off the closure of a difference, the lock,
the firewall beyond its being `Closed`, the diagonal, the pigeonhole, turning too late.

So what separates keeping from accounting, as far as this file shows, is cancellation (item 2 and
item 3), which the first fit check had already found. Items 4 and 5 say how a truth-valued loop
can still be made sound; they are two inductions set side by side.

Readings, not proved: that a lock is a truth-valued loop with nothing grounding it; that the
diagonal joins through Löb (the lane's `lob_of_fixed` and `curry_of_lob`, not read by this file).
-/

namespace Becoming.FitCheck.OneInequality

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.LobFrame
open Becoming.FitCheck.KeptTwoValued

universe u v w z

/-! ## 1. Over truth values the inequality reads as an assume–guarantee step -/

/-- Unfolding of the dissipation inequality at the two-valued scale. -/
theorem dissipation_iff_assume_guarantee (s' g s a : Bool) :
    boolScale.le (boolScale.add s' g) (boolScale.add s a) ↔
      (s = true ∧ a = true → s' = true ∧ g = true) :=
  ⟨fun h hs => (and_true_iff' s' g).mp (h ((and_true_iff' s a).mpr hs)),
   fun h e => (and_true_iff' s' g).mpr (h ((and_true_iff' s a).mp e))⟩

/-- Every step of a system over the two-valued scale is an assume–guarantee step. -/
theorem step_assume_guarantee {X : Type u} {U : Type v} {Y : Type w}
    (D : DiscreteDissipative Bool boolScale X U Y) {x x' : X} {a : U} (hStep : D.step x a x') :
    D.storage x = true ∧ D.draw a (D.out x a) = true →
      D.storage x' = true ∧ D.supply a (D.out x a) = true :=
  (dissipation_iff_assume_guarantee _ _ _ _).mp (D.dissipative x a x' hStep)

/-- A contract over `Bool`-valued readings is a dissipative system over the two-valued scale: the
invariant is the storage, the assumption the draw, the guarantee the supply. -/
def contractSystem {X : Type u} {U : Type v} {Y : Type w}
    (step : X → U → X → Prop) (out : X → U → Y)
    (inv : X → Bool) (assume guarantee : U → Y → Bool)
    (contract : ∀ x a x', step x a x' →
      inv x = true ∧ assume a (out x a) = true →
        inv x' = true ∧ guarantee a (out x a) = true) :
    DiscreteDissipative Bool boolScale X U Y where
  step := step
  out := out
  storage := inv
  draw := assume
  supply := guarantee
  dissipative := fun x a x' h =>
    (dissipation_iff_assume_guarantee _ _ _ _).mpr (contract x a x' h)

/-! ## 2. Idempotent and cancellative scales exclude each other -/

/-- An ordered scale that is idempotent and right-cancellative is trivial: every value is both
`≤ zero` and `≥ zero`. -/
theorem idempotent_cancellative_trivial {V : Type u} (M : OrderedScale V)
    (idem : ∀ a, M.add a a = a) (canc : RightCancellative M) (a : V) :
    M.le a M.zero ∧ M.le M.zero a :=
  ⟨@canc a M.zero a (by rw [idem a, M.zero_add a]; exact M.le_refl a),
   @canc M.zero a a (by rw [M.zero_add a, idem a]; exact M.le_refl a)⟩

theorem boolScale_idempotent : ∀ a : Bool, boolScale.add a a = a
  | true => rfl
  | false => rfl

/-! ## 3. Over truth values, `draw ≤ supply` at the same step does not keep the sublevel -/

theorem succ_ne_zero' (n : Nat) (h : n + 1 = 0) : False := Nat.noConfusion h

/-- One system over the two-valued scale whose assumption and guarantee are the same signal, true
at time 0 only. The state is a clock and a truth value; a step advances the clock and, at time 0,
keeps a true value true. -/
def selfConfirm : DiscreteDissipative Bool boolScale (Nat × Bool) Unit Bool where
  step := fun x _ x' => x'.1 = x.1 + 1 ∧ (x.1 = 0 → x.2 = true → x'.2 = true)
  out := fun x _ => decide (x.1 = 0)
  storage := fun x => x.2
  draw := fun _ y => y
  supply := fun _ y => y
  dissipative := fun _ _ _ h =>
    (dissipation_iff_assume_guarantee _ _ _ _).mpr
      (fun hs => ⟨h.2 (of_decide_eq_true hs.2) hs.1, hs.2⟩)

/-- Its run: true at times 0 and 1, false from time 2. -/
def confirmRun : Nat → Nat × Bool
  | 0 => (0, true)
  | 1 => (1, true)
  | t + 2 => (t + 2, false)

theorem confirmRun_steps : ∀ t, selfConfirm.step (confirmRun t) () (confirmRun (t + 1))
  | 0 => ⟨rfl, fun _ _ => rfl⟩
  | 1 => ⟨rfl, fun h => (succ_ne_zero' _ h).elim⟩
  | _ + 2 => ⟨rfl, fun h => (succ_ne_zero' _ h).elim⟩

/-- `selfConfirm` meets `draw ≤ supply` at every state, the other premise of
`neutral_pair_invariant`, and its sublevel at `true` is not closed. Its flows are `true` at
time 0, so the failure is not the vacuous one of `leakSystem`. -/
theorem selfConfirm_neutral_not_invariant :
    (∀ x u, boolScale.le (selfConfirm.draw u (selfConfirm.out x u))
        (selfConfirm.supply u (selfConfirm.out x u))) ∧
      ¬ Closed (selfConfirm.allowedStepRel (fun _ _ => True)) (selfConfirm.sublevel true) :=
  ⟨fun _ _ e => e,
   fun h => Bool.noConfusion
     (h (1, true) (fun _ => rfl) (2, false)
       ⟨(), trivial, rfl, fun e => (succ_ne_zero' _ e).elim⟩ rfl)⟩

/-- The same along a run, in the shape of `delayed_loop_sound` with the wire at the same step:
every step is a step, the invariant and the assumption hold at time 0, the guarantee at time `t`
gives the assumption at time `t`, and the invariant fails at time 2. -/
theorem same_step_loop_unsound :
    (∀ t, selfConfirm.step (confirmRun t) () (confirmRun (t + 1))) ∧
      selfConfirm.storage (confirmRun 0) = true ∧
      selfConfirm.draw () (selfConfirm.out (confirmRun 0) ()) = true ∧
      (∀ t, selfConfirm.supply () (selfConfirm.out (confirmRun t) ()) = true →
        selfConfirm.draw () (selfConfirm.out (confirmRun t) ()) = true) ∧
      ¬ selfConfirm.storage (confirmRun 2) = true :=
  ⟨confirmRun_steps, rfl, rfl, fun _ h => h, fun h => Bool.noConfusion h⟩

/-! ## 4. Over truth values, the same wiring with one step of delay is sound along a run -/

/-- A loop of two systems over the two-valued scale, with one step of delay, keeps both invariants
and both assumptions at every time. `start` assumes both invariants and both assumptions at
time 0. -/
theorem delayed_loop_sound {X₁ : Type u} {U₁ : Type v} {Y₁ : Type w}
    {X₂ : Type u} {U₂ : Type v} {Y₂ : Type w}
    (D₁ : DiscreteDissipative Bool boolScale X₁ U₁ Y₁)
    (D₂ : DiscreteDissipative Bool boolScale X₂ U₂ Y₂)
    (x₁ : Nat → X₁) (a₁ : Nat → U₁) (x₂ : Nat → X₂) (a₂ : Nat → U₂)
    (run₁ : ∀ t, D₁.step (x₁ t) (a₁ t) (x₁ (t + 1)))
    (run₂ : ∀ t, D₂.step (x₂ t) (a₂ t) (x₂ (t + 1)))
    (start : D₁.storage (x₁ 0) = true ∧ D₂.storage (x₂ 0) = true ∧
      D₁.draw (a₁ 0) (D₁.out (x₁ 0) (a₁ 0)) = true ∧
      D₂.draw (a₂ 0) (D₂.out (x₂ 0) (a₂ 0)) = true)
    (wire₁ : ∀ t, D₂.supply (a₂ t) (D₂.out (x₂ t) (a₂ t)) = true →
      D₁.draw (a₁ (t + 1)) (D₁.out (x₁ (t + 1)) (a₁ (t + 1))) = true)
    (wire₂ : ∀ t, D₁.supply (a₁ t) (D₁.out (x₁ t) (a₁ t)) = true →
      D₂.draw (a₂ (t + 1)) (D₂.out (x₂ (t + 1)) (a₂ (t + 1))) = true) :
    ∀ t, D₁.storage (x₁ t) = true ∧ D₂.storage (x₂ t) = true ∧
      D₁.draw (a₁ t) (D₁.out (x₁ t) (a₁ t)) = true ∧
      D₂.draw (a₂ t) (D₂.out (x₂ t) (a₂ t)) = true := by
  intro t
  induction t with
  | zero => exact start
  | succ t ih =>
    have h1 := step_assume_guarantee D₁ (run₁ t) ⟨ih.1, ih.2.2.1⟩
    have h2 := step_assume_guarantee D₂ (run₂ t) ⟨ih.2.1, ih.2.2.2⟩
    exact ⟨h1.1, h2.1, wire₁ t h2.2, wire₂ t h1.2⟩

/-! ## 5. Beside it: two predicates on a frame that ends on every branch -/

/-- The Löb lane's rule at `fun y => P y ∧ Q y`: each of `P` and `Q` holds wherever the other holds
at every successor, so both hold where the point ends on every branch. -/
theorem circular_contracts_sound {S : Type u} {R : S → S → Prop} {P Q : S → Prop} {x : S}
    (ends : «尽» R «一» x)
    (hP : ∀ y, Box R Q y → P y) (hQ : ∀ y, Box R P y → Q y) : P x ∧ Q x :=
  lob_rule_iff.mpr ends (fun y => P y ∧ Q y)
    (fun y b => ⟨hP y (fun z r => (b z r).2), hQ y (fun z r => (b z r).1)⟩)

/-- Not at a loop: on one reflexive point the premise holds of a false predicate. -/
theorem circular_contracts_unsound_at_loop :
    (∀ y : Unit, Box (fun _ _ => True) (fun _ : Unit => False) y → (fun _ : Unit => False) y) ∧
      ¬ ((fun _ : Unit => False) () ∧ (fun _ : Unit => False) ()) :=
  ⟨fun _ b => b () trivial, fun h => h.1⟩

end Becoming.FitCheck.OneInequality
