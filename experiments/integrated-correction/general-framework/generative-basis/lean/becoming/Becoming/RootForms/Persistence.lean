import Becoming.GrammarLaws
import Becoming.ClosedCapture
import Becoming.RuleCapture
import Becoming.ValuationFrames
import Becoming.RegimeMargin
import Becoming.PaceCore

/-!
# Persistence root forms: closed-region persistence and valuation

Root forms for the closed-region persistence (`«闭含所闭»`) `connected` rows and for
`Valuation.significant_iff`:
- `closed_holds_reached`: shared parameterized `«闭含所闭»` root form (`ClosedRegion`, `HoldsAt`,
  `Reaches`) with recoveries and certificates for `RegimeMargin.Coupled.Indexed.ends_downstream`,
  `ClosedCapture.lock_outlives_loss`, and `RuleCapture.uniform_locks` (relational parts passing
  `boundary_check.lean` Tests 1–8).
- `closed_holds_along`: persistence along an indexed sequence with step and conditional
  consequences (`ClosedRegion`, `HoldsAt`, `ReachesAll`, `StepConseq`, `CondConseq`), with
  recovery and certificate for `RuleCapture.favouring_locks` (relational part passing Tests 1–8).
- `valuation_significant_iff`: root form for `Valuation.significant_iff` (`ConnectedOn`,
  `LivingClaim`), with equivalence bridge `reach_relations_iff_withinClosure` and recovery/certificate
  passing all 9 tests of `boundary_check.lean` (including Test 9) for full Standing 2.

Every declaration has an empty axiom report (`0` axioms `[]`).
-/

namespace Becoming

namespace RootForms

namespace Persistence

open Generative

/-! ## Shared witnesses over `Unit` and `Bool` -/

/-- The region holding every point. -/
def everywhere {X : Type} : X → Prop := fun _ => True

/-- The empty region. -/
def nowhere {X : Type} : X → Prop := fun _ => False

/-- The relation holding everywhere. -/
def allRelated {X : Type} : «际» X := fun _ _ => True

/-- The empty relation. -/
def noneRelated {X : Type} : «际» X := fun _ _ => False

/-- The region holding `true : Bool`. -/
def onlyTrue : Bool → Prop := fun b => b = true

/-! ## Shared persistence root form: `closed_holds_reached` -/

/-- A region closed under `rel` (`«闭» rel region`). -/
def ClosedRegion {X : Type} (rel : «际» X) (region : X → Prop) : Prop :=
  «闭» rel region

/-- The region holds at the start. -/
def HoldsAt {X : Type} (region : X → Prop) (start : X) : Prop :=
  region start

/-- The target lies within the start's closure under `rel` (`«所闭» rel start target`). -/
def Reaches {X : Type} (rel : «际» X) (start target : X) : Prop :=
  «所闭» rel start target

/-- **Closed-region persistence, on the root.** A region closed under `rel` that holds at `start`
holds at every `target` within `start`'s closure under `rel` (`«闭含所闭»`). -/
theorem closed_holds_reached {X : Type} {rel : «际» X} {region : X → Prop} {start target : X}
    (closed : ClosedRegion rel region) (holds : HoldsAt region start)
    (reaches : Reaches rel start target) : region target :=
  «闭含所闭» closed holds reaches

/-- Over `Bool`, `onlyTrue` holds at `true`. -/
theorem holds_true : HoldsAt onlyTrue true := rfl

/-- Under `allRelated` on `Bool`, `false` lies in `true`'s closure. -/
theorem reaches_all_true_false : Reaches (X := Bool) allRelated true false :=
  «缘在所闭» trivial

/-- Under `noneRelated` on `Unit`, `()` lies in its own closure. -/
theorem reaches_refl_unit : Reaches (X := Unit) noneRelated () () :=
  «所闭之自反» noneRelated ()

/-- Under `noneRelated`, `nowhere` is vacuously closed. -/
theorem closed_vacuous_nowhere : ClosedRegion (X := Unit) noneRelated nowhere :=
  fun _ _ h _ => h

/-- Under `noneRelated`, `onlyTrue` is vacuously closed. -/
theorem closed_vacuous_onlyTrue : ClosedRegion (X := Bool) noneRelated onlyTrue :=
  fun _ _ _ rel => False.elim rel

/-- `false` is not in `onlyTrue`. -/
theorem not_onlyTrue_false : ¬ onlyTrue false :=
  fun h => Bool.noConfusion h

/-- `()` is not in `nowhere`. -/
theorem not_nowhere_unit : ¬ nowhere () :=
  fun h => h

/-- `ClosedRegion` cannot be dropped from `closed_holds_reached`. -/
theorem closed_holds_reached.needs_closed :
    ¬ ∀ {X : Type} {rel : «际» X} {region : X → Prop} {start target : X},
      HoldsAt region start → Reaches rel start target → region target :=
  fun h => not_onlyTrue_false (@h Bool allRelated onlyTrue true false holds_true reaches_all_true_false)

/-- Fit: at that witness `ClosedRegion` fails, by the form. -/
theorem closed_holds_reached.closed_needed : ¬ ClosedRegion (X := Bool) allRelated onlyTrue :=
  fun closed => not_onlyTrue_false (closed_holds_reached closed holds_true reaches_all_true_false)

/-- `HoldsAt` cannot be dropped from `closed_holds_reached`. -/
theorem closed_holds_reached.needs_holds :
    ¬ ∀ {X : Type} {rel : «际» X} {region : X → Prop} {start target : X},
      ClosedRegion rel region → Reaches rel start target → region target :=
  fun h => not_nowhere_unit (@h Unit noneRelated nowhere () () closed_vacuous_nowhere reaches_refl_unit)

/-- Fit: at that witness `HoldsAt` fails, by the form. -/
theorem closed_holds_reached.holds_needed : ¬ HoldsAt nowhere () :=
  fun holds => not_nowhere_unit (closed_holds_reached closed_vacuous_nowhere holds reaches_refl_unit)

/-- `Reaches` cannot be dropped from `closed_holds_reached`. -/
theorem closed_holds_reached.needs_reaches :
    ¬ ∀ {X : Type} {rel : «际» X} {region : X → Prop} {start target : X},
      ClosedRegion rel region → HoldsAt region start → region target :=
  fun h => not_onlyTrue_false (@h Bool noneRelated onlyTrue true false closed_vacuous_onlyTrue holds_true)

/-- Fit: at that witness `Reaches` fails, by the form. -/
theorem closed_holds_reached.reaches_needed : ¬ Reaches (X := Bool) noneRelated true false :=
  fun reaches => not_onlyTrue_false (closed_holds_reached closed_vacuous_onlyTrue holds_true reaches)

/-! ## Recovery 1: `RegimeMargin.Coupled.Indexed.ends_downstream` -/

/-- **`RegimeMargin.Coupled.Indexed.ends_downstream` at its model, its relational part.**
Closedness under the converse of dependence uses `ends_of_partner` (which drains in `Nat`), and
reachability uses `downstream_within`. -/
theorem ends_downstream_at_model : type_of% @RegimeMargin.Coupled.Indexed.ends_downstream := by
  intro ι G H pos s i k chain ends
  exact closed_holds_reached
    (rel := fun j m => RegimeMargin.Coupled.Indexed.DependsOn RegimeMargin.Drawn.whole G m j)
    (region := fun j => RegimeMargin.Coupled.Indexed.Ends RegimeMargin.Drawn.whole G H (fun w => w j) s)
    (start := k) (target := i)
    (fun _ _ ended depends => RegimeMargin.Coupled.Indexed.ends_of_partner depends (pos _ _ depends) ended)
    ends
    (RegimeMargin.Coupled.Indexed.downstream_within chain)

/-- Certificate tying `RegimeMargin.Coupled.Indexed.ends_downstream` to `ends_downstream_at_model`. -/
theorem ends_downstream_certified :
    @RegimeMargin.Coupled.Indexed.ends_downstream = @ends_downstream_at_model := rfl

/-! ## Recovery 2: `ClosedCapture.lock_outlives_loss` -/

private theorem nat_step_reaches (n : Nat) : «所闭» (fun a b : Nat => b = a + 1) 0 n :=
  Nat.rec («所闭之自反» _ 0) (fun _ ih => «所闭之传递» ih («缘在所闭» rfl)) n

/-- **`ClosedCapture.lock_outlives_loss` at its model, its relational part.** Closedness of the
locked-and-growing-loss invariant along steps `m → m + 1` uses `turn_beyond`, `turn_locked_above`,
`paced_succ`, and `accrues`. -/
theorem lock_outlives_loss_at_model : type_of% @ClosedCapture.lock_outlives_loss := by
  intro A R P M favours fA fB hA reads raises monotone upper accrues a b g locked t
  exact closed_holds_reached
    (rel := fun m n : Nat => n = m + 1)
    (region := fun n =>
      b + n ≤ (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) n).1.2 ∧
        RuleCapture.Locked M favours hA
          ((Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) n).1.1,
            (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) n).2) ∧
        P.le a (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) n).1.1 ∧
        M.le g (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) n).2)
    (start := 0) (target := t)
    (fun m _ ⟨hLoss, hLock, hP, hM⟩ stepEq => by
      subst stepEq
      have turned := ClosedCapture.turn_beyond (fA := fA) (fB := fB)
        (h := ClosedCapture.joinRead hA) (hA := hA)
        (Q := fun q => RuleCapture.Locked M favours hA q ∧ P.le a q.1 ∧ M.le g q.2)
        (dir := favours) (I := fun k x => b + k ≤ x)
        (RuleCapture.turn_locked_above raises monotone upper)
        (fun _ q => q.1.1) (fun _ _ _ _ => rfl)
        (fun _ p g' _ i => Nat.le_trans (Nat.succ_le_succ i) (accrues p g'))
        (reads m) m
        (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) m)
        ⟨hLock, hP, hM⟩ hLoss
      have step_eq := Pace.paced_succ ((a, b), g) m
        (f := ClosedCapture.join fA fB) (h := ClosedCapture.joinRead hA) (reads := reads)
      exact Eq.subst (motive := fun p : (A × Nat) × R =>
          b + (m + 1) ≤ p.1.2 ∧ RuleCapture.Locked M favours hA (p.1.1, p.2) ∧
            P.le a p.1.1 ∧ M.le g p.2)
        step_eq.symm ⟨turned.2, turned.1.1, turned.1.2.1, turned.1.2.2⟩)
    ⟨Nat.le_refl b, locked, P.refl a, M.refl g⟩
    (nat_step_reaches t)

/-- Certificate tying `ClosedCapture.lock_outlives_loss` to `lock_outlives_loss_at_model`. -/
theorem lock_outlives_loss_certified :
    @ClosedCapture.lock_outlives_loss = @lock_outlives_loss_at_model := rfl

/-! ## Recovery 3: `RuleCapture.uniform_locks` -/

private theorem nat_step_reaches_from (a : Nat) :
    ∀ b, a ≤ b → «所闭» (fun x y : Sum Nat Nat => (∃ m, x = Sum.inl m ∧ y = Sum.inl (m + 1))) (Sum.inl a) (Sum.inl b)
  | 0, h => by
    have ha : a = 0 := Nat.eq_zero_of_le_zero h
    subst ha
    exact «所闭之自反» _ (Sum.inl 0)
  | b + 1, h =>
    match Nat.lt_or_eq_of_le h with
    | .inl hlt =>
      «所闭之传递» (nat_step_reaches_from a b (Nat.le_of_lt_succ hlt)) («缘在所闭» ⟨b, rfl, rfl⟩)
    | .inr heq => by
      subst heq
      exact «所闭之自反» _ (Sum.inl (b + 1))

/-- **`RuleCapture.uniform_locks` at its model, its relational part.** Persistence of `favours`
from `r + 1` to `r'` transitions to `Locked` at `r' + 1` via `second : reads r' = true`, using
`turn_favours`, `paced_succ`, `raises`, `monotone`, and `uniform`. -/
theorem uniform_locks_at_model : type_of% @RuleCapture.uniform_locks := by
  intro S R P M favours f h reads raises monotone uniform c r r' first second lt
  exact closed_holds_reached
    (X := Sum Nat Nat)
    (rel := fun x y =>
      (∃ m, x = Sum.inl m ∧ y = Sum.inl (m + 1)) ∨ (∃ m, reads m = true ∧ x = Sum.inl m ∧ y = Sum.inr m))
    (region := fun x => match x with
      | .inl n => favours (Pace.paced f h reads c n).2
      | .inr n => RuleCapture.Locked M favours h (Pace.paced f h reads c (n + 1)))
    (start := Sum.inl (r + 1)) (target := Sum.inr r')
    (fun x y hx step => match step with
      | .inl ⟨m, hx1, hy1⟩ => by
        subst hx1; subst hy1
        exact Eq.subst (motive := fun p : S × R => favours p.2) (Pace.paced_succ c m).symm
          (RuleCapture.turn_favours uniform (reads m) (Pace.paced f h reads c m) hx)
      | .inr ⟨m, hm, hx1, hy1⟩ => by
        subst hx1; subst hy1
        have at_next : Pace.paced f h reads c (m + 1) =
            (f (Pace.paced f h reads c m).1 (Pace.paced f h reads c m).2,
              h (Pace.paced f h reads c m).1 (Pace.paced f h reads c m).2) :=
          (Pace.paced_succ c m).trans (congrArg (fun b => Pace.turn f h b _) hm)
        exact Eq.subst (motive := RuleCapture.Locked M favours h) at_next.symm
          ⟨uniform _ _, monotone _ _ _ _ (raises _ _ hx)⟩)
    (by
      have at_next : Pace.paced f h reads c (r + 1) =
          (f (Pace.paced f h reads c r).1 (Pace.paced f h reads c r).2,
            h (Pace.paced f h reads c r).1 (Pace.paced f h reads c r).2) :=
        (Pace.paced_succ c r).trans (congrArg (fun b => Pace.turn f h b _) first)
      exact Eq.subst (motive := fun p : S × R => favours p.2) at_next.symm (uniform _ _))
    («所闭之传递»
      («所闭之单调» (fun _ _ s => Or.inl s) (Sum.inl (r + 1)) (Sum.inl r')
        (nat_step_reaches_from (r + 1) r' (Nat.succ_le_of_lt lt)))
      («缘在所闭» (Or.inr ⟨r', second, rfl, rfl⟩)))

/-- Certificate tying `RuleCapture.uniform_locks` to `uniform_locks_at_model`. -/
theorem uniform_locks_certified :
    @RuleCapture.uniform_locks = @uniform_locks_at_model := rfl

/-! ## Persistence along a sequence: `closed_holds_along` and `RuleCapture.favouring_locks` -/

/-- Every element of an indexed sequence lies within `start`'s closure under `rel`. -/
def ReachesAll {I X : Type} (rel : «际» X) (start : X) (seq : I → X) : Prop :=
  ∀ i, «所闭» rel start (seq i)

/-- Every state in `region` satisfies `stepP`. -/
def StepConseq {X : Type} (region stepP : X → Prop) : Prop :=
  ∀ x, region x → stepP x

/-- Every state in `region` satisfying `cond` satisfies `lockP`. -/
def CondConseq {X : Type} (region cond lockP : X → Prop) : Prop :=
  ∀ x, region x → cond x → lockP x

/-- **Closed-region persistence along a sequence, on the root.** Where `region` is closed under
`rel` and holds at `start`, and every `seq i` lies in `start`'s closure, `region` holds at every
`seq i` (`«闭含所闭»`), yielding both unconditional and conditional step consequences. -/
theorem closed_holds_along {I X : Type} {rel : «际» X} {region : X → Prop} {start : X}
    {seq : I → X} {stepP cond lockP : X → Prop}
    (closed : ClosedRegion rel region) (holds : HoldsAt region start)
    (reaches : ReachesAll rel start seq)
    (stepConseq : StepConseq region stepP) (condConseq : CondConseq region cond lockP) :
    (∀ i, stepP (seq i)) ∧ (∀ i, cond (seq i) → lockP (seq i)) :=
  ⟨fun i => stepConseq (seq i) («闭含所闭» closed holds (reaches i)),
   fun i hc => condConseq (seq i) («闭含所闭» closed holds (reaches i)) hc⟩

/-- Constant `()` sequence lies in its own closure under `noneRelated`. -/
theorem reachesAll_refl : ReachesAll (I := Unit) (X := Unit) noneRelated () (fun _ => ()) :=
  fun _ => «所闭之自反» noneRelated ()

/-- Constant `false` sequence lies in `true`'s closure under `allRelated`. -/
theorem reachesAll_all : ReachesAll (I := Unit) (X := Bool) allRelated true (fun _ => false) :=
  fun _ => «缘在所闭» trivial

/-- `everywhere` implies `everywhere`. -/
theorem stepConseq_everywhere : StepConseq (X := Unit) everywhere everywhere :=
  fun _ _ => trivial

/-- `nowhere` implies `nowhere`. -/
theorem stepConseq_vacuous : StepConseq (X := Unit) nowhere nowhere :=
  fun _ h => h

/-- `everywhere` and `everywhere` imply `everywhere`. -/
theorem condConseq_everywhere : CondConseq (X := Unit) everywhere everywhere everywhere :=
  fun _ _ _ => trivial

/-- Negation witness for `needs_holds` and `needs_step`. -/
theorem not_step_and_cond_false :
    ¬ ((∀ _ : Unit, nowhere ()) ∧ (∀ _ : Unit, everywhere () → everywhere ())) :=
  fun h => h.1 ()

/-- Negation witness for `needs_cond`. -/
theorem not_step_and_cond_false2 :
    ¬ ((∀ _ : Unit, everywhere ()) ∧ (∀ _ : Unit, everywhere () → nowhere ())) :=
  fun h => h.2 () trivial

/-- Negation witness for `needs_closed` and `needs_reaches`. -/
theorem not_step_and_cond_false_bool :
    ¬ ((∀ _ : Unit, onlyTrue false) ∧ (∀ _ : Unit, everywhere false → everywhere false)) :=
  fun h => not_onlyTrue_false (h.1 ())

/-- `ClosedRegion` cannot be dropped from `closed_holds_along`. -/
theorem closed_holds_along.needs_closed :
    ¬ ∀ {I X : Type} {rel : «际» X} {region : X → Prop} {start : X} {seq : I → X}
      {stepP cond lockP : X → Prop},
      HoldsAt region start → ReachesAll rel start seq →
      StepConseq region stepP → CondConseq region cond lockP →
      (∀ i, stepP (seq i)) ∧ (∀ i, cond (seq i) → lockP (seq i)) :=
  fun h => not_step_and_cond_false_bool
    (@h Unit Bool allRelated onlyTrue true (fun _ => false) onlyTrue everywhere everywhere
      holds_true reachesAll_all (fun _ h => h) (fun _ _ _ => trivial))

/-- Fit: at that witness `ClosedRegion` fails, by the form. -/
theorem closed_holds_along.closed_needed : ¬ ClosedRegion (X := Bool) allRelated onlyTrue :=
  fun closed => not_step_and_cond_false_bool
    (closed_holds_along closed holds_true reachesAll_all (fun _ h => h) (fun _ _ _ => trivial))

/-- `HoldsAt` cannot be dropped from `closed_holds_along`. -/
theorem closed_holds_along.needs_holds :
    ¬ ∀ {I X : Type} {rel : «际» X} {region : X → Prop} {start : X} {seq : I → X}
      {stepP cond lockP : X → Prop},
      ClosedRegion rel region → ReachesAll rel start seq →
      StepConseq region stepP → CondConseq region cond lockP →
      (∀ i, stepP (seq i)) ∧ (∀ i, cond (seq i) → lockP (seq i)) :=
  fun h => not_step_and_cond_false
    (@h Unit Unit noneRelated nowhere () (fun _ => ()) nowhere everywhere everywhere
      closed_vacuous_nowhere reachesAll_refl stepConseq_vacuous (fun _ h _ => False.elim h))

/-- Fit: at that witness `HoldsAt` fails, by the form. -/
theorem closed_holds_along.holds_needed : ¬ HoldsAt nowhere () :=
  fun holds => not_step_and_cond_false
    (closed_holds_along closed_vacuous_nowhere holds reachesAll_refl stepConseq_vacuous (fun _ h _ => False.elim h))

/-- `ReachesAll` cannot be dropped from `closed_holds_along`. -/
theorem closed_holds_along.needs_reaches :
    ¬ ∀ {I X : Type} {rel : «际» X} {region : X → Prop} {start : X} {seq : I → X}
      {stepP cond lockP : X → Prop},
      ClosedRegion rel region → HoldsAt region start →
      StepConseq region stepP → CondConseq region cond lockP →
      (∀ i, stepP (seq i)) ∧ (∀ i, cond (seq i) → lockP (seq i)) :=
  fun h => not_step_and_cond_false_bool
    (@h Unit Bool noneRelated onlyTrue true (fun _ => false) onlyTrue everywhere everywhere
      closed_vacuous_onlyTrue holds_true (fun _ h => h) (fun _ _ _ => trivial))

/-- Fit: at that witness `ReachesAll` fails, by the form. -/
theorem closed_holds_along.reaches_needed :
    ¬ ReachesAll (I := Unit) (X := Bool) noneRelated true (fun _ => false) :=
  fun reaches => not_step_and_cond_false_bool
    (closed_holds_along closed_vacuous_onlyTrue holds_true reaches (fun _ h => h) (fun _ _ _ => trivial))

/-- `StepConseq` cannot be dropped from `closed_holds_along`. -/
theorem closed_holds_along.needs_step :
    ¬ ∀ {I X : Type} {rel : «际» X} {region : X → Prop} {start : X} {seq : I → X}
      {stepP cond lockP : X → Prop},
      ClosedRegion rel region → HoldsAt region start → ReachesAll rel start seq →
      CondConseq region cond lockP →
      (∀ i, stepP (seq i)) ∧ (∀ i, cond (seq i) → lockP (seq i)) :=
  fun h => not_step_and_cond_false
    (@h Unit Unit noneRelated everywhere () (fun _ => ()) nowhere everywhere everywhere
      (fun _ _ h _ => h) trivial reachesAll_refl condConseq_everywhere)

/-- Fit: at that witness `StepConseq` fails, by the form. -/
theorem closed_holds_along.step_needed : ¬ StepConseq (X := Unit) everywhere nowhere :=
  fun step => not_step_and_cond_false
    (closed_holds_along (I := Unit) (X := Unit) (rel := noneRelated) (region := everywhere)
      (start := ()) (seq := fun _ => ()) (stepP := nowhere) (cond := everywhere) (lockP := everywhere)
      (fun _ _ h _ => h) trivial reachesAll_refl step condConseq_everywhere)

/-- `CondConseq` cannot be dropped from `closed_holds_along`. -/
theorem closed_holds_along.needs_cond :
    ¬ ∀ {I X : Type} {rel : «际» X} {region : X → Prop} {start : X} {seq : I → X}
      {stepP cond lockP : X → Prop},
      ClosedRegion rel region → HoldsAt region start → ReachesAll rel start seq →
      StepConseq region stepP →
      (∀ i, stepP (seq i)) ∧ (∀ i, cond (seq i) → lockP (seq i)) :=
  fun h => not_step_and_cond_false2
    (@h Unit Unit noneRelated everywhere () (fun _ => ()) everywhere everywhere nowhere
      (fun _ _ h _ => h) trivial reachesAll_refl stepConseq_everywhere)

/-- Fit: at that witness `CondConseq` fails, by the form. -/
theorem closed_holds_along.cond_needed : ¬ CondConseq (X := Unit) everywhere everywhere nowhere :=
  fun cond => not_step_and_cond_false2
    (closed_holds_along (I := Unit) (X := Unit) (rel := noneRelated) (region := everywhere)
      (start := ()) (seq := fun _ => ()) (stepP := everywhere) (cond := everywhere) (lockP := nowhere)
      (fun _ _ h _ => h) trivial reachesAll_refl stepConseq_everywhere cond)

/-- **`RuleCapture.favouring_locks` at its model, its relational part.** Persistence of `favours`
along steps `m → m + 1` uses `turn_favours`, `paced_succ`, and `Nat` step induction (`nat_step_reaches`),
and the consequences use `raises` and `monotone`. -/
theorem favouring_locks_at_model : type_of% @RuleCapture.favouring_locks := by
  intro S R P M favours f h reads raises monotone uniform c start
  exact closed_holds_along
    (I := Nat) (X := Nat)
    (rel := fun m n => n = m + 1)
    (region := fun n => favours (Pace.paced f h reads c n).2)
    (start := 0) (seq := fun n => n)
    (stepP := fun n => P.le (Pace.paced f h reads c n).1 (Pace.paced f h reads c (n + 1)).1)
    (cond := fun n => reads n = true)
    (lockP := fun n => RuleCapture.Locked M favours h (Pace.paced f h reads c (n + 1)))
    (fun m n hm stepEq => by
      subst stepEq
      exact Eq.subst (motive := fun p : S × R => favours p.2) (Pace.paced_succ c m).symm
        (RuleCapture.turn_favours uniform (reads m) (Pace.paced f h reads c m) hm))
    start
    nat_step_reaches
    (fun n hn =>
      Eq.subst (motive := fun p : S × R => P.le (Pace.paced f h reads c n).1 p.1)
        (Pace.paced_succ c n).symm
        (match reads n with
         | true => raises _ _ hn
         | false => raises _ _ hn))
    (fun n hn at_n =>
      have at_next : Pace.paced f h reads c (n + 1) =
          (f (Pace.paced f h reads c n).1 (Pace.paced f h reads c n).2,
            h (Pace.paced f h reads c n).1 (Pace.paced f h reads c n).2) :=
        (Pace.paced_succ c n).trans (congrArg (fun b => Pace.turn f h b _) at_n)
      Eq.subst (motive := RuleCapture.Locked M favours h) at_next.symm
        ⟨uniform _ _, monotone _ _ _ _ (raises _ _ hn)⟩)

/-- Certificate tying `RuleCapture.favouring_locks` to `favouring_locks_at_model`. -/
theorem favouring_locks_certified :
    @RuleCapture.favouring_locks = @favouring_locks_at_model := rfl

/-! ## Valuation root form: `Valuation.significant_iff` -/

/-- Every two living claims are connected through formed relations among living claims. -/
def ConnectedOn {C : Type} (rel : «际» C) (living : C → Prop) : Prop :=
  ∀ c d, living c → living d → «所闭» (fun x y => rel x y ∧ living y) c d

/-- A designated claim is living. -/
def LivingClaim {C : Type} (living : C → Prop) (c₀ : C) : Prop :=
  living c₀

/-- **Valuation significance equivalence, on the root.** On a connected whole with a living claim
`c₀`, universal significance over living claims holds iff there is a seed and both relational and
standpoint neutrality hold (via `«闭含所闭»` on `fun x y => rel x y ∧ living y`). -/
theorem valuation_significant_iff {Pos C : Type} {living : C → Prop} {rel : «际» C}
    {sig : Pos → C → Prop} {p₀ : Pos} {c₀ : C}
    (connected : ConnectedOn rel living) (alive₀ : LivingClaim living c₀) :
    (∀ p c, living c → sig p c) ↔
      ((∃ p c, living c ∧ sig p c) ∧
        (∀ x : Pos × C × C,
          Prod.casesOn x (fun p cd => Prod.casesOn cd (fun c d =>
            sig p c → rel c d → living d → sig p d))) ∧
        (∀ x : Pos × Pos × C,
          Prod.casesOn x (fun p qc => Prod.casesOn qc (fun q c =>
            living c → sig p c → sig q c)))) :=
  ⟨fun all =>
    ⟨⟨p₀, c₀, alive₀, all p₀ c₀ alive₀⟩,
     fun ⟨p, _, d⟩ _ _ alive => all p d alive,
     fun ⟨_, q, c⟩ alive _ => all q c alive⟩,
   fun ⟨⟨p₁, c₁, alive₁, held₁⟩, transmit, share⟩ p c alive =>
     «闭含所闭» (R := fun x y => rel x y ∧ living y)
       (fun x y hx ⟨hrel, halive⟩ => transmit (p, x, y) hx hrel halive)
       (share (p₁, p, c₁) alive₁ held₁)
       (connected c₁ c alive₁ alive)⟩

/-- Significance on `Bool` holding only at `true`. -/
def sigTrueOnly : Unit → Bool → Prop := fun _ b => b = true

/-- Vacuous `ConnectedOn` for `nowhere` under `noneRelated`. -/
theorem connected_empty_nowhere : ConnectedOn (C := Unit) noneRelated nowhere :=
  fun _ _ hc _ => False.elim hc

/-- Refutation witness for `needs_connected` over `Bool` with `sigTrueOnly`. -/
theorem not_sig_onlyTrue :
    ¬ ((∀ (_ : Unit) (c : Bool), everywhere c → sigTrueOnly () c) ↔
      ((∃ (_ : Unit) (c : Bool), everywhere c ∧ sigTrueOnly () c) ∧
        (∀ x : Unit × Bool × Bool,
          Prod.casesOn x (fun p cd => Prod.casesOn cd (fun c d =>
            sigTrueOnly p c → noneRelated c d → everywhere d → sigTrueOnly p d))) ∧
        (∀ x : Unit × Unit × Bool,
          Prod.casesOn x (fun p qc => Prod.casesOn qc (fun q c =>
            everywhere c → sigTrueOnly p c → sigTrueOnly q c))))) :=
  fun h =>
    have rhs : (∃ (_ : Unit) (c : Bool), everywhere c ∧ sigTrueOnly () c) ∧
        (∀ x : Unit × Bool × Bool,
          Prod.casesOn x (fun p cd => Prod.casesOn cd (fun c d =>
            sigTrueOnly p c → noneRelated c d → everywhere d → sigTrueOnly p d))) ∧
        (∀ x : Unit × Unit × Bool,
          Prod.casesOn x (fun p qc => Prod.casesOn qc (fun q c =>
            everywhere c → sigTrueOnly p c → sigTrueOnly q c))) :=
      ⟨⟨(), true, trivial, rfl⟩,
       fun ⟨_, _, _⟩ _ hrel _ => False.elim hrel,
       fun ⟨(), (), _⟩ _ hs => hs⟩
    Bool.noConfusion (h.mpr rhs () false trivial)

/-- Refutation witness for `needs_alive₀` over `Unit` with `nowhere`. -/
theorem not_sig_nowhere :
    ¬ ((∀ (_ : Unit) (c : Unit), nowhere c → nowhere c) ↔
      ((∃ (_ : Unit) (c : Unit), nowhere c ∧ nowhere c) ∧
        (∀ x : Unit × Unit × Unit,
          Prod.casesOn x (fun _ cd => Prod.casesOn cd (fun c d =>
            nowhere c → noneRelated c d → nowhere d → nowhere d))) ∧
        (∀ x : Unit × Unit × Unit,
          Prod.casesOn x (fun _ qc => Prod.casesOn qc (fun _ c =>
            nowhere c → nowhere c → nowhere c))))) :=
  fun h =>
    have lhs : ∀ (_ : Unit) (c : Unit), nowhere c → nowhere c := fun _ _ hc => hc
    match (h.mp lhs).1 with
    | ⟨_, _, hc, _⟩ => hc

/-- `ConnectedOn` cannot be dropped from `valuation_significant_iff`. -/
theorem valuation_significant_iff.needs_connected :
    ¬ ∀ {Pos C : Type} {living : C → Prop} {rel : «际» C}
      {sig : Pos → C → Prop} {_p₀ : Pos} {c₀ : C},
      LivingClaim living c₀ →
      ((∀ p c, living c → sig p c) ↔
        ((∃ p c, living c ∧ sig p c) ∧
          (∀ x : Pos × C × C,
            Prod.casesOn x (fun p cd => Prod.casesOn cd (fun c d =>
              sig p c → rel c d → living d → sig p d))) ∧
          (∀ x : Pos × Pos × C,
            Prod.casesOn x (fun p qc => Prod.casesOn qc (fun q c =>
              living c → sig p c → sig q c))))) :=
  fun h => not_sig_onlyTrue (@h Unit Bool everywhere noneRelated sigTrueOnly () true trivial)

/-- Fit: at that witness `ConnectedOn` fails, by the form. -/
theorem valuation_significant_iff.connected_needed :
    ¬ ConnectedOn (C := Bool) noneRelated everywhere :=
  fun conn => not_sig_onlyTrue (valuation_significant_iff conn (p₀ := ()) (c₀ := true) trivial)

/-- `LivingClaim` cannot be dropped from `valuation_significant_iff`. -/
theorem valuation_significant_iff.needs_alive₀ :
    ¬ ∀ {Pos C : Type} {living : C → Prop} {rel : «际» C}
      {sig : Pos → C → Prop} {_p₀ : Pos} {_c₀ : C},
      ConnectedOn rel living →
      ((∀ p c, living c → sig p c) ↔
        ((∃ p c, living c ∧ sig p c) ∧
          (∀ x : Pos × C × C,
            Prod.casesOn x (fun p cd => Prod.casesOn cd (fun c d =>
              sig p c → rel c d → living d → sig p d))) ∧
          (∀ x : Pos × Pos × C,
            Prod.casesOn x (fun p qc => Prod.casesOn qc (fun q c =>
              living c → sig p c → sig q c))))) :=
  fun h => not_sig_nowhere (@h Unit Unit nowhere noneRelated (fun _ => nowhere) () () connected_empty_nowhere)

/-- Fit: at that witness `LivingClaim` fails, by the form. -/
theorem valuation_significant_iff.alive₀_needed :
    ¬ LivingClaim (C := Unit) nowhere () :=
  fun alive => not_sig_nowhere (valuation_significant_iff connected_empty_nowhere (p₀ := ()) alive)

/-- Equivalence bridge between `Reach V.relations` and `«所闭» (fun x y => V.related x y ∧ V.living y)`,
proved solely from `GenerativeCore` and `GrammarLaws`. -/
theorem reach_relations_iff_withinClosure {Pos C : Type} (V : Valuation Pos C) {c d : C} :
    Reach V.relations c d ↔ «所闭» (fun x y => V.related x y ∧ V.living y) c d :=
  ⟨fun ⟨_, path⟩ => Trace.rec
      (motive := fun x _ y _ => «所闭» (fun a b => V.related a b ∧ V.living b) x y)
      (fun x => «所闭之自反» _ x)
      (fun step _ ih => «所闭之传递» («缘在所闭» step) ih)
      path,
   fun within => within (Reach V.relations c)
      (fun _ _ ⟨as, tr⟩ step =>
        ⟨as ++ [()], trace_append_iff.mpr ⟨_, tr, Trace.cons (a := ()) step (.nil _)⟩⟩)
      ⟨[], .nil c⟩⟩

/-- **`Valuation.significant_iff` at its model.** Meets `ConnectedOn` through the equivalence bridge
`reach_relations_iff_withinClosure` and `LivingClaim` by definition, passing all 9 tests of
`boundary_check.lean`. -/
theorem significant_iff_at_model : type_of% @Valuation.significant_iff := by
  intro Pos C V connected p₀ c₀ alive₀
  exact valuation_significant_iff
    (p₀ := p₀)
    (fun c d hc hd => (reach_relations_iff_withinClosure V).mp (connected c d hc hd))
    alive₀

/-- Certificate tying `Valuation.significant_iff` to `significant_iff_at_model`. -/
theorem significant_iff_certified :
    @Valuation.significant_iff = @significant_iff_at_model := rfl

/-! ## Relational part: `Pace.rule_until_reading` -/

private theorem nat_step_reaches_below (r : Nat) :
    ∀ t, t ≤ r → «所闭» (fun m n : Nat => n = m + 1 ∧ m < r) 0 t
  | 0, _ => «所闭之自反» _ 0
  | t + 1, hle =>
    «所闭之传递» (nat_step_reaches_below r t (Nat.le_of_succ_le hle))
      («缘在所闭» ⟨rfl, hle⟩)

/-- **`Pace.rule_until_reading` at its model, its relational part.** Persistence of the initial rule
along `m → m + 1` (`m < r`) uses `Pace.paced_succ` and `Nat` step induction (`nat_step_reaches_below`). -/
theorem rule_until_reading_at_model : type_of% @Pace.rule_until_reading := by
  intro S R f h reads r before c t le
  exact closed_holds_reached
    (rel := fun m n : Nat => n = m + 1 ∧ m < r)
    (region := fun n : Nat => (Pace.paced f h reads c n).2 = c.2)
    (start := 0) (target := t)
    (fun m _ hm ⟨stepEq, hLt⟩ => by
      subst stepEq
      have at_next : Pace.paced f h reads c (m + 1) =
          (f (Pace.paced f h reads c m).1 (Pace.paced f h reads c m).2,
            (Pace.paced f h reads c m).2) :=
        (Pace.paced_succ c m).trans (congrArg (fun b => Pace.turn f h b _) (before m hLt))
      exact (congrArg Prod.snd at_next).trans hm)
    rfl
    (nat_step_reaches_below r t le)

/-- Certificate tying `Pace.rule_until_reading` to `rule_until_reading_at_model`. -/
theorem rule_until_reading_certified :
    @Pace.rule_until_reading = @rule_until_reading_at_model := rfl

end Persistence

end RootForms

end Becoming
