import Becoming.Grammar
import Becoming.GrammarLaws
import Becoming.Kernel.Modal
import Becoming.Standpoints
import Becoming.Experiment
import Becoming.Joint
import Becoming.Extension
import Becoming.Direction
import Becoming.Boundaries
import Becoming.Weightings
import Becoming.Significance

/-!
# Root forms for processes, valuation, joint difference-making, and widening

Strict Standing 2 (`under a stated hypothesis`) root forms for the genuinely purely relational
process, valuation, joint-difference-making, and widening central declarations, checked against all
9 tests of `tools/research/boundary_check.lean` (`0` axioms, `Init`-only).

Covered central declarations (5 recoveries from 4 root forms):
1. `Becoming.Valuation.significant_iff_held` (`significant_iff_held_form`, `significant_iff_held_at_model`)
2. `Becoming.Run.not_fixes_of_untaken` (`not_fixes_of_untaken_form`, `not_fixes_of_untaken_at_model`)
3. `Becoming.Dependence.Overdetermined.only_together` (`only_together_form`, `only_together_at_model`,
   using the `Init` order equivalence bridge `nat_lt_iff_not_le : a < b ↔ ¬ b ≤ a`; the concrete
   finite witness `Pool.first_two_only_together` is obstructed by Test 3 closed-value rule)
4. `Becoming.Web.paths_extension_iff_widens` & `Becoming.Direction.extension_iff_widens`
   (`extension_iff_widens_form`, `paths_extension_iff_widens_at_model`,
   `direction_extension_iff_widens_at_model`)

Documented obstructions (genuinely not Standing 2; omitted rather than fudged):
- `Becoming.Dependence.differenceOnlyTogether_iff`: constructively uses `Determined P` to pass from
  `¬ ∀ t, P.step (withheld f) a t → kept` to `∃ t, P.step (withheld f) a t ∧ fell`, so
  `needs_determined` is unprovable in Lean (with `Classical.em`, the equivalence holds without
  `Determined P`); replacing `Determined P` with a constructive dichotomy fails Test 9 discharge
  because `determined_dichotomy` relies on `Nat.lt_or_ge` on `K.level` and `K.need`.
- `Becoming.SharedCodes.run_agrees_every_start_iff`: discharge requires `Nat` index arithmetic and
  induction over `k : Nat` (`window_runBy`, `state_hearings`, `Nat.zero_add`, `Nat.succ_add`) plus
  `[DecidableEq I]` / `[DecidableEq M]` in `hear_back` and `marked`.
- `Becoming.Renewable.no_exact_finite_reading`: statement names concrete model constants
  (`Renewable.process`, `Renewable.conditions`, constructor `Renewable.Formation.focal` = `closedValue`
  failing Test 3) and `h : Nat` (`AgreeUpTo h`), and its proof relies on the existential run
  construction `Renewable.prefix_does_not_decide h` (failing Test 9).
- `Becoming.ExchangeLaw.response_not_fixed_by_coupling`: requires
  `decided : ∀ h t m, Decidable (W.AlikeThroughUpTo obs h l m t)`, existentially constructs
  non-admitted `Nat`-valued `ExchangeLaw F C` witnesses (`ofClass` via `mark` with `0 ≠ 1`, and
  `zero`), and compares `Nat` values `law.take t g l c ≠ law.take t g l' c` (failing Tests 2, 3, 9).
-/

namespace Becoming

namespace RootForms

namespace Processes

open Generative

universe u v

/-! ## Shared root witnesses (`Init`-only, zero amounts) -/

/-- The region holding every point. -/
def everywhere {α : Type u} : α → Prop := fun _ => True

/-- The empty region. -/
def nowhere {α : Type u} : α → Prop := fun _ => False

/-- The relation holding everywhere. -/
def allRel {α : Type u} : «际» α := fun _ _ => True

/-- The empty relation. -/
def noneRel {α : Type u} : «际» α := fun _ _ => False

/-- A process admitting every step. -/
def allSteps {S : Type u} {A : Type v} : Process S A := ⟨fun _ _ _ => True⟩

/-- A process admitting no step. -/
def noSteps {S : Type u} {A : Type v} : Process S A := ⟨fun _ _ _ => False⟩

/-- A process over lifted booleans that sends every step to `ULift.up false`. -/
def liftOnlyFalseSteps {A : Type v} : Process (ULift.{u} Bool) A :=
  ⟨fun _ _ t => t = ULift.up false⟩

/-- The constant map to `ULift.up false`. -/
def liftConstFalse : Bool → ULift.{u} Bool := fun _ => ULift.up false

/-- The constant map to `ULift.up true`. -/
def liftConstTrue : Bool → ULift.{u} Bool := fun _ => ULift.up true

/-- The constant map to `PUnit.unit`. -/
def punitConst {α : Type u} : α → PUnit.{v + 1} := fun _ => PUnit.unit

/-- The predicate on `Unit × Unit × Unit` holding everywhere. -/
def sharesAlways : Unit × Unit × Unit → Prop := fun _ => True

/-- The predicate on `Unit × Unit × Unit` holding nowhere. -/
def sharesNever : Unit × Unit × Unit → Prop := fun _ => False

/-- The identity on `Bool` lifted to `Type u`. -/
def liftBool : Bool → ULift.{u} Bool := ULift.up

/-! ## 1. `Becoming.Valuation.significant_iff_held` -/

/-- Every living claim lies in some position's own region, stated with `«则»`. -/
def HeldRel {Pos C : Type} (living : C → Prop) (own : Pos → C → Prop) : Prop :=
  «则» (fun c _ : C => living c) (fun c _ => ∃ p, own p c)

/-- Standpoint neutrality on triples `(p, q, c)` matches implication along `living` and `sig`. -/
def SharesRule {Pos C : Type} (living : C → Prop) (sig : Pos → C → Prop)
    (shares : Pos × Pos × C → Prop) : Prop :=
  ∀ p q c, shares (p, q, c) ↔ (living c → sig p c → sig q c)

/-- **Root form of `Valuation.significant_iff_held`.** Where every living claim is held by some
position and `shares` encodes standpoint neutrality, universal significance of living claims is
self-significance at every position together with `shares`. -/
theorem significant_iff_held_form {Pos C : Type} {living : C → Prop} {own sig : Pos → C → Prop}
    {shares : Pos × Pos × C → Prop} (held : HeldRel living own)
    (sharesSpec : SharesRule living sig shares) :
    (∀ p c, living c → sig p c) ↔
      (∀ p c, own p c → living c → sig p c) ∧ ∀ i, shares i :=
  ⟨fun all => ⟨fun p c _ alive => all p c alive,
     fun (p, q, c) => (sharesSpec p q c).mpr fun alive _ => all q c alive⟩,
   fun ⟨self, share⟩ q c alive => match held c c alive with
     | ⟨p, hp⟩ => (sharesSpec p q c).mp (share (p, q, c)) alive (self p c hp alive)⟩

theorem sharesRule_always_none :
    SharesRule (everywhere : Unit → Prop) noneRel sharesAlways :=
  fun _ _ _ => ⟨fun _ _ f => f, fun _ => trivial⟩

theorem heldRel_everywhere_all :
    HeldRel (everywhere : Unit → Prop) allRel :=
  fun _ _ _ => ⟨(), trivial⟩

theorem sig_none_not_iff_sharesAlways :
    ¬ ((∀ p c : Unit, everywhere c → noneRel p c) ↔
        (∀ p c : Unit, noneRel p c → everywhere c → noneRel p c) ∧
          ∀ i : Unit × Unit × Unit, sharesAlways i) :=
  fun ⟨_, b⟩ => b ⟨fun _ _ h _ => h, fun _ => trivial⟩ () () trivial

theorem sig_all_not_iff_sharesNever :
    ¬ ((∀ p c : Unit, everywhere c → allRel p c) ↔
        (∀ p c : Unit, allRel p c → everywhere c → allRel p c) ∧
          ∀ i : Unit × Unit × Unit, sharesNever i) :=
  fun ⟨f, _⟩ => (f (fun _ _ _ => trivial)).2 ((), (), ())

theorem significant_iff_held_form.needs_held :
    ¬ ∀ {Pos C : Type} {living : C → Prop} {own sig : Pos → C → Prop}
        {shares : Pos × Pos × C → Prop},
      SharesRule living sig shares →
      ((∀ p c, living c → sig p c) ↔
        (∀ p c, own p c → living c → sig p c) ∧ ∀ i, shares i) :=
  fun h => sig_none_not_iff_sharesAlways
    (@h Unit Unit everywhere noneRel noneRel sharesAlways sharesRule_always_none)

theorem significant_iff_held_form.held_needed :
    ¬ HeldRel (everywhere : Unit → Prop) noneRel :=
  fun held => sig_none_not_iff_sharesAlways
    (significant_iff_held_form held sharesRule_always_none)

theorem significant_iff_held_form.needs_sharesSpec :
    ¬ ∀ {Pos C : Type} {living : C → Prop} {own sig : Pos → C → Prop}
        {shares : Pos × Pos × C → Prop},
      HeldRel living own →
      ((∀ p c, living c → sig p c) ↔
        (∀ p c, own p c → living c → sig p c) ∧ ∀ i, shares i) :=
  fun h => sig_all_not_iff_sharesNever
    (@h Unit Unit everywhere allRel allRel sharesNever heldRel_everywhere_all)

theorem significant_iff_held_form.sharesSpec_needed :
    ¬ SharesRule (everywhere : Unit → Prop) allRel sharesNever :=
  fun sharesSpec => sig_all_not_iff_sharesNever
    (significant_iff_held_form heldRel_everywhere_all sharesSpec)

/-- **`Valuation.significant_iff_held` at its model.** -/
theorem significant_iff_held_at_model : type_of% @Valuation.significant_iff_held := by
  intro Pos C V held
  exact significant_iff_held_form (shares := V.shares) (fun c _ alive => held c alive)
    (fun p q c => ⟨fun h => h, fun h => h⟩)

theorem significant_iff_held_certified :
    @Valuation.significant_iff_held = @significant_iff_held_at_model := rfl

/-! ## 2. `Becoming.Run.not_fixes_of_untaken` -/

/-- Every move of process `P` fixes its successor (`«定后»`). -/
def StepDetermined {S : Type u} {A : Type v} (P : Process S A) : Prop :=
  ∀ a, «定后» (fun s t => P.step s a t)

/-- Process `P` admits every step `(state n, act n, next n)` in the region `before`. -/
def StepsIn {I : Type} {S : Type u} {A : Type v} (P : Process S A) (before : I → Prop)
    (state next : I → S) (act : I → A) : Prop :=
  ∀ n, before n → P.step (state n) (act n) (next n)

/-- Move `b` at configuration `s` is never taken inside `before`. -/
def Untaken {I : Type} {S : Type u} {A : Type v} (before : I → Prop) (state : I → S)
    (act : I → A) (s : S) (b : A) : Prop :=
  ¬ ∃ n, before n ∧ state n = s ∧ act n = b

/-- Two configurations are apart (`¬ «静»`). -/
def Apart {S : Type u} (x y : S) : Prop := ¬ «静» x y

/-- **Root form of `Run.not_fixes_of_untaken`.** Where `P` is step-determined and admits every
step in `before`, a move `b` not taken at `s` in `before` has its outcome at `s` unfixed whenever
two distinct configurations `x` and `y` exist. -/
theorem not_fixes_of_untaken_form {S : Type u} {A : Type v} {I : Type} {P : Process S A}
    {before : I → Prop} {state next : I → S} {act : I → A} {s x y : S} {b : A}
    (determined : StepDetermined P) (steps : StepsIn P before state next act)
    (untaken : Untaken before state act s b) (two : Apart x y) :
    ¬ ∃ u, ∀ Q : Process S A, (∀ s a t t', Q.step s a t → Q.step s a t' → t = t') →
      (∀ n, before n → Q.step (state n) (act n) (next n)) → ∀ u', Q.step s b u' → u' = u := by
  intro ⟨u, fixes⟩
  let ret (u₀ : S) : Process S A :=
    ⟨fun s' a u' => (¬ (s' = s ∧ a = b) ∧ P.step s' a u') ∨ (s' = s ∧ a = b ∧ u' = u₀)⟩
  have ret_det (u₀ : S) : ∀ s' a t t', (ret u₀).step s' a t → (ret u₀).step s' a t' → t = t'
    | _, _, _, _, .inl ⟨_, h1⟩, .inl ⟨_, h2⟩ => determined _ _ _ ⟨_, h1, h2⟩
    | _, _, _, _, .inl ⟨no, _⟩, .inr ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ no
    | _, _, _, _, .inr ⟨h1, h2, _⟩, .inl ⟨no, _⟩ => absurd ⟨h1, h2⟩ no
    | _, _, _, _, .inr ⟨_, _, h1⟩, .inr ⟨_, _, h2⟩ => h1.trans h2.symm
  have ret_steps (u₀ : S) : ∀ n, before n → (ret u₀).step (state n) (act n) (next n) :=
    fun n hn => .inl ⟨fun ⟨hs, ha⟩ => untaken ⟨n, hn, hs, ha⟩, steps n hn⟩
  exact two (_root_.Becoming.Kernel.Modal.merged_reads_alike
    (reads := fun w v => v = w) (same := Eq)
    (fun _ _ _ h1 h2 => h1.trans h2.symm)
    (judge := fun _ : Unit => u) (k := ()) (k' := ()) rfl
    (fixes (ret x) (ret_det x) (ret_steps x) x (.inr ⟨rfl, rfl, rfl⟩))
    (fixes (ret y) (ret_det y) (ret_steps y) y (.inr ⟨rfl, rfl, rfl⟩)))

theorem lift_false_ne_true : ULift.up.{u} false ≠ ULift.up.{u} true :=
  fun h => Bool.noConfusion (congrArg ULift.down h)

theorem stepDetermined_noSteps :
    StepDetermined (noSteps : Process (ULift.{u} Bool) PUnit.{v + 1}) :=
  fun _ _ _ ⟨_, h, _⟩ => False.elim h

theorem stepDetermined_onlyFalse :
    StepDetermined (liftOnlyFalseSteps : Process (ULift.{u} Bool) PUnit.{v + 1}) :=
  fun _ _ _ ⟨_, h1, h2⟩ => h1.trans h2.symm

theorem stepDetermined_punit :
    StepDetermined (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}) :=
  fun _ _ _ _ => rfl

theorem stepsIn_allSteps_split :
    StepsIn (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}) everywhere
      liftConstFalse liftBool punitConst :=
  fun _ _ => trivial

theorem stepsIn_onlyFalse :
    StepsIn (liftOnlyFalseSteps : Process (ULift.{u} Bool) PUnit.{v + 1}) everywhere
      (fun _ : Unit => ULift.up false) (fun _ : Unit => ULift.up false) punitConst :=
  fun _ _ => rfl

theorem stepsIn_vacuous_punit :
    StepsIn (I := Unit) (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}) nowhere
      (punitConst : Unit → PUnit.{u + 1}) (punitConst : Unit → PUnit.{u + 1})
      (punitConst : Unit → PUnit.{v + 1}) :=
  fun _ f => False.elim f

theorem untaken_false_at_true :
    Untaken (everywhere : Bool → Prop) (liftConstFalse : Bool → ULift.{u} Bool)
      (punitConst : Bool → PUnit.{v + 1}) (ULift.up true) PUnit.unit :=
  fun ⟨_, _, h, _⟩ => lift_false_ne_true h

theorem untaken_vacuous_punit :
    Untaken (nowhere : Unit → Prop) (punitConst : Unit → PUnit.{u + 1})
      (punitConst : Unit → PUnit.{v + 1}) PUnit.unit PUnit.unit :=
  fun ⟨_, f, _, _⟩ => f

theorem apart_lift_false_true :
    Apart (ULift.up.{u} false) (ULift.up.{u} true) :=
  lift_false_ne_true

theorem split_steps_fix_vacuously :
    ¬ (¬ ∃ u : ULift.{u} Bool, ∀ _Q : Process (ULift.{u} Bool) PUnit.{v + 1},
        (∀ s a t t', _Q.step s a t → _Q.step s a t' → t = t') →
        (∀ n, everywhere n → _Q.step (liftConstFalse n) (punitConst n) (liftBool n)) →
        ∀ u', _Q.step (ULift.up true) PUnit.unit u' → u' = u) :=
  fun nf => nf ⟨ULift.up false, fun _Q det steps _ _ =>
    False.elim (lift_false_ne_true (det _ _ _ _ (steps false trivial) (steps true trivial)))⟩

theorem onlyFalse_steps_fix_false :
    ¬ (¬ ∃ u : ULift.{u} Bool, ∀ _Q : Process (ULift.{u} Bool) PUnit.{v + 1},
        (∀ s a t t', _Q.step s a t → _Q.step s a t' → t = t') →
        (∀ n : Unit, everywhere n → _Q.step (ULift.up false) PUnit.unit (ULift.up false)) →
        ∀ _u', _Q.step (ULift.up false) PUnit.unit _u' → _u' = u) :=
  fun nf => nf ⟨ULift.up false, fun _Q det steps _u' h =>
    det _ _ _ _ h (steps () trivial)⟩

theorem punit_fixes_unit :
    ¬ (¬ ∃ u : PUnit.{u + 1}, ∀ _Q : Process PUnit.{u + 1} PUnit.{v + 1},
        (∀ s a t t', _Q.step s a t → _Q.step s a t' → t = t') →
        (∀ n : Unit, nowhere n → _Q.step PUnit.unit PUnit.unit PUnit.unit) →
        ∀ u', _Q.step PUnit.unit PUnit.unit u' → u' = u) :=
  fun nf => nf ⟨PUnit.unit, fun _ _ _ _ _ => rfl⟩

theorem not_fixes_of_untaken_form.needs_determined :
    ¬ ∀ {S : Type u} {A : Type v} {I : Type} {P : Process S A}
        {before : I → Prop} {state next : I → S} {act : I → A} {s x y : S} {b : A},
      StepsIn P before state next act →
      Untaken before state act s b → Apart x y →
      ¬ ∃ u, ∀ Q : Process S A, (∀ s a t t', Q.step s a t → Q.step s a t' → t = t') →
        (∀ n, before n → Q.step (state n) (act n) (next n)) → ∀ u', Q.step s b u' → u' = u :=
  fun h => split_steps_fix_vacuously
    (@h (ULift.{u} Bool) PUnit.{v + 1} Bool allSteps everywhere liftConstFalse liftBool punitConst
      (ULift.up true) (ULift.up false) (ULift.up true) PUnit.unit
      stepsIn_allSteps_split untaken_false_at_true apart_lift_false_true)

theorem not_fixes_of_untaken_form.determined_needed :
    ¬ StepDetermined (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}) :=
  fun det => split_steps_fix_vacuously
    (not_fixes_of_untaken_form det stepsIn_allSteps_split untaken_false_at_true
      apart_lift_false_true)

theorem not_fixes_of_untaken_form.needs_steps :
    ¬ ∀ {S : Type u} {A : Type v} {I : Type} {P : Process S A}
        {before : I → Prop} {state next : I → S} {act : I → A} {s x y : S} {b : A},
      StepDetermined P →
      Untaken before state act s b → Apart x y →
      ¬ ∃ u, ∀ Q : Process S A, (∀ s a t t', Q.step s a t → Q.step s a t' → t = t') →
        (∀ n, before n → Q.step (state n) (act n) (next n)) → ∀ u', Q.step s b u' → u' = u :=
  fun h => split_steps_fix_vacuously
    (@h (ULift.{u} Bool) PUnit.{v + 1} Bool noSteps everywhere liftConstFalse liftBool punitConst
      (ULift.up true) (ULift.up false) (ULift.up true) PUnit.unit
      stepDetermined_noSteps untaken_false_at_true apart_lift_false_true)

theorem not_fixes_of_untaken_form.steps_needed :
    ¬ StepsIn (noSteps : Process (ULift.{u} Bool) PUnit.{v + 1}) everywhere
        liftConstFalse liftBool punitConst :=
  fun steps => split_steps_fix_vacuously
    (not_fixes_of_untaken_form stepDetermined_noSteps steps untaken_false_at_true
      apart_lift_false_true)

theorem not_fixes_of_untaken_form.needs_untaken :
    ¬ ∀ {S : Type u} {A : Type v} {I : Type} {P : Process S A}
        {before : I → Prop} {state next : I → S} {act : I → A} {s x y : S} {b : A},
      StepDetermined P → StepsIn P before state next act →
      Apart x y →
      ¬ ∃ u, ∀ Q : Process S A, (∀ s a t t', Q.step s a t → Q.step s a t' → t = t') →
        (∀ n, before n → Q.step (state n) (act n) (next n)) → ∀ u', Q.step s b u' → u' = u :=
  fun h => onlyFalse_steps_fix_false
    (@h (ULift.{u} Bool) PUnit.{v + 1} Unit liftOnlyFalseSteps everywhere
      (fun _ => ULift.up false) (fun _ => ULift.up false) punitConst
      (ULift.up false) (ULift.up false) (ULift.up true) PUnit.unit
      stepDetermined_onlyFalse stepsIn_onlyFalse apart_lift_false_true)

theorem not_fixes_of_untaken_form.untaken_needed :
    ¬ Untaken (everywhere : Unit → Prop) (fun _ => ULift.up.{u} false)
        (punitConst : Unit → PUnit.{v + 1}) (ULift.up.{u} false) PUnit.unit :=
  fun untaken => onlyFalse_steps_fix_false
    (not_fixes_of_untaken_form stepDetermined_onlyFalse stepsIn_onlyFalse untaken
      apart_lift_false_true)

theorem not_fixes_of_untaken_form.needs_two :
    ¬ ∀ {S : Type u} {A : Type v} {I : Type} {P : Process S A}
        {before : I → Prop} {state next : I → S} {act : I → A} {s _x _y : S} {b : A},
      StepDetermined P → StepsIn P before state next act →
      Untaken before state act s b →
      ¬ ∃ u, ∀ Q : Process S A, (∀ s a t t', Q.step s a t → Q.step s a t' → t = t') →
        (∀ n, before n → Q.step (state n) (act n) (next n)) → ∀ u', Q.step s b u' → u' = u :=
  fun h => punit_fixes_unit
    (@h PUnit.{u + 1} PUnit.{v + 1} Unit allSteps nowhere punitConst punitConst punitConst
      PUnit.unit PUnit.unit PUnit.unit PUnit.unit
      stepDetermined_punit stepsIn_vacuous_punit untaken_vacuous_punit)

theorem not_fixes_of_untaken_form.two_needed :
    ¬ Apart (PUnit.unit : PUnit.{u + 1}) PUnit.unit :=
  fun two => punit_fixes_unit.{u, 0}
    (not_fixes_of_untaken_form.{u, 0} stepDetermined_punit.{u, 0}
      stepsIn_vacuous_punit.{u, 0} untaken_vacuous_punit.{u, 0} two)

/-- **`Run.not_fixes_of_untaken` at its model.** -/
theorem not_fixes_of_untaken_at_model : type_of% @Run.not_fixes_of_untaken := by
  intro S A P determined r t s b untaken x y two
  exact not_fixes_of_untaken_form
    (P := P) (before := fun n => n < t) (state := r.state) (next := fun n => r.state (n + 1))
    (act := r.act) (s := s) (b := b) (x := x) (y := y)
    (fun a _ _ ⟨_, h1, h2⟩ => determined _ a _ _ h1 h2)
    (fun n _ => r.step n)
    untaken
    two

theorem not_fixes_of_untaken_certified :
    @Run.not_fixes_of_untaken = @not_fixes_of_untaken_at_model := rfl

/-! ## 3. `Becoming.Dependence.Overdetermined.only_together` -/

/-- The loss is overdetermined across every part. -/
def OverdeterminedRel {S : Type u} {A : Type v} {F : Type} (P : Process S A) (withheld : F → S)
    (s : S) (a : A) (req met : S → Prop) (fell : S → S → Prop) : Prop :=
  (∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
    ∀ f, ∃ t, P.step (withheld f) a t ∧ req (withheld f) ∧ met (withheld f) ∧ fell (withheld f) t

/-- Withholding all parts together keeps the condition while the unwithheld step breaks it. -/
def TogetherRel {S : Type u} {A : Type v} (P : Process S A) (allWithheld s : S) (a : A)
    (req met : S → Prop) (kept fell : S → S → Prop) : Prop :=
  (∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
    (∃ t, P.step allWithheld a t) ∧ ∀ t, P.step allWithheld a t → met allWithheld ∧ kept allWithheld t

/-- Keeping and falling exclude each other (`«则» kept («非» fell)`). -/
def ExclusiveRel {S : Type u} (kept fell : S → S → Prop) : Prop :=
  «则» kept («非» fell)

/-- **Root form of `Dependence.Overdetermined.only_together`.** -/
theorem only_together_form {S : Type u} {A : Type v} {F : Type} {P : Process S A}
    {withheld : F → S} {allWithheld : S} {fs : List F} {s : S} {a : A}
    {req met : S → Prop} {kept fell : S → S → Prop}
    (over : OverdeterminedRel P withheld s a req met fell)
    (together : TogetherRel P allWithheld s a req met kept fell)
    (exclusive : ExclusiveRel kept fell) :
    ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
      (∃ t, P.step allWithheld a t) ∧ ∀ t, P.step allWithheld a t → met allWithheld ∧ kept allWithheld t) ∧
      ∀ f, f ∈ fs → ¬ ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
        (∃ t, P.step (withheld f) a t) ∧ ∀ t, P.step (withheld f) a t → met (withheld f) ∧ kept (withheld f) t) :=
  ⟨together, fun f _ ⟨_, _, keeps⟩ => match over.2 f with
    | ⟨t, step, _, _, hFell⟩ => exclusive (withheld f) t (keeps t step).2 hFell⟩

/-- Equivalence bridge reading `Nat` strict order `<` as `¬ (· ≤ ·)`. -/
theorem nat_lt_iff_not_le (a b : Nat) : a < b ↔ ¬ (b ≤ a) :=
  ⟨Nat.not_le_of_gt, Nat.gt_of_not_le⟩

def keptTrueAtTrue : ULift.{u} Bool → ULift.{u} Bool → Prop :=
  fun r _ => r.down = true

def fellAtFalse : ULift.{u} Bool → ULift.{u} Bool → Prop :=
  fun r _ => r.down = false

theorem overdetermined_on_unit_fell :
    OverdeterminedRel (allSteps : Process PUnit.{u + 1} PUnit.{v + 1})
      (fun _ : Unit => PUnit.unit) PUnit.unit PUnit.unit everywhere everywhere allRel :=
  ⟨⟨PUnit.unit, trivial, trivial, trivial, trivial⟩,
   fun _ => ⟨PUnit.unit, trivial, trivial, trivial, trivial⟩⟩

theorem together_on_false_to_true :
    TogetherRel (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1})
      (ULift.up true) (ULift.up false) PUnit.unit everywhere everywhere keptTrueAtTrue fellAtFalse :=
  ⟨⟨ULift.up false, trivial, trivial, trivial, rfl⟩,
   ⟨ULift.up true, trivial⟩, fun _ _ => ⟨trivial, rfl⟩⟩

theorem together_on_unit_kept :
    TogetherRel (allSteps : Process PUnit.{u + 1} PUnit.{v + 1})
      PUnit.unit PUnit.unit PUnit.unit everywhere everywhere allRel allRel :=
  ⟨⟨PUnit.unit, trivial, trivial, trivial, trivial⟩,
   ⟨PUnit.unit, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩

theorem exclusive_keptTrue_fellFalse :
    ExclusiveRel (keptTrueAtTrue : ULift.{u} Bool → ULift.{u} Bool → Prop) fellAtFalse :=
  fun _ _ hk hf => Bool.noConfusion (hk.symm.trans hf)

theorem exclusive_vacuous_noneRel :
    ExclusiveRel (noneRel : PUnit.{u + 1} → PUnit.{u + 1} → Prop) allRel :=
  fun _ _ hk _ => hk

theorem only_together_fails_on_true :
    ¬ (((∃ t, (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}).step (ULift.up false)
            (PUnit.unit : PUnit.{v + 1}) t ∧
          everywhere (ULift.up false) ∧ everywhere (ULift.up false) ∧ fellAtFalse (ULift.up false) t) ∧
        (∃ t, (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}).step (ULift.up true)
            (PUnit.unit : PUnit.{v + 1}) t) ∧
        ∀ t, (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}).step (ULift.up true)
            (PUnit.unit : PUnit.{v + 1}) t →
          everywhere (ULift.up true) ∧ keptTrueAtTrue (ULift.up true) t) ∧
      ∀ _f : Unit, _f ∈ [()] → ¬ ((∃ t, (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}).step
            (ULift.up false) (PUnit.unit : PUnit.{v + 1}) t ∧
          everywhere (ULift.up false) ∧ everywhere (ULift.up false) ∧ fellAtFalse (ULift.up false) t) ∧
        (∃ t, (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}).step (ULift.up true)
            (PUnit.unit : PUnit.{v + 1}) t) ∧
        ∀ t, (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1}).step (ULift.up true)
            (PUnit.unit : PUnit.{v + 1}) t →
          everywhere (ULift.up true) ∧ keptTrueAtTrue (ULift.up true) t)) :=
  fun ⟨_, noMem⟩ => noMem () (List.Mem.head [])
    ⟨⟨ULift.up false, trivial, trivial, trivial, rfl⟩,
     ⟨ULift.up true, trivial⟩, fun _ _ => ⟨trivial, rfl⟩⟩

theorem only_together_fails_noneRel_kept :
    ¬ (((∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t ∧
          everywhere PUnit.unit ∧ everywhere PUnit.unit ∧ allRel PUnit.unit t) ∧
        (∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t) ∧
        ∀ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t →
          everywhere PUnit.unit ∧ noneRel PUnit.unit t) ∧
      ∀ _f : Unit, _f ∈ ([] : List Unit) → ¬ ((∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step
            PUnit.unit (PUnit.unit : PUnit.{v + 1}) t ∧
          everywhere PUnit.unit ∧ everywhere PUnit.unit ∧ allRel PUnit.unit t) ∧
        (∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t) ∧
        ∀ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t →
          everywhere PUnit.unit ∧ noneRel PUnit.unit t)) :=
  fun ⟨⟨_, ⟨_, _⟩, keeps⟩, _⟩ => (keeps PUnit.unit trivial).2

theorem only_together_fails_all_kept_fell :
    ¬ (((∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t ∧
          everywhere PUnit.unit ∧ everywhere PUnit.unit ∧ allRel PUnit.unit t) ∧
        (∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t) ∧
        ∀ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t →
          everywhere PUnit.unit ∧ allRel PUnit.unit t) ∧
      ∀ _f : Unit, _f ∈ [()] → ¬ ((∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step
            PUnit.unit (PUnit.unit : PUnit.{v + 1}) t ∧
          everywhere PUnit.unit ∧ everywhere PUnit.unit ∧ allRel PUnit.unit t) ∧
        (∃ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t) ∧
        ∀ t, (allSteps : Process PUnit.{u + 1} PUnit.{v + 1}).step PUnit.unit
            (PUnit.unit : PUnit.{v + 1}) t →
          everywhere PUnit.unit ∧ allRel PUnit.unit t)) :=
  fun ⟨_, noMem⟩ => noMem () (List.Mem.head [])
    ⟨⟨PUnit.unit, trivial, trivial, trivial, trivial⟩,
     ⟨PUnit.unit, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩

theorem only_together_form.needs_over :
    ¬ ∀ {S : Type u} {A : Type v} {F : Type} {P : Process S A}
        {withheld : F → S} {allWithheld : S} {fs : List F} {s : S} {a : A}
        {req met : S → Prop} {kept fell : S → S → Prop},
      TogetherRel P allWithheld s a req met kept fell →
      ExclusiveRel kept fell →
      ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
        (∃ t, P.step allWithheld a t) ∧ ∀ t, P.step allWithheld a t → met allWithheld ∧ kept allWithheld t) ∧
        ∀ f, f ∈ fs → ¬ ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
          (∃ t, P.step (withheld f) a t) ∧ ∀ t, P.step (withheld f) a t → met (withheld f) ∧ kept (withheld f) t) :=
  fun h => only_together_fails_on_true.{u, v}
    (@h (ULift.{u} Bool) PUnit.{v + 1} Unit allSteps (fun _ => ULift.up true) (ULift.up true) [()]
      (ULift.up false) PUnit.unit everywhere everywhere keptTrueAtTrue fellAtFalse
      together_on_false_to_true exclusive_keptTrue_fellFalse)

theorem only_together_form.over_needed :
    ¬ OverdeterminedRel (allSteps : Process (ULift.{u} Bool) PUnit.{v + 1})
        (fun _ : Unit => ULift.up true) (ULift.up false) PUnit.unit everywhere everywhere fellAtFalse :=
  fun over => only_together_fails_on_true.{u, v}
    (only_together_form (fs := [()]) over together_on_false_to_true exclusive_keptTrue_fellFalse)

theorem only_together_form.needs_together :
    ¬ ∀ {S : Type u} {A : Type v} {F : Type} {P : Process S A}
        {withheld : F → S} {allWithheld : S} {fs : List F} {s : S} {a : A}
        {req met : S → Prop} {kept fell : S → S → Prop},
      OverdeterminedRel P withheld s a req met fell →
      ExclusiveRel kept fell →
      ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
        (∃ t, P.step allWithheld a t) ∧ ∀ t, P.step allWithheld a t → met allWithheld ∧ kept allWithheld t) ∧
        ∀ f, f ∈ fs → ¬ ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
          (∃ t, P.step (withheld f) a t) ∧ ∀ t, P.step (withheld f) a t → met (withheld f) ∧ kept (withheld f) t) :=
  fun h => only_together_fails_noneRel_kept.{u, v}
    (@h PUnit.{u + 1} PUnit.{v + 1} Unit allSteps (fun _ => PUnit.unit) PUnit.unit []
      PUnit.unit PUnit.unit everywhere everywhere noneRel allRel
      overdetermined_on_unit_fell exclusive_vacuous_noneRel)

theorem only_together_form.together_needed :
    ¬ TogetherRel (allSteps : Process PUnit.{u + 1} PUnit.{v + 1})
        PUnit.unit PUnit.unit PUnit.unit everywhere everywhere noneRel allRel :=
  fun together => only_together_fails_noneRel_kept.{u, v}
    (only_together_form (fs := ([] : List Unit)) overdetermined_on_unit_fell together
      exclusive_vacuous_noneRel)

theorem only_together_form.needs_exclusive :
    ¬ ∀ {S : Type u} {A : Type v} {F : Type} {P : Process S A}
        {withheld : F → S} {allWithheld : S} {fs : List F} {s : S} {a : A}
        {req met : S → Prop} {kept fell : S → S → Prop},
      OverdeterminedRel P withheld s a req met fell →
      TogetherRel P allWithheld s a req met kept fell →
      ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
        (∃ t, P.step allWithheld a t) ∧ ∀ t, P.step allWithheld a t → met allWithheld ∧ kept allWithheld t) ∧
        ∀ f, f ∈ fs → ¬ ((∃ t, P.step s a t ∧ req s ∧ met s ∧ fell s t) ∧
          (∃ t, P.step (withheld f) a t) ∧ ∀ t, P.step (withheld f) a t → met (withheld f) ∧ kept (withheld f) t) :=
  fun h => only_together_fails_all_kept_fell.{u, v}
    (@h PUnit.{u + 1} PUnit.{v + 1} Unit allSteps (fun _ => PUnit.unit) PUnit.unit [()]
      PUnit.unit PUnit.unit everywhere everywhere allRel allRel
      overdetermined_on_unit_fell together_on_unit_kept)

theorem only_together_form.exclusive_needed :
    ¬ ExclusiveRel (allRel : PUnit.{u + 1} → PUnit.{u + 1} → Prop) allRel :=
  fun exclusive => only_together_fails_all_kept_fell.{u, 0}
    (only_together_form.{u, 0} (fs := [()]) overdetermined_on_unit_fell.{u, 0}
      together_on_unit_kept.{u, 0} exclusive)

/-- **`Dependence.Overdetermined.only_together` at its model.** -/
theorem only_together_at_model : type_of% @Dependence.Overdetermined.only_together := by
  intro S A F C K P withhold fs s a g c over together
  exact only_together_form
    (withheld := fun f => withhold f s) (allWithheld := withholdAll withhold fs s)
    (fs := fs) (req := fun r => K.requires r g c) (met := fun r => K.need r g c ≤ K.level r c)
    (kept := fun r t => K.need r g c ≤ K.level t c) (fell := fun r t => K.level t c < K.need r g c)
    over together
    (fun r t hKept hFell => (nat_lt_iff_not_le (K.level t c) (K.need r g c)).mp hFell hKept)

theorem only_together_certified :
    @Dependence.Overdetermined.only_together = @only_together_at_model := rfl

/-! ## 4. `Becoming.Web.paths_extension_iff_widens` & `Becoming.Direction.extension_iff_widens` -/

/-- A frame's realization on `(f, t)` agrees with `admits` on `(t, f)`. -/
def RealizesAs {S F T : Type} (realized : S → F × T → Prop) (admits : S → T → F → Prop) : Prop :=
  ∀ s f t, realized s (f, t) ↔ admits s t f

/-- Every claim counts as living, stated with `«则»` and `«一»`. -/
def AllLiving {X : Type} (living : X → Prop) : Prop :=
  «则» «一» (fun x _ => living x)

/-- **Root form of `Web.paths_extension_iff_widens` and `Direction.extension_iff_widens`.** Where
`realized` swaps pair coordinates into `admits` and every claim counts as living, extension is
widening. -/
theorem extension_iff_widens_form {S F T : Type} {realized : S → F × T → Prop}
    {admits : S → T → F → Prop} {living : F × T → Prop} {l l' : S}
    (realizes : RealizesAs realized admits) (all : AllLiving living) :
    ((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
      ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f) :=
  ⟨fun ⟨keeps, e, _, hL, hNotL'⟩ =>
    ⟨fun t f h => (realizes l f t).mp (keeps (f, t) ((realizes l' f t).mpr h)),
     e.2, e.1, (realizes l e.1 e.2).mp hL, fun h => hNotL' ((realizes l' e.1 e.2).mpr h)⟩,
   fun ⟨includes, t, f, hL, hNotL'⟩ =>
    ⟨fun e h => (realizes l e.1 e.2).mpr (includes e.2 e.1 ((realizes l' e.1 e.2).mp h)),
     (f, t), all (f, t) (f, t) trivial, (realizes l f t).mpr hL,
     fun h => hNotL' ((realizes l' f t).mp h)⟩⟩

def admitsBool : Bool → Unit → Unit → Prop := fun b _ _ => b = true
def realizedTrue : Bool → Unit × Unit → Prop := fun b _ => b = true
def realizedFalse : Bool → Unit × Unit → Prop := fun _ _ => False

theorem realizesAs_bool : RealizesAs realizedTrue admitsBool :=
  fun _ _ _ => ⟨fun h => h, fun h => h⟩

theorem allLiving_everywhere : AllLiving (everywhere : Unit × Unit → Prop) :=
  fun _ _ _ => trivial

theorem ext_false_not_iff_widens_true :
    ¬ (((∀ c : Unit × Unit, realizedFalse false c → realizedFalse true c) ∧
          ∃ c : Unit × Unit, everywhere c ∧ realizedFalse true c ∧ ¬ realizedFalse false c) ↔
        ((∀ t f : Unit, admitsBool false t f → admitsBool true t f) ∧
          ∃ t f : Unit, admitsBool true t f ∧ ¬ admitsBool false t f)) :=
  fun ⟨_, b⟩ => match b ⟨fun _ _ h => Bool.noConfusion h, (), (), rfl, fun h => Bool.noConfusion h⟩ with
    | ⟨_, _, _, h, _⟩ => h

theorem ext_nowhere_not_iff_widens_true :
    ¬ (((∀ c : Unit × Unit, realizedTrue false c → realizedTrue true c) ∧
          ∃ c : Unit × Unit, nowhere c ∧ realizedTrue true c ∧ ¬ realizedTrue false c) ↔
        ((∀ t f : Unit, admitsBool false t f → admitsBool true t f) ∧
          ∃ t f : Unit, admitsBool true t f ∧ ¬ admitsBool false t f)) :=
  fun ⟨_, b⟩ => match b ⟨fun _ _ h => Bool.noConfusion h, (), (), rfl, fun h => Bool.noConfusion h⟩ with
    | ⟨_, _, h, _, _⟩ => h

theorem extension_iff_widens_form.needs_realizes :
    ¬ ∀ {S F T : Type} {realized : S → F × T → Prop} {admits : S → T → F → Prop}
        {living : F × T → Prop} {l l' : S},
      AllLiving living →
      (((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
        ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f)) :=
  fun h => ext_false_not_iff_widens_true
    (@h Bool Unit Unit realizedFalse admitsBool everywhere true false allLiving_everywhere)

theorem extension_iff_widens_form.realizes_needed :
    ¬ RealizesAs realizedFalse admitsBool :=
  fun realizes => ext_false_not_iff_widens_true
    (extension_iff_widens_form realizes allLiving_everywhere)

theorem extension_iff_widens_form.needs_all :
    ¬ ∀ {S F T : Type} {realized : S → F × T → Prop} {admits : S → T → F → Prop}
        {living : F × T → Prop} {l l' : S},
      RealizesAs realized admits →
      (((∀ c, realized l' c → realized l c) ∧ ∃ c, living c ∧ realized l c ∧ ¬ realized l' c) ↔
        ((∀ t f, admits l' t f → admits l t f) ∧ ∃ t f, admits l t f ∧ ¬ admits l' t f)) :=
  fun h => ext_nowhere_not_iff_widens_true
    (@h Bool Unit Unit realizedTrue admitsBool nowhere true false realizesAs_bool)

theorem extension_iff_widens_form.all_needed :
    ¬ AllLiving (nowhere : Unit × Unit → Prop) :=
  fun all => ext_nowhere_not_iff_widens_true
    (extension_iff_widens_form realizesAs_bool all)

/-- **`Web.paths_extension_iff_widens` at its model.** -/
theorem paths_extension_iff_widens_at_model : type_of% @Web.paths_extension_iff_widens := by
  intro F C W l l'
  exact extension_iff_widens_form (admits := fun (p : Nat → C → Nat) t f => W.Admits (p t) t f)
    (fun _ _ _ => ⟨fun h => h, fun h => h⟩) (fun _ _ _ => True.intro)

theorem paths_extension_iff_widens_certified :
    @Web.paths_extension_iff_widens = @paths_extension_iff_widens_at_model := rfl

/-- **`Direction.extension_iff_widens` at its model.** -/
theorem direction_extension_iff_widens_at_model : type_of% @Direction.extension_iff_widens := by
  intro F C A W outcome l l'
  exact extension_iff_widens_form (admits := fun (p : Nat → C → Nat) t f => W.Admits (p t) t f)
    (fun _ _ _ => ⟨fun h => h, fun h => h⟩) (fun _ _ _ => True.intro)

theorem direction_extension_iff_widens_certified :
    @Direction.extension_iff_widens = @direction_extension_iff_widens_at_model := rfl

/-! ## 5. `Becoming.Web.selfValuation_significant_iff` -/

/-- **`Web.selfValuation_significant_iff` at its model.** Reuses `significant_iff_held_form`
directly; `(W.selfValuation rel sig).Held` holds by `fun e _ _ => ⟨e.1, fun _ _ h => h⟩`
(`WithinClosure.refl`) and standpoint neutrality matches `SharesRule` by definition. -/
theorem selfValuation_significant_iff_at_model :
    type_of% @Web.selfValuation_significant_iff := by
  intro F C W rel sig
  exact significant_iff_held_form
    (shares := (W.selfValuation rel sig).shares)
    (fun e _ _ => ⟨e.1, fun _ _ h => h⟩)
    (fun _ _ _ => Iff.rfl)

theorem selfValuation_significant_iff_certified :
    @Web.selfValuation_significant_iff = @selfValuation_significant_iff_at_model := rfl

/-! ## 6. `Becoming.forced_iff_center` -/

/-- Every standpoint `q` holds `center q` at every step `t` under `sig`. -/
def OwnCenter {Pos I F : Type} (center : Pos → F)
    (ownReq : (Pos → I → F → Prop) → Pos → Prop) : Prop :=
  ∀ sig q, ownReq sig q ↔ ∀ t, sig q t (center q)

/-- Standpoint invariance: `sig` is closed (`«闭»`) under changing standpoint at fixed `(t, g)`. -/
def InvariantAcross {Pos I F : Type}
    (invReq : (Pos → I → F → Prop) → Prop) : Prop :=
  ∀ sig, invReq sig ↔
    «闭» (fun (a b : Pos × I × F) => a.2 = b.2) (fun x => sig x.1 x.2.1 x.2.2)

/-- **Root form of `forced_iff_center`.** Across all `sig` satisfying each standpoint's own-center
requirement and standpoint-invariance (`«闭»`), `sig p t g` is forced iff `g` is some standpoint's
center. -/
theorem forced_iff_center_form {Pos I F : Type}
    {ownReq : (Pos → I → F → Prop) → Pos → Prop}
    {invReq : (Pos → I → F → Prop) → Prop}
    {center : Pos → F} {p : Pos} {t : I} {g : F}
    (ownSpec : OwnCenter center ownReq) (invSpec : InvariantAcross invReq) :
    (∀ sig : Pos → I → F → Prop, (∀ q, ownReq sig q) → invReq sig → sig p t g) ↔
      ∃ q, center q = g :=
  ⟨fun forced =>
     forced (fun _ _ x => ∃ q, center q = x)
       (fun q => (ownSpec (fun _ _ x => ∃ q', center q' = x) q).mpr fun _ => ⟨q, rfl⟩)
       ((invSpec (fun _ _ x => ∃ q', center q' = x)).mpr
         fun _ _ ⟨q', hq'⟩ hEq => congrArg Prod.snd hEq ▸ ⟨q', hq'⟩),
   fun ⟨q, hq⟩ sig hOwn hInv =>
     hq ▸ ((invSpec sig).mp hInv (q, t, center q) (p, t, center q)
       ((ownSpec sig q).mp (hOwn q) t) rfl)⟩

def constTrue : Unit → Bool := fun _ => true
def idBool : Bool → Bool := fun b => b
def ownFalse : (Unit → Unit → Bool → Prop) → Unit → Prop := fun _ _ => False
def invClosed : (Unit → Unit → Bool → Prop) → Prop :=
  fun sig => «闭» (fun (a b : Unit × Unit × Bool) => a.2 = b.2) (fun x => sig x.1 x.2.1 x.2.2)
def ownCenterBool : (Bool → Unit → Bool → Prop) → Bool → Prop :=
  fun sig q => ∀ t : Unit, sig q t (idBool q)
def invAlways : (Bool → Unit → Bool → Prop) → Prop := fun _ => True

theorem invClosed_spec : InvariantAcross invClosed := fun _ => Iff.rfl

theorem ownCenterBool_spec : OwnCenter idBool ownCenterBool := fun _ _ => Iff.rfl

theorem not_forced_ownFalse :
    ¬ ((∀ sig : Unit → Unit → Bool → Prop,
          (∀ q, ownFalse sig q) → invClosed sig → sig () () false) ↔
        ∃ q : Unit, constTrue q = false) :=
  fun h =>
    match h.mp (fun _ hOwn _ => False.elim (hOwn ())) with
    | ⟨_, heq⟩ => Bool.noConfusion heq

theorem not_forced_invAlways :
    ¬ ((∀ sig : Bool → Unit → Bool → Prop,
          (∀ q, ownCenterBool sig q) → invAlways sig → sig true () false) ↔
        ∃ q : Bool, idBool q = false) :=
  fun h =>
    Bool.noConfusion (h.mpr ⟨false, rfl⟩ (fun q _ x => q = x) (fun _ _ => rfl) trivial)

theorem forced_iff_center_form.needs_ownSpec :
    ¬ ∀ {Pos I F : Type}
        {ownReq : (Pos → I → F → Prop) → Pos → Prop}
        {invReq : (Pos → I → F → Prop) → Prop}
        {center : Pos → F} {p : Pos} {t : I} {g : F},
      InvariantAcross invReq →
      ((∀ sig : Pos → I → F → Prop, (∀ q, ownReq sig q) → invReq sig → sig p t g) ↔
        ∃ q, center q = g) :=
  fun h => not_forced_ownFalse
    (@h Unit Unit Bool ownFalse invClosed constTrue () () false invClosed_spec)

theorem forced_iff_center_form.ownSpec_needed :
    ¬ OwnCenter constTrue ownFalse :=
  fun ownSpec => not_forced_ownFalse (forced_iff_center_form ownSpec invClosed_spec)

theorem forced_iff_center_form.needs_invSpec :
    ¬ ∀ {Pos I F : Type}
        {ownReq : (Pos → I → F → Prop) → Pos → Prop}
        {invReq : (Pos → I → F → Prop) → Prop}
        {center : Pos → F} {p : Pos} {t : I} {g : F},
      OwnCenter center ownReq →
      ((∀ sig : Pos → I → F → Prop, (∀ q, ownReq sig q) → invReq sig → sig p t g) ↔
        ∃ q, center q = g) :=
  fun h => not_forced_invAlways
    (@h Bool Unit Bool ownCenterBool invAlways idBool true () false ownCenterBool_spec)

theorem forced_iff_center_form.invSpec_needed :
    ¬ InvariantAcross (Pos := Bool) (I := Unit) (F := Bool) invAlways :=
  fun invSpec => not_forced_invAlways (forced_iff_center_form ownCenterBool_spec invSpec)

/-- Pure `0`-theorem equivalence bridge reading `SubTrue (Boundary (fun _ _ => False) (center q))`
along `SignificantWithin`. -/
theorem subTrue_empty_boundary_iff {Pos F : Type} (center : Pos → F)
    (sig : Pos → Nat → F → Prop) (q : Pos) :
    SubTrue (Boundary (fun _ _ => False) (center q)) (SignificantWithin sig q) ↔
      ∀ t, sig q t (center q) :=
  ⟨fun ⟨_, boundary, holds⟩ t => holds (center q) boundary.2 t,
   fun own => ⟨fun g => g = center q, ⟨fun _ _ _ no => no.elim, rfl⟩,
     fun _ same t => Eq.subst (motive := fun x => sig q t x) same.symm (own t)⟩⟩

/-- Pure `0`-theorem equivalence bridge reading `StandpointInvariant` as `«闭»` along fixed `(t, g)`. -/
theorem standpointInvariant_iff_closed {Pos F : Type} (sig : Pos → Nat → F → Prop) :
    StandpointInvariant sig ↔
      «闭» (fun (a b : Pos × Nat × F) => a.2 = b.2) (fun x => sig x.1 x.2.1 x.2.2) :=
  ⟨fun inv a b ha hEq => hEq ▸ inv a.1 b.1 a.2.1 a.2.2 ha,
   fun closed p q t g h => closed (p, t, g) (q, t, g) h rfl⟩

/-- **`Becoming.forced_iff_center` at its model.** Meets `OwnCenter` and `InvariantAcross` via the
pure equivalence bridges `subTrue_empty_boundary_iff` and `standpointInvariant_iff_closed`. -/
theorem forced_iff_center_at_model : type_of% @forced_iff_center := by
  intro F Pos center p t g
  exact forced_iff_center_form
    (ownReq := fun sig q =>
      SubTrue (Boundary (fun _ _ => False) (center q)) (SignificantWithin sig q))
    (invReq := StandpointInvariant)
    (p := p) (t := t) (g := g)
    (fun sig q => subTrue_empty_boundary_iff center sig q)
    standpointInvariant_iff_closed

theorem forced_iff_center_certified :
    @forced_iff_center = @forced_iff_center_at_model := rfl

/-! ## 7. `Becoming.Web.significance_undetermined` -/

/-- A designated event `e` lives in `living`, stated with `«则»`. -/
def LivingEvent {E : Type} (living : E → Prop) (e : E) : Prop :=
  «则» (fun _ _ : E => True) (fun _ _ => living e)

/-- **Root form of `Web.significance_undetermined`.** With a living event `e` and an inhabited
standpoint `p`, the empty significance leaves every `Retains` vacuous and every `Adds` impossible,
universal significance holds vacuously, and empty significance is refuted. -/
theorem significance_undetermined_form {Pos I F L E : Type}
    {admits : L → I → F → Prop} {living : E → Prop} {p : Pos} {e : E}
    (alive : LivingEvent living e) :
    (∀ l l' : L,
      (∀ (t : I) (f : F), False → admits l' t f → admits l t f) ∧
      ¬ ∃ (t : I) (f : F), False ∧ admits l t f ∧ ¬ admits l' t f) ∧
    (∀ (_ : Pos) (c : E), living c → True) ∧
    ¬ ∀ (_ : Pos) (c : E), living c → False :=
  ⟨fun _ _ => ⟨fun _ _ no => False.elim no, fun ⟨_, _, no, _⟩ => no⟩,
   fun _ _ _ => trivial,
   fun all => all p e (alive e e trivial)⟩

def admitsUnit : Unit → Unit → Unit → Prop := fun _ _ _ => True

theorem not_undetermined_nowhere :
    ¬ ((∀ l l' : Unit,
          (∀ (t f : Unit), False → admitsUnit l' t f → admitsUnit l t f) ∧
          ¬ ∃ (t f : Unit), False ∧ admitsUnit l t f ∧ ¬ admitsUnit l' t f) ∧
        (∀ (_ : Unit) (c : Unit), nowhere c → True) ∧
        ¬ ∀ (_ : Unit) (c : Unit), nowhere c → False) :=
  fun h => h.2.2 fun _ _ hc => hc

theorem significance_undetermined_form.needs_alive :
    ¬ ∀ {Pos I F L E : Type}
        {admits : L → I → F → Prop} {living : E → Prop} {p : Pos} {e : E},
      (∀ l l' : L,
        (∀ (t : I) (f : F), False → admits l' t f → admits l t f) ∧
        ¬ ∃ (t : I) (f : F), False ∧ admits l t f ∧ ¬ admits l' t f) ∧
      (∀ (_ : Pos) (c : E), living c → True) ∧
      ¬ ∀ (_ : Pos) (c : E), living c → False :=
  fun h => not_undetermined_nowhere (@h Unit Unit Unit Unit Unit admitsUnit nowhere () ())

theorem significance_undetermined_form.alive_needed :
    ¬ LivingEvent (nowhere : Unit → Prop) () :=
  fun alive => not_undetermined_nowhere
    (significance_undetermined_form (Pos := Unit) (I := Unit) (F := Unit) (L := Unit)
      (admits := admitsUnit) (p := ()) alive)

/-- **`Becoming.Web.significance_undetermined` at its model.** Meets `LivingEvent` by definition,
with zero extra proofs. -/
theorem significance_undetermined_at_model : type_of% @Web.significance_undetermined := by
  intro F C Pos W own p e alive
  exact significance_undetermined_form
    (admits := fun (l : Nat → C → Nat) t f => W.Admits (l t) t f)
    (living := fun c : F × Nat => W.active c.2 c.1 ∧ ¬ W.UnderminingAt c.2 c.1)
    (p := p) (e := e)
    (fun _ _ _ => alive)

theorem significance_undetermined_certified :
    @Web.significance_undetermined = @significance_undetermined_at_model := rfl

end Processes

end RootForms

end Becoming
