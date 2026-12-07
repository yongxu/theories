import Becoming.GrammarLaws
import Becoming.Amounts
import Becoming.Learnable
import Becoming.LearnableRuns
import Becoming.PaceCore
import Becoming.RegimeMargin
import Becoming.Reserve
import Becoming.Arising
import Becoming.Boundaries
import Becoming.SelectionGap
import Becoming.Weightings

/-!
# Connected root forms and relational parts (`Becoming.RootForms.Connected`)

Grammar lifting for the remaining `14` `connected` central declarations from
`one-root-to-its-edge.json` that do not yet have a `RootForms` entry:

## Full Standing 2 (`under a stated hypothesis`, passing `boundary_check.lean` Tests 1–9)
1. `Becoming.Web.selfValuation_significant_iff`
   (`selfValuation_significant_iff_form`, `selfValuation_significant_iff_at_model`,
    `selfValuation_significant_iff_certified`)
2. `Becoming.forced_iff_center`
   (`forced_iff_center_form`, `forced_iff_center_at_model`, `forced_iff_center_certified`)

## Strict `relational_part` recoveries (passing Tests 1–8; Test 9 obstructed by `Nat`/model discharge)
3. `Becoming.Amounts.rests` (`ends_not_recurring`, `rests_at_model`, `rests_certified`)
4. `Becoming.Web.Carries.active_not_recurring`
   (`ends_not_recurring`, `active_not_recurring_at_model`, `active_not_recurring_certified`)
5. `Becoming.Web.Unceasing.rises`
   (`ends_not_recurring`, `unceasing_rises_at_model`, `unceasing_rises_certified`)
6. `Becoming.Web.Unceasing.activeRenewer_recurs`
   (`ends_not_recurring`, `activeRenewer_recurs_at_model`, `activeRenewer_recurs_certified`)
7. `Becoming.Pace.rule_until_reading`
   (`closed_holds_reached`, `rule_until_reading_at_model`, `rule_until_reading_certified`)
8. `Becoming.Learnable.learnable_iff`
   (`learnable_iff_form`, `learnable_iff_at_model`, `learnable_iff_certified`)
9. `Becoming.LearnableRuns.learnable_iff_tracks`
   (`learnable_iff_tracks_form`, `learnable_iff_tracks_at_model`, `learnable_iff_tracks_certified`)
10. `Becoming.RegimeMargin.Adjusted.comes_to_rest`
    (`comes_to_rest_form`, `comes_to_rest_at_model`, `comes_to_rest_certified`)
11. `Becoming.RegimeMargin.Adjusted.falls_iff_below`
    (`falls_iff_below_form`, `falls_iff_below_at_model`, `falls_iff_below_certified`)
12. `Becoming.RegimeMargin.Coupled.threshold_falls`
    (`threshold_falls_form`, `threshold_falls_at_model`, `threshold_falls_certified`)
13. `Becoming.RegimeMargin.Drawn.run_shape`
    (`run_shape_form`, `run_shape_at_model`, `run_shape_certified`)
14. `Becoming.act_courses_unselected`
    (`act_courses_unselected_form`, `act_courses_unselected_at_model`,
     `act_courses_unselected_certified`)

Every declaration has an empty axiom report (`0` axioms `[]`, zero `propext`).
-/

namespace Becoming

namespace RootForms

namespace Connected

open Generative

universe u v w

/-! ## Shared witnesses over `Unit`, `Bool`, and `Option Bool` (`Init`-only, zero amounts) -/

/-- The region holding every point. -/
def everywhere {α : Type u} : α → Prop := fun _ => True

/-- The empty region. -/
def nowhere {α : Type u} : α → Prop := fun _ => False

/-- The relation holding everywhere. -/
def allRel {α : Type u} : «际» α := fun _ _ => True

/-- The empty relation. -/
def noneRel {α : Type u} : «际» α := fun _ _ => False

/-- The region holding only `false : Bool`. -/
def onlyFalse : Bool → Prop := fun b => b = false

/-- The region holding only `true : Bool`. -/
def onlyTrue : Bool → Prop := fun b => b = true

/-- The region holding only `ULift.up true`. -/
def liftOnlyTrue : ULift.{u} Bool → Prop := fun b => b.down = true

/-- The relation holding from `true` to `false` on `Bool`. -/
def trueToFalse : «际» Bool := fun a b => a = true ∧ b = false

/-- The relation holding from `false` to `true` on `Bool`. -/
def falseToTrue : «际» Bool := fun a b => a = false ∧ b = true

/-- The relation holding only at `(false, false)` on `Bool`. -/
def falseSelf : «际» Bool := fun a b => a = false ∧ b = false

/-- The predicate on `Unit × Unit × Unit` holding everywhere. -/
def sharesAlways : Unit × Unit × Unit → Prop := fun _ => True

/-- The predicate on `Unit × Unit × Unit` holding nowhere. -/
def sharesNever : Unit × Unit × Unit → Prop := fun _ => False

/-- `true ≠ false` on `Bool`. -/
theorem true_ne_false : true ≠ false := fun h => Bool.noConfusion h

/-- `false ≠ true` on `Bool`. -/
theorem false_ne_true : false ≠ true := fun h => Bool.noConfusion h

/-- `ULift.up false ≠ ULift.up true`. -/
theorem lift_false_ne_true : ULift.up.{u} false ≠ ULift.up.{u} true :=
  fun h => Bool.noConfusion (congrArg ULift.down h)

/-! ## 1. Standing 2: `Becoming.Web.selfValuation_significant_iff` -/

/-- Every living claim lies in some position's own region, stated with `«则»`. -/
def HeldRel {Pos C : Type} (living : C → Prop) (own : Pos → C → Prop) : Prop :=
  «则» (fun c _ : C => living c) (fun c _ => ∃ p, own p c)

/-- Standpoint neutrality on triples `(p, q, c)` matches implication along `living` and `sig`. -/
def SharesRule {Pos C : Type} (living : C → Prop) (sig : Pos → C → Prop)
    (shares : Pos × Pos × C → Prop) : Prop :=
  ∀ p q c, shares (p, q, c) ↔ (living c → sig p c → sig q c)

/-- **Root form of `Web.selfValuation_significant_iff`.** Where every living claim is held by
some position and `shares` encodes standpoint neutrality, universal significance of living claims
is self-significance at every position together with `shares`. -/
theorem selfValuation_significant_iff_form {Pos C : Type} {living : C → Prop}
    {own sig : Pos → C → Prop} {shares : Pos × Pos × C → Prop}
    (held : HeldRel living own) (sharesSpec : SharesRule living sig shares) :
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

theorem selfValuation_significant_iff_form.needs_held :
    ¬ ∀ {Pos C : Type} {living : C → Prop} {own sig : Pos → C → Prop}
        {shares : Pos × Pos × C → Prop},
      SharesRule living sig shares →
      ((∀ p c, living c → sig p c) ↔
        (∀ p c, own p c → living c → sig p c) ∧ ∀ i, shares i) :=
  fun h => sig_none_not_iff_sharesAlways
    (@h Unit Unit everywhere noneRel noneRel sharesAlways sharesRule_always_none)

theorem selfValuation_significant_iff_form.held_needed :
    ¬ HeldRel (everywhere : Unit → Prop) noneRel :=
  fun held => sig_none_not_iff_sharesAlways
    (selfValuation_significant_iff_form held sharesRule_always_none)

theorem selfValuation_significant_iff_form.needs_sharesSpec :
    ¬ ∀ {Pos C : Type} {living : C → Prop} {own sig : Pos → C → Prop}
        {shares : Pos × Pos × C → Prop},
      HeldRel living own →
      ((∀ p c, living c → sig p c) ↔
        (∀ p c, own p c → living c → sig p c) ∧ ∀ i, shares i) :=
  fun h => sig_all_not_iff_sharesNever
    (@h Unit Unit everywhere allRel allRel sharesNever heldRel_everywhere_all)

theorem selfValuation_significant_iff_form.sharesSpec_needed :
    ¬ SharesRule (everywhere : Unit → Prop) allRel sharesNever :=
  fun sharesSpec => sig_all_not_iff_sharesNever
    (selfValuation_significant_iff_form heldRel_everywhere_all sharesSpec)

/-- **`Web.selfValuation_significant_iff` at its model (Standing 2, Tests 1–9).** Meets `HeldRel`
directly via `fun e _ _ => ⟨e.1, fun _ _ holds => holds⟩` (definitional reflexivity of
`WithinClosure` / `«所闭»`) and `SharesRule` by definition. -/
theorem selfValuation_significant_iff_at_model : type_of% @Web.selfValuation_significant_iff := by
  intro F C W rel sig
  exact selfValuation_significant_iff_form
    (shares := (W.selfValuation rel sig).shares)
    (fun e _ _ => ⟨e.1, fun _ _ holds => holds⟩)
    (fun p q c => ⟨fun h => h, fun h => h⟩)

/-- Certificate tying `Web.selfValuation_significant_iff` to `selfValuation_significant_iff_at_model`. -/
theorem selfValuation_significant_iff_certified :
    @Web.selfValuation_significant_iff = @selfValuation_significant_iff_at_model := rfl

/-! ## 2. Standing 2: `Becoming.forced_iff_center` -/

/-- A relation is contained in identity (`«则» rel «静»`). -/
def SubRelId {F : Type} (rel : «际» F) : Prop :=
  «则» rel «静»

/-- **Root form of `forced_iff_center`.** Where `rel` relates only identical points, the
continuation of `g` has significance from `p` under every standpoint-invariant significance making
each standpoint's `rel`-closed boundary around its center sub-true iff `g` is some standpoint's
center. -/
theorem forced_iff_center_form {Pos F I : Type} {rel : «际» F} {center : Pos → F}
    {p : Pos} {t : I} {g : F} (subId : SubRelId rel) :
    (∀ sig : Pos → I → F → Prop,
        (∀ q, ∃ region, («闭» rel region ∧ region (center q)) ∧ (∀ x, region x → ∀ u, sig q u x)) →
          (∀ p' q' u x, sig p' u x → sig q' u x) → sig p t g) ↔
      ∃ q, center q = g :=
  ⟨fun forced =>
    have closedCenter : ∀ q, «闭» rel («所闭» rel (center q)) :=
      fun _ x y hx hrel P hP hp => hP x y (hx P hP hp) hrel
    match forced (fun _ _ x => ∃ q, «所闭» rel (center q) x)
      (fun q => ⟨«所闭» rel (center q), ⟨closedCenter q, fun _ _ hx => hx⟩,
        fun _ within _ => ⟨q, within⟩⟩)
      (fun _ _ _ _ h => h) with
    | ⟨q, within⟩ =>
      ⟨q, within (fun y => center q = y)
        (fun x y hqx hxy => hqx.trans (subId x y hxy)) rfl⟩,
   fun ⟨q, same⟩ sig own invariant =>
     match own q with
     | ⟨_, ⟨_, hcenter⟩, hsig⟩ =>
       Eq.subst (motive := fun x => sig p t x) same
         (invariant q p t (center q) (hsig (center q) hcenter t))⟩

def centerTrue : Unit → Bool := fun _ => true

theorem not_forced_allRel_false :
    ¬ ((∀ sig : Unit → Unit → Bool → Prop,
          (∀ _ : Unit, ∃ region, («闭» allRel region ∧ region (centerTrue ())) ∧
            (∀ x, region x → ∀ u, sig () u x)) →
          (∀ p' q' u x, sig p' u x → sig q' u x) → sig () () false) ↔
        ∃ _ : Unit, centerTrue () = false) :=
  fun ⟨mp, _⟩ =>
    match mp (fun _ own _ => match own () with
      | ⟨_, ⟨closed, htrue⟩, hsig⟩ => hsig false (closed true false htrue trivial) ()) with
    | ⟨(), eq⟩ => Bool.noConfusion eq

theorem forced_iff_center_form.needs_subId :
    ¬ ∀ {Pos F I : Type} {rel : «际» F} {center : Pos → F} {p : Pos} {t : I} {g : F},
      (∀ sig : Pos → I → F → Prop,
          (∀ q, ∃ region, («闭» rel region ∧ region (center q)) ∧ (∀ x, region x → ∀ u, sig q u x)) →
            (∀ p' q' u x, sig p' u x → sig q' u x) → sig p t g) ↔
        ∃ q, center q = g :=
  fun h => not_forced_allRel_false
    (@h Unit Bool Unit allRel centerTrue () () false)

theorem forced_iff_center_form.subId_needed :
    ¬ SubRelId (F := Bool) allRel :=
  fun subId => not_forced_allRel_false
    (forced_iff_center_form (Pos := Unit) (F := Bool) (I := Unit)
      (center := centerTrue) (p := ()) (t := ()) (g := false) subId)

/-- **`forced_iff_center` at its model (Standing 2, Tests 1–9).** Meets `SubRelId` for the empty
relation `fun _ _ => False` by `False.elim`, with zero extra theorems. -/
theorem forced_iff_center_at_model : type_of% @forced_iff_center := by
  intro Pos F center p t g
  exact forced_iff_center_form (I := Nat) (rel := fun _ _ => False) (fun _ _ h => False.elim h)

/-- Certificate tying `forced_iff_center` to `forced_iff_center_at_model`. -/
theorem forced_iff_center_certified :
    @forced_iff_center = @forced_iff_center_at_model := rfl

/-! ## 3. Shared `relational_part` for rest / non-recurrence (`«尽则不或屡»`): `ends_not_recurring`

Covers:
- `Becoming.Amounts.rests`
- `Becoming.Web.Carries.active_not_recurring`
- `Becoming.Web.Unceasing.rises`
- `Becoming.Web.Unceasing.activeRenewer_recurs`
-/

/-- `order` starts at `T` and stays closed from `T` onward under composition with `order` and
under `step`. -/
def ProgressOrder {I : Type} (order : «际» I) (step : I → I) (T : I) : Prop :=
  order T T ∧ (∀ a b, order T a → order a b → order T b) ∧ (∀ t, order T t → order T (step t))

/-- Moving forward along `order` from `T` onward stays within the `Q`-closure along `g`. -/
def ReachesAlong {I X : Type} (Q : «际» X) (order : «际» I) (g : I → X) (T : I) : Prop :=
  ∀ n t, order T n → order n t → «所闭» Q (g n) (g t)

/-- Whenever `P` holds from `T` onward, `g` takes an `F`-step across `step`. -/
def LosesAt {I X : Type} (F : «际» X) (order : «际» I) (g : I → X) (step : I → I) (T : I)
    (P : I → Prop) : Prop :=
  ∀ t, order T t → P t → F (g t) (g (step t))

/-- Every `«所闭» Q` then `F` course from `g T` ends (`«尽»`). -/
def EndsFrom {I X : Type} (Q F : «际» X) (g : I → X) (T : I) : Prop :=
  «尽» («而» («所闭» Q) F) «一» (g T)

private theorem ends_not_recurring_aux {I X : Type} {order : «际» I} {Q F : «际» X}
    {g : I → X} {step : I → I} {T : I} {P : I → Prop}
    (progress : ProgressOrder order step T) (reaches : ReachesAlong Q order g T)
    (loses : LosesAt F order g step T P) (recurs : ∀ N, ∃ t, order N t ∧ P t) :
    ∀ x, «尽» («而» («所闭» Q) F) «一» x → ∀ n, order T n → g n = x → False
  | _, .mk hBox, n, hn, eq =>
    match recurs n with
    | ⟨t, hnt, hPt⟩ =>
      have ht : order T t := progress.2.1 n t hn hnt
      have hClos : «所闭» Q (g n) (g t) := reaches n t hn hnt
      have hF : F (g t) (g (step t)) := loses t ht hPt
      ends_not_recurring_aux progress reaches loses recurs (g (step t))
        (hBox (g (step t)) ⟨⟨g t, Eq.subst (motive := fun z => «所闭» Q z (g t)) eq hClos, hF⟩,
          trivial⟩)
        (step t) (progress.2.2 t ht) rfl

/-- **Root form of rest / non-recurrence (`Amounts.rests`, `Carries.active_not_recurring`,
`Unceasing.rises`, `Unceasing.activeRenewer_recurs`).** Where `order` progresses from `T` through
`step`, stays within `Q`-closure along `g`, falls by `F` at every `P`-step from `T` onward, and
every `«所闭» Q`-then-`F` course from `g T` ends (`«尽»`), `P` does not recur along `order`. -/
theorem ends_not_recurring {I X : Type} {order : «际» I} {Q F : «际» X} {g : I → X}
    {step : I → I} {T : I} {P : I → Prop}
    (progress : ProgressOrder order step T) (reaches : ReachesAlong Q order g T)
    (loses : LosesAt F order g step T P) (ends : EndsFrom Q F g T) :
    ¬ ∀ N, ∃ t, order N t ∧ P t :=
  fun recurs =>
    match recurs T with
    | ⟨t, hTt, hPt⟩ =>
      match ends with
      | .mk hBox =>
        ends_not_recurring_aux progress reaches loses recurs (g (step t))
          (hBox (g (step t)) ⟨⟨g t, reaches T t progress.1 hTt, loses t hTt hPt⟩, trivial⟩)
          (step t) (progress.2.2 t hTt) rfl

def optBool (x : Option Bool) : Bool :=
  Option.casesOn x true (fun b => b)

def optStep (x : Option Bool) : Option Bool :=
  Option.casesOn x (some true) (fun _ => some false)

def optOrder (a b : Option Bool) : Prop :=
  Option.casesOn a
    (Option.casesOn b False (fun bb => Bool.casesOn bb False True))
    (fun ba => Bool.casesOn ba
      (Option.casesOn b False (fun bb => Bool.casesOn bb True False))
      (Option.casesOn b False (fun bb => Bool.casesOn bb False True)))

theorem reachesAlong_optOrder : ReachesAlong noneRel optOrder optBool none :=
  fun n t hn hnt => match n with
    | none => False.elim hn
    | some false => False.elim hn
    | some true => match t with
      | none => False.elim hnt
      | some false => False.elim hnt
      | some true => «所闭之自反» noneRel true

theorem losesAt_optOrder : LosesAt trueToFalse optOrder optBool optStep none everywhere :=
  fun t ht _ => match t with
    | none => False.elim ht
    | some false => False.elim ht
    | some true => ⟨rfl, rfl⟩

theorem endsFrom_trueToFalse_none : EndsFrom noneRel trueToFalse optBool none :=
  .mk fun y ⟨⟨z, hz, hf⟩, _⟩ =>
    have hzt : z = true := hz (fun b => b = true) (fun _ _ _ h => False.elim h) rfl
    have hyf : y = false := (Eq.subst (motive := fun w => trueToFalse w y) hzt hf).2
    Eq.subst (motive := fun w => «尽» («而» («所闭» noneRel) trueToFalse) «一» w) hyf.symm
      (.mk fun y' ⟨⟨z', hz', hf'⟩, _⟩ =>
        have hzf : z' = false := hz' (fun b => b = false) (fun _ _ _ h => False.elim h) rfl
        Bool.noConfusion (Eq.subst (motive := fun w => trueToFalse w y') hzf hf').1)

theorem recurs_optOrder : ∀ N : Option Bool, ∃ t, optOrder N t ∧ everywhere t
  | none => ⟨some true, trivial, trivial⟩
  | some true => ⟨some true, trivial, trivial⟩
  | some false => ⟨some false, trivial, trivial⟩

theorem not_not_recurs_optOrder : ¬ (¬ ∀ N : Option Bool, ∃ t, optOrder N t ∧ everywhere t) :=
  fun no => no recurs_optOrder

theorem progressOrder_bool_all : ProgressOrder (allRel : «际» Bool) id true :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem losesAt_falseSelf_bool : LosesAt falseSelf (allRel : «际» Bool) id id true onlyFalse :=
  fun _ _ ht => ⟨ht, ht⟩

theorem endsFrom_falseSelf_true : EndsFrom noneRel falseSelf (id : Bool → Bool) true :=
  .mk fun y ⟨⟨z, hz, hf⟩, _⟩ =>
    have hzt : z = true := hz (fun b => b = true) (fun _ _ _ h => False.elim h) rfl
    Bool.noConfusion (Eq.subst (motive := fun w => falseSelf w y) hzt hf).1

theorem recurs_bool_onlyFalse : ∀ N : Bool, ∃ t : Bool, allRel N t ∧ onlyFalse t :=
  fun _ => ⟨false, trivial, rfl⟩

theorem not_not_recurs_bool_onlyFalse : ¬ (¬ ∀ N : Bool, ∃ t, allRel N t ∧ onlyFalse t) :=
  fun no => no recurs_bool_onlyFalse

theorem progressOrder_unit_all : ProgressOrder (allRel : «际» Unit) id () :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

theorem reachesAlong_unit_none : ReachesAlong (noneRel : «际» Unit) allRel id () :=
  fun _ _ _ _ => «所闭之自反» noneRel ()

theorem losesAt_unit_all : LosesAt (allRel : «际» Unit) allRel id id () everywhere :=
  fun _ _ _ => trivial

theorem endsFrom_unit_noneRel : EndsFrom (noneRel : «际» Unit) noneRel id () :=
  .mk fun _ ⟨⟨_, _, hf⟩, _⟩ => False.elim hf

theorem recurs_unit_all : ∀ N : Unit, ∃ t : Unit, allRel N t ∧ everywhere t :=
  fun _ => ⟨(), trivial, trivial⟩

theorem not_not_recurs_unit_all : ¬ (¬ ∀ N : Unit, ∃ t, allRel N t ∧ everywhere t) :=
  fun no => no recurs_unit_all

theorem ends_not_recurring.needs_progress :
    ¬ ∀ {I X : Type} {order : «际» I} {Q F : «际» X} {g : I → X} {step : I → I} {T : I}
        {P : I → Prop},
      ReachesAlong Q order g T → LosesAt F order g step T P → EndsFrom Q F g T →
      ¬ ∀ N, ∃ t, order N t ∧ P t :=
  fun h => not_not_recurs_optOrder
    (@h (Option Bool) Bool optOrder noneRel trueToFalse optBool optStep none everywhere
      reachesAlong_optOrder losesAt_optOrder endsFrom_trueToFalse_none)

theorem ends_not_recurring.progress_needed :
    ¬ ProgressOrder optOrder optStep none :=
  fun progress => not_not_recurs_optOrder
    (ends_not_recurring progress reachesAlong_optOrder losesAt_optOrder endsFrom_trueToFalse_none)

theorem ends_not_recurring.needs_reaches :
    ¬ ∀ {I X : Type} {order : «际» I} {Q F : «际» X} {g : I → X} {step : I → I} {T : I}
        {P : I → Prop},
      ProgressOrder order step T → LosesAt F order g step T P → EndsFrom Q F g T →
      ¬ ∀ N, ∃ t, order N t ∧ P t :=
  fun h => not_not_recurs_bool_onlyFalse
    (@h Bool Bool allRel noneRel falseSelf id id true onlyFalse
      progressOrder_bool_all losesAt_falseSelf_bool endsFrom_falseSelf_true)

theorem ends_not_recurring.reaches_needed :
    ¬ ReachesAlong noneRel (allRel : «际» Bool) id true :=
  fun reaches => not_not_recurs_bool_onlyFalse
    (ends_not_recurring progressOrder_bool_all reaches losesAt_falseSelf_bool endsFrom_falseSelf_true)

theorem ends_not_recurring.needs_loses :
    ¬ ∀ {I X : Type} {order : «际» I} {Q F : «际» X} {g : I → X} {step : I → I} {T : I}
        {P : I → Prop},
      ProgressOrder order step T → ReachesAlong Q order g T → EndsFrom Q F g T →
      ¬ ∀ N, ∃ t, order N t ∧ P t :=
  fun h => not_not_recurs_unit_all
    (@h Unit Unit allRel noneRel noneRel id id () everywhere
      progressOrder_unit_all reachesAlong_unit_none endsFrom_unit_noneRel)

theorem ends_not_recurring.loses_needed :
    ¬ LosesAt (noneRel : «际» Unit) allRel id id () everywhere :=
  fun loses => not_not_recurs_unit_all
    (ends_not_recurring progressOrder_unit_all reachesAlong_unit_none loses endsFrom_unit_noneRel)

theorem ends_not_recurring.needs_ends :
    ¬ ∀ {I X : Type} {order : «际» I} {Q F : «际» X} {g : I → X} {step : I → I} {T : I}
        {P : I → Prop},
      ProgressOrder order step T → ReachesAlong Q order g T → LosesAt F order g step T P →
      ¬ ∀ N, ∃ t, order N t ∧ P t :=
  fun h => not_not_recurs_unit_all
    (@h Unit Unit allRel noneRel allRel id id () everywhere
      progressOrder_unit_all reachesAlong_unit_none losesAt_unit_all)

theorem ends_not_recurring.ends_needed :
    ¬ EndsFrom (noneRel : «际» Unit) allRel id () :=
  fun ends => not_not_recurs_unit_all
    (ends_not_recurring progressOrder_unit_all reachesAlong_unit_none losesAt_unit_all ends)

private theorem nat_le_reaches_from {X : Type} {Q : «际» X} {g : Nat → X} {T : Nat}
    (stepQ : ∀ t, T ≤ t → Q (g t) (g (t + 1))) {n : Nat} (hn : T ≤ n) :
    ∀ t, n ≤ t → «所闭» Q (g n) (g t)
  | 0, h => by
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h
    subst hn0
    exact «所闭之自反» Q (g 0)
  | t + 1, h =>
    match Nat.lt_or_eq_of_le h with
    | .inl hlt =>
      have hnt : n ≤ t := Nat.le_of_lt_succ hlt
      «所闭之传递» (nat_le_reaches_from stepQ hn t hnt)
        («缘在所闭» (stepQ t (Nat.le_trans hn hnt)))
    | .inr heq => by
      subst heq
      exact «所闭之自反» Q (g (t + 1))

/-- **`Becoming.Amounts.rests` at its model, its relational part (Tests 1–8).** -/
theorem rests_at_model : type_of% @Amounts.rests := by
  intro A M s ε P T m still loses within
  exact ends_not_recurring
    (order := (· ≤ ·)) (Q := fun a b => M.le b a) (F := fun a b => M.le (M.add b ε) a)
    (g := s) (step := Nat.succ) (T := T) (P := P)
    ⟨Nat.le_refl T, fun _ _ hTa hab => Nat.le_trans hTa hab, fun _ ht => Nat.le_succ_of_le ht⟩
    (fun n t hn hnt => nat_le_reaches_from still hn t hnt)
    loses
    (Amounts.falls_end m (s T) within)

/-- Certificate tying `Becoming.Amounts.rests` to `rests_at_model`. -/
theorem rests_certified : @Amounts.rests = @rests_at_model := rfl

/-- **`Becoming.Web.Carries.active_not_recurring` at its model, its relational part (Tests 1–8).** -/
theorem active_not_recurring_at_model : type_of% @Web.Carries.active_not_recurring := by
  intro F C W r carries f T unsupported
  exact ends_not_recurring
    (order := (· ≤ ·)) (Q := fun a b : Nat => b ≤ a) (F := fun a b : Nat => b < a)
    (g := fun t => r t f) (step := Nat.succ) (T := T) (P := fun t => W.active t f)
    ⟨Nat.le_refl T, fun _ _ hTa hab => Nat.le_trans hTa hab, fun _ ht => Nat.le_succ_of_le ht⟩
    (fun n t hn hnt =>
      nat_le_reaches_from (g := fun u => r u f) (fun u hu => (carries u f (unsupported u hu)).1) hn t hnt)
    (fun t ht active => (carries t f (unsupported t ht)).2 active)
    (Amounts.falls_end (M := Amounts.whole) (r T f + 1) (r T f) (Amounts.whole_within (r T f)))

/-- Certificate tying `Becoming.Web.Carries.active_not_recurring` to `active_not_recurring_at_model`. -/
theorem active_not_recurring_certified :
    @Web.Carries.active_not_recurring = @active_not_recurring_at_model := rfl

/-- **`Becoming.Web.Unceasing.rises` at its model, its relational part (Tests 1–8).** -/
theorem unceasing_rises_at_model : type_of% @Web.Unceasing.rises := by
  intro F C W cs depletes unceasing T still
  exact ends_not_recurring
    (order := (· ≤ ·)) (Q := fun a b : Nat => b ≤ a) (F := fun a b : Nat => b < a)
    (g := W.stock cs) (step := Nat.succ) (T := T) (P := fun t => ∃ f, W.Arises t f)
    ⟨Nat.le_refl T, fun _ _ hTa hab => Nat.le_trans hTa hab, fun _ ht => Nat.le_succ_of_le ht⟩
    (fun n t hn hnt => nat_le_reaches_from (fun u hu => W.stock_le cs (still u hu)) hn t hnt)
    (fun t ht arises => W.stock_lt cs (still t ht) (depletes t arises (still t ht)))
    (Amounts.falls_end (M := Amounts.whole) (W.stock cs T + 1) (W.stock cs T)
      (Amounts.whole_within (W.stock cs T)))
    (fun N => match unceasing N with | ⟨t, f, later, arises⟩ => ⟨t, later, f, arises⟩)

/-- Certificate tying `Becoming.Web.Unceasing.rises` to `unceasing_rises_at_model`. -/
theorem unceasing_rises_certified :
    @Web.Unceasing.rises = @unceasing_rises_at_model := rfl

/-- **`Becoming.Web.Unceasing.activeRenewer_recurs` at its model, its relational part (Tests 1–8).** -/
theorem activeRenewer_recurs_at_model : type_of% @Web.Unceasing.activeRenewer_recurs := by
  intro F C W renews cs made depletes unceasing T none
  exact ends_not_recurring
    (order := (· ≤ ·)) (Q := fun a b : Nat => b ≤ a) (F := fun a b : Nat => b < a)
    (g := W.stock cs) (step := Nat.succ) (T := T) (P := fun t => ∃ f, W.Arises t f)
    ⟨Nat.le_refl T, fun _ _ hTa hab => Nat.le_trans hTa hab, fun _ ht => Nat.le_succ_of_le ht⟩
    (fun n t hn hnt =>
      nat_le_reaches_from
        (fun u hu => W.stock_le cs fun c mem rises => match made u c rises with
          | ⟨f, active, renewing⟩ => none u hu f ⟨active, c, mem, renewing⟩)
        hn t hnt)
    (fun t ht arises =>
      W.stock_lt cs
        (fun c mem rises => match made t c rises with
          | ⟨f, active, renewing⟩ => none t ht f ⟨active, c, mem, renewing⟩)
        (depletes t arises fun c mem rises => match made t c rises with
          | ⟨f, active, renewing⟩ => none t ht f ⟨active, c, mem, renewing⟩))
    (Amounts.falls_end (M := Amounts.whole) (W.stock cs T + 1) (W.stock cs T)
      (Amounts.whole_within (W.stock cs T)))
    (fun N => match unceasing N with | ⟨t, f, later, arises⟩ => ⟨t, later, f, arises⟩)

/-- Certificate tying `Becoming.Web.Unceasing.activeRenewer_recurs` to `activeRenewer_recurs_at_model`. -/
theorem activeRenewer_recurs_certified :
    @Web.Unceasing.activeRenewer_recurs = @activeRenewer_recurs_at_model := rfl

/-! ## 4. `relational_part` for `Becoming.Pace.rule_until_reading`: `closed_holds_reached` -/

/-- A region closed under `rel` (`«闭» rel region`). -/
def ClosedRegion {X : Type u} (rel : «际» X) (region : X → Prop) : Prop :=
  «闭» rel region

/-- The region holds at the start. -/
def HoldsAt {X : Type u} (region : X → Prop) (start : X) : Prop :=
  region start

/-- The target lies within the start's closure under `rel` (`«所闭» rel start target`). -/
def Reaches {X : Type u} (rel : «际» X) (start target : X) : Prop :=
  «所闭» rel start target

/-- **Closed-region persistence, on the root.** -/
theorem closed_holds_reached {X : Type u} {rel : «际» X} {region : X → Prop} {start target : X}
    (closed : ClosedRegion rel region) (holds : HoldsAt region start)
    (reaches : Reaches rel start target) : region target :=
  «闭含所闭» closed holds reaches

theorem holds_lift_true : HoldsAt (liftOnlyTrue : ULift.{u} Bool → Prop) (ULift.up true) := rfl

theorem reaches_lift_all_true_false :
    Reaches (X := ULift.{u} Bool) allRel (ULift.up true) (ULift.up false) :=
  «缘在所闭» trivial

theorem reaches_lift_refl_punit : Reaches (X := PUnit.{u + 1}) noneRel PUnit.unit PUnit.unit :=
  «所闭之自反» noneRel PUnit.unit

theorem closed_lift_vacuous_nowhere : ClosedRegion (X := PUnit.{u + 1}) noneRel nowhere :=
  fun _ _ h _ => h

theorem closed_lift_vacuous_onlyTrue : ClosedRegion (X := ULift.{u} Bool) noneRel liftOnlyTrue :=
  fun _ _ _ rel => False.elim rel

theorem not_liftOnlyTrue_false : ¬ liftOnlyTrue (ULift.up.{u} false) :=
  fun h => Bool.noConfusion h

theorem not_nowhere_punit : ¬ nowhere (PUnit.unit : PUnit.{u + 1}) :=
  fun h => h

theorem closed_holds_reached.needs_closed :
    ¬ ∀ {X : Type u} {rel : «际» X} {region : X → Prop} {start target : X},
      HoldsAt region start → Reaches rel start target → region target :=
  fun h => not_liftOnlyTrue_false.{u}
    (@h (ULift.{u} Bool) allRel liftOnlyTrue (ULift.up true) (ULift.up false)
      holds_lift_true reaches_lift_all_true_false)

theorem closed_holds_reached.closed_needed :
    ¬ ClosedRegion (X := ULift.{u} Bool) allRel liftOnlyTrue :=
  fun closed => not_liftOnlyTrue_false.{u}
    (closed_holds_reached closed holds_lift_true reaches_lift_all_true_false)

theorem closed_holds_reached.needs_holds :
    ¬ ∀ {X : Type u} {rel : «际» X} {region : X → Prop} {start target : X},
      ClosedRegion rel region → Reaches rel start target → region target :=
  fun h => not_nowhere_punit.{u}
    (@h PUnit.{u + 1} noneRel nowhere PUnit.unit PUnit.unit
      closed_lift_vacuous_nowhere reaches_lift_refl_punit)

theorem closed_holds_reached.holds_needed :
    ¬ HoldsAt (nowhere : PUnit.{u + 1} → Prop) PUnit.unit :=
  fun holds => not_nowhere_punit.{u}
    (closed_holds_reached closed_lift_vacuous_nowhere holds reaches_lift_refl_punit)

theorem closed_holds_reached.needs_reaches :
    ¬ ∀ {X : Type u} {rel : «际» X} {region : X → Prop} {start target : X},
      ClosedRegion rel region → HoldsAt region start → region target :=
  fun h => not_liftOnlyTrue_false.{u}
    (@h (ULift.{u} Bool) noneRel liftOnlyTrue (ULift.up true) (ULift.up false)
      closed_lift_vacuous_onlyTrue holds_lift_true)

theorem closed_holds_reached.reaches_needed :
    ¬ Reaches (X := ULift.{u} Bool) noneRel (ULift.up true) (ULift.up false) :=
  fun reaches => not_liftOnlyTrue_false.{u}
    (closed_holds_reached closed_lift_vacuous_onlyTrue holds_lift_true reaches)

private theorem orbit_step_reaches {X : Type u} (step : X → X) (s : X) :
    ∀ n : Nat, «所闭» (fun a b => b = step a) s (Law.orbit step s n)
  | 0 => «所闭之自反» _ s
  | n + 1 => «所闭之传递» (orbit_step_reaches step s n) («缘在所闭» rfl)

/-- **`Becoming.Pace.rule_until_reading` at its model, its relational part (Tests 1–8).** -/
theorem rule_until_reading_at_model : type_of% @Pace.rule_until_reading := by
  intro S R f h reads r before c t le
  exact closed_holds_reached
    (X := S × R × Nat)
    (rel := fun p q => q = Pace.step f h reads p)
    (region := fun p => p.2.2 ≤ r → p.2.1 = c.2)
    (start := (c.1, c.2, 0))
    (target := (Law.run (Pace.step f h reads) (c.1, c.2, 0)).state t)
    (fun p _ hp hstep => by
      subst hstep
      intro hsucc
      exact Eq.subst (motive := fun b => (Pace.turn f h b (p.1, p.2.1)).2 = c.2)
        (before p.2.2 hsucc).symm (hp (Nat.le_of_succ_le hsucc)))
    (fun _ => rfl)
    (orbit_step_reaches (Pace.step f h reads) (c.1, c.2, 0) t)
    (Eq.subst (motive := fun n => n ≤ r) (Pace.paced_count c t).symm le)

/-- Certificate tying `Becoming.Pace.rule_until_reading` to `rule_until_reading_at_model`. -/
theorem rule_until_reading_certified :
    @Pace.rule_until_reading = @rule_until_reading_at_model := rfl

/-! ## 5. `relational_part` for `Becoming.Learnable.learnable_iff` & `Becoming.LearnableRuns.learnable_iff_tracks` -/

/-- `le` is a transitive order with upper bounds `join`. -/
def DirectedOrder {I : Type} (le : «际» I) (join : I → I → I) : Prop :=
  (∀ a b, le a (join a b) ∧ le b (join a b)) ∧ (∀ a b c, le a b → le b c → le a c)

/-- Points related by `same` have equal observations `obs` at every index, stated with `«则»`. -/
def SameObs {S I : Type} {P : Type v} (same : «际» S) (obs : S → I → P) : Prop :=
  «则» same (fun s s' => ∀ t, obs s t = obs s' t)

/-- Some predictor maps observations from some horizon `K` onward to a `same`-representative's value. -/
def CanonicalFrom {S I : Type} {P : Type v} {V : Type w} (same : «际» S) (obs : S → I → P)
    (valAt : S → I → V) (le : «际» I) : Prop :=
  ∃ pred : P → Option V, ∀ s, ∃ s₀ K, same s₀ s ∧ ∀ t, le K t → pred (obs s t) = some (valAt s₀ t)

/-- **Root form of `Learnable.learnable_iff` (Tests 1–8).** -/
theorem learnable_iff_form {S I : Type} {P : Type v} {V : Type w} {le : «际» I}
    {join : I → I → I} {same : «际» S} {obs : S → I → P} {valAt : S → I → V}
    (directed : DirectedOrder le join) (sameObs : SameObs same obs)
    (canon : CanonicalFrom same obs valAt le) :
    (∃ pred : P → Option V, ∀ s, ∃ T, ∀ t, le T t → pred (obs s t) = some (valAt s t)) ↔
      ∀ s s', same s s' → ∃ T, ∀ t, le T t → valAt s t = valAt s' t :=
  ⟨fun ⟨pred, rests⟩ s s' hSame =>
    match rests s, rests s' with
    | ⟨T, hT⟩, ⟨T', hT'⟩ =>
      ⟨join T T', fun t hle =>
        Option.some.inj
          (((hT t (directed.2 T (join T T') t (directed.1 T T').1 hle)).symm.trans
            (congrArg pred (sameObs s s' hSame t))).trans
            (hT' t (directed.2 T' (join T T') t (directed.1 T T').2 hle)))⟩,
   fun agree =>
     match canon with
     | ⟨pred, hCan⟩ =>
       ⟨pred, fun s =>
         match hCan s with
         | ⟨s₀, K, hSame₀, at_s₀⟩ =>
           match agree s₀ s hSame₀ with
           | ⟨T, agrees⟩ =>
             ⟨join K T, fun t hle =>
               (at_s₀ t (directed.2 K (join K T) t (directed.1 K T).1 hle)).trans
                 (congrArg some (agrees t (directed.2 T (join K T) t (directed.1 K T).2 hle)))⟩⟩⟩

def liftBoolConst : Bool → Bool → ULift.{v} Bool := fun s _ => ULift.up s

def liftUnitOnUnit : Unit → Bool → ULift.{v} Unit := fun _ _ => ULift.up ()

def valTri : Option Bool → Option Bool → ULift.{w} (Option Bool)
  | none, none => ULift.up (some true)
  | none, some true => ULift.up (some false)
  | none, some false => ULift.up (some true)
  | some true, none => ULift.up none
  | some true, some true => ULift.up (some false)
  | some true, some false => ULift.up none
  | some false, none => ULift.up none
  | some false, some true => ULift.up (some true)
  | some false, some false => ULift.up (some true)

def liftUnitOnOpt : Option Bool → Option Bool → ULift.{v} Unit := fun _ _ => ULift.up ()

theorem sameObs_tri : SameObs (allRel : «际» (Option Bool)) liftUnitOnOpt :=
  fun _ _ _ _ => rfl

theorem canon_tri_eq :
    CanonicalFrom (allRel : «际» (Option Bool)) liftUnitOnOpt valTri (Eq : «际» (Option Bool)) :=
  ⟨fun _ => some (ULift.up (some true)),
   fun _ => ⟨none, none, trivial, fun t eq => by subst eq; rfl⟩⟩

theorem agree_tri_eq :
    ∀ s s' : Option Bool, allRel s s' → ∃ T : Option Bool, ∀ t : Option Bool, T = t → valTri s t = valTri s' t
  | none, none, _ => ⟨none, fun _ eq => by subst eq; rfl⟩
  | none, some true, _ => ⟨some true, fun _ eq => by subst eq; rfl⟩
  | none, some false, _ => ⟨some false, fun _ eq => by subst eq; rfl⟩
  | some true, none, _ => ⟨some true, fun _ eq => by subst eq; rfl⟩
  | some true, some true, _ => ⟨none, fun _ eq => by subst eq; rfl⟩
  | some true, some false, _ => ⟨none, fun _ eq => by subst eq; rfl⟩
  | some false, none, _ => ⟨some false, fun _ eq => by subst eq; rfl⟩
  | some false, some true, _ => ⟨none, fun _ eq => by subst eq; rfl⟩
  | some false, some false, _ => ⟨none, fun _ eq => by subst eq; rfl⟩

theorem valTri_neq_none : ∀ t, valTri.{w} none t ≠ ULift.up none
  | none, h => by cases h
  | some true, h => by cases h
  | some false, h => by cases h

theorem valTri_neq_true : ∀ t, valTri.{w} (some true) t ≠ ULift.up (some true)
  | none, h => by cases h
  | some true, h => by cases h
  | some false, h => by cases h

theorem valTri_neq_false : ∀ t, valTri.{w} (some false) t ≠ ULift.up (some false)
  | none, h => by cases h
  | some true, h => by cases h
  | some false, h => by cases h

theorem not_learnable_tri_eq :
    ¬ ((∃ pred : ULift.{v} Unit → Option (ULift.{w} (Option Bool)),
          ∀ s : Option Bool, ∃ T : Option Bool, ∀ t : Option Bool, T = t →
            pred (liftUnitOnOpt s t) = some (valTri s t)) ↔
        ∀ s s' : Option Bool, allRel s s' → ∃ T : Option Bool, ∀ t : Option Bool, T = t →
          valTri s t = valTri s' t) :=
  fun ⟨_, mpr⟩ =>
    match mpr agree_tri_eq with
    | ⟨pred, rests⟩ =>
      match rests none, rests (some true), rests (some false) with
      | ⟨T₀, h₀⟩, ⟨T₁, h₁⟩, ⟨T₂, h₂⟩ =>
        match hp : pred (ULift.up ()) with
        | none => by cases (h₀ T₀ rfl).symm.trans hp
        | some (ULift.up none) =>
          absurd (Option.some.inj ((h₀ T₀ rfl).symm.trans hp)) (valTri_neq_none T₀)
        | some (ULift.up (some true)) =>
          absurd (Option.some.inj ((h₁ T₁ rfl).symm.trans hp)) (valTri_neq_true T₁)
        | some (ULift.up (some false)) =>
          absurd (Option.some.inj ((h₂ T₂ rfl).symm.trans hp)) (valTri_neq_false T₂)

theorem directedOrder_unit_all : DirectedOrder (allRel : «际» Unit) (fun _ _ => ()) :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ => trivial⟩

theorem directedOrder_bool_all : DirectedOrder (allRel : «际» Bool) (fun _ _ => true) :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ _ _ _ => trivial⟩

theorem canon_bool_id :
    CanonicalFrom (allRel : «际» Bool) (fun s (_ : Unit) => ULift.up.{v} s) (fun s _ => ULift.up.{w} s)
      (allRel : «际» Unit) :=
  ⟨fun (ULift.up b) => some (ULift.up b), fun s => ⟨s, (), trivial, fun _ _ => rfl⟩⟩

theorem not_learnable_sameObs_false :
    ¬ ((∃ pred : ULift.{v} Bool → Option (ULift.{w} Bool),
          ∀ s : Bool, ∃ T : Unit, ∀ t : Unit, allRel T t →
            pred (ULift.up s) = some (ULift.up s)) ↔
        ∀ s s' : Bool, allRel s s' → ∃ T : Unit, ∀ t : Unit, allRel T t →
          ULift.up.{w} s = ULift.up.{w} s') :=
  fun ⟨mp, _⟩ =>
    match mp ⟨fun (ULift.up b) => some (ULift.up b), fun _ => ⟨(), fun _ _ => rfl⟩⟩ true false trivial with
    | ⟨(), h⟩ => lift_false_ne_true (h () trivial).symm

theorem sameObs_unit_const : SameObs (allRel : «际» Unit) liftUnitOnUnit :=
  fun _ _ _ _ => rfl

theorem not_learnable_canon_false :
    ¬ ((∃ pred : ULift.{v} Unit → Option (ULift.{w} Bool),
          ∀ s : Unit, ∃ T : Bool, ∀ t : Bool, allRel T t →
            pred (liftUnitOnUnit s t) = some (ULift.up t)) ↔
        ∀ s s' : Unit, allRel s s' → ∃ T : Bool, ∀ t : Bool, allRel T t →
          ULift.up.{w} t = ULift.up.{w} t) :=
  fun ⟨_, mpr⟩ =>
    match mpr (fun _ _ _ => ⟨true, fun _ _ => rfl⟩) with
    | ⟨_pred, rests⟩ => match rests () with
      | ⟨_, h⟩ => lift_false_ne_true (Option.some.inj ((h false trivial).symm.trans (h true trivial)))

theorem learnable_iff_form.needs_directed :
    ¬ ∀ {S I : Type} {P : Type v} {V : Type w} {le : «际» I} {_join : I → I → I}
        {same : «际» S} {obs : S → I → P} {valAt : S → I → V},
      SameObs same obs → CanonicalFrom same obs valAt le →
      ((∃ pred : P → Option V, ∀ s, ∃ T, ∀ t, le T t → pred (obs s t) = some (valAt s t)) ↔
        ∀ s s', same s s' → ∃ T, ∀ t, le T t → valAt s t = valAt s' t) :=
  fun h => not_learnable_tri_eq
    (@h (Option Bool) (Option Bool) (ULift.{v} Unit) (ULift.{w} (Option Bool))
      Eq (fun _ _ => none) allRel liftUnitOnOpt valTri sameObs_tri canon_tri_eq)

theorem learnable_iff_form.directed_needed :
    ¬ DirectedOrder (Eq : «际» (Option Bool)) (fun _ _ => none) :=
  fun directed => not_learnable_tri_eq.{0, 0}
    (learnable_iff_form directed sameObs_tri.{0} canon_tri_eq.{0, 0})

theorem learnable_iff_form.needs_sameObs :
    ¬ ∀ {S I : Type} {P : Type v} {V : Type w} {le : «际» I} {join : I → I → I}
        {same : «际» S} {obs : S → I → P} {valAt : S → I → V},
      DirectedOrder le join → CanonicalFrom same obs valAt le →
      ((∃ pred : P → Option V, ∀ s, ∃ T, ∀ t, le T t → pred (obs s t) = some (valAt s t)) ↔
        ∀ s s', same s s' → ∃ T, ∀ t, le T t → valAt s t = valAt s' t) :=
  fun h => not_learnable_sameObs_false
    (@h Bool Unit (ULift.{v} Bool) (ULift.{w} Bool)
      allRel (fun _ _ => ()) allRel (fun s (_ : Unit) => ULift.up s) (fun s _ => ULift.up s)
      directedOrder_unit_all canon_bool_id)

theorem learnable_iff_form.sameObs_needed :
    ¬ SameObs (allRel : «际» Bool) (fun s (_ : Unit) => ULift.up.{v} s) :=
  fun sameObs => not_learnable_sameObs_false.{v, 0}
    (learnable_iff_form directedOrder_unit_all sameObs canon_bool_id.{v, 0})

theorem learnable_iff_form.needs_canon :
    ¬ ∀ {S I : Type} {P : Type v} {V : Type w} {le : «际» I} {join : I → I → I}
        {same : «际» S} {obs : S → I → P} {valAt : S → I → V},
      DirectedOrder le join → SameObs same obs →
      ((∃ pred : P → Option V, ∀ s, ∃ T, ∀ t, le T t → pred (obs s t) = some (valAt s t)) ↔
        ∀ s s', same s s' → ∃ T, ∀ t, le T t → valAt s t = valAt s' t) :=
  fun h => not_learnable_canon_false
    (@h Unit Bool (ULift.{v} Unit) (ULift.{w} Bool)
      allRel (fun _ _ => true) allRel liftUnitOnUnit (fun _ t => ULift.up t)
      directedOrder_bool_all sameObs_unit_const)

theorem learnable_iff_form.canon_needed :
    ¬ CanonicalFrom (allRel : «际» Unit) liftUnitOnUnit (fun _ t => ULift.up.{w} t) (allRel : «际» Bool) :=
  fun canon => not_learnable_canon_false
    (learnable_iff_form directedOrder_bool_all sameObs_unit_const canon)

/-- **`Becoming.Learnable.learnable_iff` at its model, its relational part (Tests 1–8).** -/
theorem learnable_iff_at_model : type_of% @Learnable.learnable_iff := by
  intro S R V inst next reg val l world
  exact learnable_iff_form
    (le := (· ≤ ·)) (join := Nat.add) (same := Law.SameFuture next reg)
    (obs := fun s t => Learning.prefixOf (Learnable.course next reg s) t)
    (valAt := fun s t => val (Law.orbit next s t))
    ⟨fun a b => ⟨Nat.le_add_right a b, Nat.le_add_left b a⟩, fun _ _ _ => Nat.le_trans⟩
    (fun s s' hSame t => Learnable.prefixes_same hSame t)
    ⟨Learnable.fromLaw next reg val l, fun s =>
      match Identification.firstFit_found
          (p := fun x => Law.name next reg (l.length + l.length - 1) x =
            Learning.prefixOf (Learnable.course next reg s) (l.length + l.length - 1))
          (dec := fun _ => decEq _ _) (world s) rfl with
      | ⟨s₀, found⟩ =>
        ⟨s₀, l.length + l.length - 1,
          (Law.sameFuture_iff_below (fun x _ => world (next x)) (world s₀) (world s)).mpr
            (fun n lt => Identification.prefix_eq_iff.mp
              (Identification.firstFit_sound
                (p := fun x => Law.name next reg (l.length + l.length - 1) x =
                  Learning.prefixOf (Learnable.course next reg s) (l.length + l.length - 1))
                found)
              n lt),
          fun t late =>
            have closed : ∀ x, x ∈ l → next x ∈ l := fun x _ => world (next x)
            have iff_same : ∀ u, l.length + l.length - 1 ≤ u → ∀ x,
                (Law.name next reg u x = Learning.prefixOf (Learnable.course next reg s) u ↔
                  Law.SameFuture next reg x s) := fun _ late' x =>
              ⟨fun named => (Law.sameFuture_iff_below closed (world x) (world s)).mpr fun n lt =>
                  Identification.prefix_eq_iff.mp named n (Nat.lt_of_lt_of_le lt late'),
               fun same => Identification.prefix_eq_iff.mpr fun n _ => same n⟩
            (congrArg (fun k => Learnable.fromLawAt next reg val l k
                (Learning.prefixOf (Learnable.course next reg s) t))
                (Learning.prefix_length _ t)).trans
              (congrArg (Option.map fun x => val (Law.orbit next x t))
                ((Learnable.firstFit_congr fun x _ =>
                  (iff_same t late x).trans (iff_same _ (Nat.le_refl _) x).symm).trans found))⟩⟩

/-- Certificate tying `Becoming.Learnable.learnable_iff` to `learnable_iff_at_model`. -/
theorem learnable_iff_certified :
    @Learnable.learnable_iff = @learnable_iff_at_model := rfl

/-! ### `Becoming.LearnableRuns.learnable_iff_tracks` -/

/-- Every predictor lifted through `obs` satisfies `Fixed`. -/
def ObsFixed {R I : Type} {P : Type v} {V : Type w} (obs : R → I → P)
    (Fixed : (I → R → Option V) → Prop) : Prop :=
  ∀ pred : P → Option V, Fixed (fun k r => pred (obs r k))

/-- Any `Fixed` guess agrees at all times on `alike` runs. -/
def FixedAgrees {R I : Type} {V : Type w} (Fixed : (I → R → Option V) → Prop) (alike : «际» R) : Prop :=
  ∀ g, Fixed g → ∀ r r', alike r r' → ∀ t, g t r = g t r'

/-- **Root form of `LearnableRuns.learnable_iff_tracks` (Tests 1–8).** -/
theorem learnable_iff_tracks_form {R I : Type} {P : Type v} {V : Type w} {le : «际» I}
    {join : I → I → I} {alike : «际» R} {obs : R → I → P} {valAt : R → I → V}
    {Fixed : (I → R → Option V) → Prop}
    (directed : DirectedOrder le join) (obsFixed : ObsFixed obs Fixed)
    (fixedAgrees : FixedAgrees Fixed alike) (canon : CanonicalFrom alike obs valAt le) :
    (∃ pred : P → Option V, ∀ r, ∃ T, ∀ t, le T t → pred (obs r t) = some (valAt r t)) ↔
      ∃ g : I → R → Option V, Fixed g ∧ ∀ r, ∃ n, ∀ k, le n k → g k r = some (valAt r k) :=
  ⟨fun ⟨pred, predicts⟩ => ⟨fun k r => pred (obs r k), obsFixed pred, predicts⟩,
   fun ⟨g, fixed, tracks⟩ =>
     match canon with
     | ⟨pred, hCan⟩ =>
       ⟨pred, fun r =>
         match hCan r with
         | ⟨r₀, K, hAlike, at_r₀⟩ =>
           match tracks r₀, tracks r with
           | ⟨n, at_n⟩, ⟨n', at_n'⟩ =>
             ⟨join K (join n n'), fun t hle =>
               have hKt : le K t := directed.2 K (join K (join n n')) t (directed.1 K (join n n')).1 hle
               have hnn' : le (join n n') t :=
                 directed.2 (join n n') (join K (join n n')) t (directed.1 K (join n n')).2 hle
               have hnt : le n t := directed.2 n (join n n') t (directed.1 n n').1 hnn'
               have hn't : le n' t := directed.2 n' (join n n') t (directed.1 n n').2 hnn'
               have eqVal : some (valAt r₀ t) = some (valAt r t) :=
                 ((at_n t hnt).symm.trans (fixedAgrees g fixed r₀ r hAlike t)).trans (at_n' t hn't)
               (at_r₀ t hKt).trans eqVal⟩⟩⟩

theorem fixedAgrees_tri_false :
    FixedAgrees (fun g : Option Bool → Option Bool → Option (ULift.{w} (Option Bool)) =>
      ∀ t r r', g t r = g t r') (allRel : «际» (Option Bool)) :=
  fun _ h r r' _ t => h t r r'

theorem obsFixed_tri_const :
    ObsFixed (liftUnitOnOpt : Option Bool → Option Bool → ULift.{v} Unit)
      (fun g : Option Bool → Option Bool → Option (ULift.{w} (Option Bool)) =>
        ∀ t r r', g t r = g t r') :=
  fun _ _ _ _ => rfl

theorem not_tracks_tri_eq :
    ¬ ((∃ pred : ULift.{v} Unit → Option (ULift.{w} (Option Bool)),
          ∀ s : Option Bool, ∃ T : Option Bool, ∀ t : Option Bool, T = t →
            pred (liftUnitOnOpt s t) = some (valTri s t)) ↔
        ∃ g : Option Bool → Option Bool → Option (ULift.{w} (Option Bool)),
          (∀ t r r', g t r = g t r') ∧
            ∀ s : Option Bool, ∃ n : Option Bool, ∀ k : Option Bool, n = k → g k s = some (valTri s k)) :=
  fun h =>
    not_learnable_tri_eq.{v, w}
      ⟨fun _ s s' hSame => agree_tri_eq.{w} s s' hSame,
       fun _ => h.mpr
         ⟨fun k _ => match k with
            | none => some (ULift.up none)
            | some true => some (ULift.up (some false))
            | some false => some (ULift.up (some true)),
          fun _ _ _ => rfl,
          fun s => match s with
            | none => ⟨some true, fun k eq => by subst eq; rfl⟩
            | some true => ⟨none, fun k eq => by subst eq; rfl⟩
            | some false => ⟨some false, fun k eq => by subst eq; rfl⟩⟩⟩

theorem not_tracks_obsFixed_false :
    ¬ ((∃ pred : ULift.{v} Unit → Option (ULift.{w} Bool),
          ∀ _r : Unit, ∃ T : Unit, ∀ t : Unit, allRel T t →
            pred (ULift.up ()) = some (ULift.up true)) ↔
        ∃ g : Unit → Unit → Option (ULift.{w} Bool),
          False ∧ ∀ r : Unit, ∃ n : Unit, ∀ k : Unit, allRel n k → g k r = some (ULift.up true)) :=
  fun ⟨mp, _⟩ =>
    match mp ⟨fun _ => some (ULift.up true), fun _ => ⟨(), fun _ _ => rfl⟩⟩ with
    | ⟨_, hf, _⟩ => hf

theorem canon_bool_const_obs :
    CanonicalFrom (allRel : «际» Bool) (fun _ _ => ULift.up.{v} ()) (fun r _ => ULift.up.{w} r)
      (allRel : «际» Unit) :=
  ⟨fun _ => some (ULift.up false), fun _ => ⟨false, (), trivial, fun _ _ => rfl⟩⟩

theorem not_tracks_fixedAgrees_bool :
    ¬ ((∃ pred : ULift.{v} Unit → Option (ULift.{w} Bool),
          ∀ r : Bool, ∃ T : Unit, ∀ t : Unit, allRel T t →
            pred (ULift.up ()) = some (ULift.up r)) ↔
        ∃ g : Unit → Bool → Option (ULift.{w} Bool),
          True ∧ ∀ r : Bool, ∃ n : Unit, ∀ k : Unit, allRel n k → g k r = some (ULift.up r)) :=
  fun ⟨_, mpr⟩ =>
    match mpr ⟨fun _ r => some (ULift.up r), trivial, fun _ => ⟨(), fun _ _ => rfl⟩⟩ with
    | ⟨_pred, rests⟩ => match rests false, rests true with
      | ⟨_, hf⟩, ⟨_, ht⟩ => lift_false_ne_true (Option.some.inj ((hf () trivial).symm.trans (ht () trivial)))

theorem not_tracks_canon_bool :
    ¬ ((∃ pred : ULift.{v} Unit → Option (ULift.{w} Bool),
          ∀ r : Unit, ∃ T : Bool, ∀ t : Bool, allRel T t →
            pred (liftUnitOnUnit r t) = some (ULift.up t)) ↔
        ∃ g : Bool → Unit → Option (ULift.{w} Bool),
          (∀ t r r', g t r = g t r') ∧
            ∀ r : Unit, ∃ n : Bool, ∀ k : Bool, allRel n k → g k r = some (ULift.up k)) :=
  fun ⟨_, mpr⟩ =>
    match mpr ⟨fun k _ => some (ULift.up k), fun _ _ _ => rfl, fun _ => ⟨true, fun _ _ => rfl⟩⟩ with
    | ⟨_pred, rests⟩ => match rests () with
      | ⟨_, h⟩ => lift_false_ne_true (Option.some.inj ((h false trivial).symm.trans (h true trivial)))

theorem learnable_iff_tracks_form.needs_directed :
    ¬ ∀ {R I : Type} {P : Type v} {V : Type w} {le : «际» I} {_join : I → I → I}
        {alike : «际» R} {obs : R → I → P} {valAt : R → I → V}
        {Fixed : (I → R → Option V) → Prop},
      ObsFixed obs Fixed → FixedAgrees Fixed alike → CanonicalFrom alike obs valAt le →
      ((∃ pred : P → Option V, ∀ r, ∃ T, ∀ t, le T t → pred (obs r t) = some (valAt r t)) ↔
        ∃ g : I → R → Option V, Fixed g ∧ ∀ r, ∃ n, ∀ k, le n k → g k r = some (valAt r k)) :=
  fun h => not_tracks_tri_eq
    (@h (Option Bool) (Option Bool) (ULift.{v} Unit) (ULift.{w} (Option Bool))
      Eq (fun _ _ => none) allRel liftUnitOnOpt valTri
      (fun g => ∀ t r r', g t r = g t r')
      obsFixed_tri_const fixedAgrees_tri_false canon_tri_eq)

theorem learnable_iff_tracks_form.directed_needed :
    ¬ DirectedOrder (Eq : «际» (Option Bool)) (fun _ _ => none) :=
  fun directed => not_tracks_tri_eq.{0, 0}
    (learnable_iff_tracks_form directed obsFixed_tri_const.{0, 0} fixedAgrees_tri_false.{0}
      canon_tri_eq.{0, 0})

theorem learnable_iff_tracks_form.needs_obsFixed :
    ¬ ∀ {R I : Type} {P : Type v} {V : Type w} {le : «际» I} {join : I → I → I}
        {alike : «际» R} {obs : R → I → P} {valAt : R → I → V}
        {Fixed : (I → R → Option V) → Prop},
      DirectedOrder le join → FixedAgrees Fixed alike → CanonicalFrom alike obs valAt le →
      ((∃ pred : P → Option V, ∀ r, ∃ T, ∀ t, le T t → pred (obs r t) = some (valAt r t)) ↔
        ∃ g : I → R → Option V, Fixed g ∧ ∀ r, ∃ n, ∀ k, le n k → g k r = some (valAt r k)) :=
  fun h => not_tracks_obsFixed_false
    (@h Unit Unit (ULift.{v} Unit) (ULift.{w} Bool)
      allRel (fun _ _ => ()) allRel (fun _ _ => ULift.up ()) (fun _ _ => ULift.up true)
      (fun _ => False)
      directedOrder_unit_all (fun _ hf => False.elim hf)
      ⟨fun _ => some (ULift.up true), fun _ => ⟨(), (), trivial, fun _ _ => rfl⟩⟩)

theorem learnable_iff_tracks_form.obsFixed_needed :
    ¬ ObsFixed (fun (_ : Unit) (_ : Unit) => ULift.up.{v} ())
      (fun _ : Unit → Unit → Option (ULift.{w} Bool) => False) :=
  fun obsFixed => not_tracks_obsFixed_false
    (learnable_iff_tracks_form (le := allRel) (join := fun _ _ => ()) (alike := allRel)
      (obs := fun (_ : Unit) (_ : Unit) => ULift.up.{v} ())
      (valAt := fun _ _ => ULift.up.{w} true) (Fixed := fun _ => False)
      directedOrder_unit_all obsFixed (fun _ hf => False.elim hf)
      ⟨fun _ => some (ULift.up true), fun _ => ⟨(), (), trivial, fun _ _ => rfl⟩⟩)

theorem learnable_iff_tracks_form.needs_fixedAgrees :
    ¬ ∀ {R I : Type} {P : Type v} {V : Type w} {le : «际» I} {join : I → I → I}
        {alike : «际» R} {obs : R → I → P} {valAt : R → I → V}
        {Fixed : (I → R → Option V) → Prop},
      DirectedOrder le join → ObsFixed obs Fixed → CanonicalFrom alike obs valAt le →
      ((∃ pred : P → Option V, ∀ r, ∃ T, ∀ t, le T t → pred (obs r t) = some (valAt r t)) ↔
        ∃ g : I → R → Option V, Fixed g ∧ ∀ r, ∃ n, ∀ k, le n k → g k r = some (valAt r k)) :=
  fun h => not_tracks_fixedAgrees_bool
    (@h Bool Unit (ULift.{v} Unit) (ULift.{w} Bool)
      allRel (fun _ _ => ()) allRel (fun _ _ => ULift.up ()) (fun r _ => ULift.up r)
      (fun _ => True)
      directedOrder_unit_all (fun _ => trivial) canon_bool_const_obs)

theorem learnable_iff_tracks_form.fixedAgrees_needed :
    ¬ FixedAgrees (fun _ : Unit → Bool → Option (ULift.{w} Bool) => True) (allRel : «际» Bool) :=
  fun fixedAgrees => not_tracks_fixedAgrees_bool.{0, w}
    (learnable_iff_tracks_form (le := allRel) (join := fun _ _ => ()) (alike := allRel)
      (obs := fun (_ : Bool) (_ : Unit) => ULift.up.{0} ())
      (valAt := fun r _ => ULift.up.{w} r) (Fixed := fun _ => True)
      directedOrder_unit_all (fun _ => trivial) fixedAgrees canon_bool_const_obs.{0, w})

theorem learnable_iff_tracks_form.needs_canon :
    ¬ ∀ {R I : Type} {P : Type v} {V : Type w} {le : «际» I} {join : I → I → I}
        {alike : «际» R} {obs : R → I → P} {valAt : R → I → V}
        {Fixed : (I → R → Option V) → Prop},
      DirectedOrder le join → ObsFixed obs Fixed → FixedAgrees Fixed alike →
      ((∃ pred : P → Option V, ∀ r, ∃ T, ∀ t, le T t → pred (obs r t) = some (valAt r t)) ↔
        ∃ g : I → R → Option V, Fixed g ∧ ∀ r, ∃ n, ∀ k, le n k → g k r = some (valAt r k)) :=
  fun h => not_tracks_canon_bool
    (@h Unit Bool (ULift.{v} Unit) (ULift.{w} Bool)
      allRel (fun _ _ => true) allRel liftUnitOnUnit (fun _ t => ULift.up t)
      (fun g => ∀ t r r', g t r = g t r')
      directedOrder_bool_all (fun _ _ _ _ => rfl) (fun _ h r r' _ t => h t r r'))

theorem learnable_iff_tracks_form.canon_needed :
    ¬ CanonicalFrom (allRel : «际» Unit) liftUnitOnUnit (fun _ t => ULift.up.{w} t)
      (allRel : «际» Bool) :=
  fun canon => not_tracks_canon_bool
    (learnable_iff_tracks_form directedOrder_bool_all (fun _ _ _ _ => rfl)
      (fun _ h r r' _ t => h t r r') canon)

/-- **`Becoming.LearnableRuns.learnable_iff_tracks` at its model, its relational part (Tests 1–8).** -/
theorem learnable_iff_tracks_at_model : type_of% @LearnableRuns.learnable_iff_tracks := by
  intro S R V inst next reg val l world
  exact learnable_iff_tracks_form
    (le := (· ≤ ·)) (join := Nat.add)
    (alike := fun r r' => Alike (Law.frameBy next reg) (Law.frameBy next reg) (r.state 0) (r'.state 0))
    (obs := fun r t => Learning.prefixOf (LearnableRuns.course reg r) t)
    (valAt := fun r t => val (r.state t))
    (Fixed := LearnableRuns.FixedThrough reg)
    ⟨fun a b => ⟨Nat.le_add_right a b, Nat.le_add_left b a⟩, fun _ _ _ => Nat.le_trans⟩
    (fun pred => LearnableRuns.guess_fixedThrough reg pred)
    (fun g fixed r r' alike t => fixed t r r' fun m _ => LearnableRuns.course_same alike m)
    ⟨Learnable.fromLaw next reg val l, fun r =>
      match Identification.firstFit_found
          (p := fun x => Law.name next reg (l.length + l.length - 1) x =
            Learning.prefixOf (Learnable.course next reg (r.state 0)) (l.length + l.length - 1))
          (dec := fun _ => decEq _ _) (world (r.state 0)) rfl with
      | ⟨s₀, found⟩ =>
        have same₀ : Law.SameFuture next reg s₀ (r.state 0) :=
          (Law.sameFuture_iff_below (fun x _ => world (next x)) (world s₀) (world (r.state 0))).mpr
            (fun n lt => Identification.prefix_eq_iff.mp
              (Identification.firstFit_sound
                (p := fun x => Law.name next reg (l.length + l.length - 1) x =
                  Learning.prefixOf (Learnable.course next reg (r.state 0)) (l.length + l.length - 1))
                found)
              n lt)
        ⟨Law.run next s₀, l.length + l.length - 1,
          Law.alike_iff_sameFuture.mpr same₀,
          fun t late =>
            have closed : ∀ x, x ∈ l → next x ∈ l := fun x _ => world (next x)
            have iff_same : ∀ u, l.length + l.length - 1 ≤ u → ∀ x,
                (Law.name next reg u x = Learning.prefixOf (Learnable.course next reg (r.state 0)) u ↔
                  Law.SameFuture next reg x (r.state 0)) := fun _ late' x =>
              ⟨fun named => (Law.sameFuture_iff_below closed (world x) (world (r.state 0))).mpr fun n lt =>
                  Identification.prefix_eq_iff.mp named n (Nat.lt_of_lt_of_le lt late'),
               fun same => Identification.prefix_eq_iff.mpr fun n _ => same n⟩
            have obs_eq : Learning.prefixOf (LearnableRuns.course reg r) t =
                Learning.prefixOf (Learnable.course next reg (r.state 0)) t :=
              Learning.prefix_congr fun m _ => congrArg reg (Branching.law_run_state r m)
            (congrArg (Learnable.fromLaw next reg val l) obs_eq).trans
              ((congrArg (fun k => Learnable.fromLawAt next reg val l k
                  (Learning.prefixOf (Learnable.course next reg (r.state 0)) t))
                  (Learning.prefix_length _ t)).trans
                ((congrArg (Option.map fun x => val (Law.orbit next x t))
                  ((Learnable.firstFit_congr fun x _ =>
                    (iff_same t late x).trans (iff_same _ (Nat.le_refl _) x).symm).trans found)).trans
                  (congrArg some (congrArg val (Branching.law_run_state (Law.run next s₀) t).symm))))⟩⟩

/-- Certificate tying `Becoming.LearnableRuns.learnable_iff_tracks` to `learnable_iff_tracks_at_model`. -/
theorem learnable_iff_tracks_certified :
    @LearnableRuns.learnable_iff_tracks = @learnable_iff_tracks_at_model := rfl

/-! ## 6. `relational_part` for `Becoming.RegimeMargin.Adjusted.comes_to_rest` -/

/-- Some step `N` satisfies `bound` and its orbit state is a fixed point under `next` (`«闭»`). -/
def ReachesFixed {I X : Type} (next : X → X) (orbit : I → X) (bound : I → Prop) : Prop :=
  ∃ N, bound N ∧ «闭» (fun a b => b = next a) (fun y => y = orbit N)

/-- Every fixed point under `next` (`«闭»` singleton) satisfies `rest`. -/
def FixedIsRest {X : Type} (next : X → X) (rest : X → Prop) : Prop :=
  ∀ q, «闭» (fun a b => b = next a) (fun y => y = q) → rest q

/-- Any orbit state fixed under `next` (`«闭»` singleton) stays still along `shift` and `stepI`. -/
def StillFromFixed {I X : Type} (next : X → X) (orbit : I → X) (stepI : I → I)
    (shift : I → I → I) : Prop :=
  ∀ N, «闭» (fun a b => b = next a) (fun y => y = orbit N) →
    ∀ k, orbit (stepI (shift N k)) = orbit (shift N k)

/-- **Root form of `RegimeMargin.Adjusted.comes_to_rest` (Tests 1–8).** -/
theorem comes_to_rest_form {I X : Type} {next : X → X} {orbit : I → X} {stepI : I → I}
    {shift : I → I → I} {bound : I → Prop} {rest : X → Prop}
    (reaches : ReachesFixed next orbit bound) (fixedRest : FixedIsRest next rest)
    (stillFixed : StillFromFixed next orbit stepI shift) :
    ∃ N, bound N ∧ (∀ k, orbit (stepI (shift N k)) = orbit (shift N k)) ∧ rest (orbit N) :=
  match reaches with
  | ⟨N, hBound, hFixed⟩ => ⟨N, hBound, stillFixed N hFixed, fixedRest (orbit N) hFixed⟩

theorem reachesFixed_unit : ReachesFixed (id : Unit → Unit) id everywhere :=
  ⟨(), trivial, fun _ _ h _ => h⟩

theorem fixedIsRest_unit : FixedIsRest (id : Unit → Unit) everywhere :=
  fun _ _ => trivial

theorem stillFromFixed_unit :
    StillFromFixed (id : Unit → Unit) id id (fun _ _ => ()) :=
  fun _ _ _ => rfl

theorem not_comes_to_rest_nowhere_bound :
    ¬ ∃ N : Unit, nowhere N ∧ (∀ _ : Unit, () = ()) ∧ everywhere () :=
  fun ⟨_, h, _, _⟩ => h

theorem not_comes_to_rest_nowhere_rest :
    ¬ ∃ N : Unit, everywhere N ∧ (∀ _ : Unit, () = ()) ∧ nowhere () :=
  fun ⟨_, _, _, h⟩ => h

theorem comes_to_rest_form.needs_reaches :
    ¬ ∀ {I X : Type} {next : X → X} {orbit : I → X} {stepI : I → I} {shift : I → I → I}
        {bound : I → Prop} {rest : X → Prop},
      FixedIsRest next rest → StillFromFixed next orbit stepI shift →
      ∃ N, bound N ∧ (∀ k, orbit (stepI (shift N k)) = orbit (shift N k)) ∧ rest (orbit N) :=
  fun h =>
    not_comes_to_rest_nowhere_bound
      (@h Unit Unit id id id (fun _ _ => ()) nowhere everywhere
        fixedIsRest_unit stillFromFixed_unit)

theorem comes_to_rest_form.reaches_needed :
    ¬ ReachesFixed (id : Unit → Unit) id nowhere :=
  fun reaches =>
    not_comes_to_rest_nowhere_bound
      (comes_to_rest_form reaches fixedIsRest_unit stillFromFixed_unit)

theorem comes_to_rest_form.needs_fixedRest :
    ¬ ∀ {I X : Type} {next : X → X} {orbit : I → X} {stepI : I → I} {shift : I → I → I}
        {bound : I → Prop} {rest : X → Prop},
      ReachesFixed next orbit bound → StillFromFixed next orbit stepI shift →
      ∃ N, bound N ∧ (∀ k, orbit (stepI (shift N k)) = orbit (shift N k)) ∧ rest (orbit N) :=
  fun h =>
    not_comes_to_rest_nowhere_rest
      (@h Unit Unit id id id (fun _ _ => ()) everywhere nowhere
        reachesFixed_unit stillFromFixed_unit)

theorem comes_to_rest_form.fixedRest_needed :
    ¬ FixedIsRest (id : Unit → Unit) nowhere :=
  fun fixedRest =>
    not_comes_to_rest_nowhere_rest
      (comes_to_rest_form reachesFixed_unit fixedRest stillFromFixed_unit)

theorem comes_to_rest_form.needs_stillFixed :
    ¬ ∀ {I X : Type} {next : X → X} {orbit : I → X} {stepI : I → I} {shift : I → I → I}
        {bound : I → Prop} {rest : X → Prop},
      ReachesFixed next orbit bound → FixedIsRest next rest →
      ∃ N, bound N ∧ (∀ k, orbit (stepI (shift N k)) = orbit (shift N k)) ∧ rest (orbit N) :=
  fun h =>
    match @h Bool Bool id id not (fun _ k => k) everywhere everywhere
        ⟨true, trivial, fun _ _ ha hb => hb.trans ha⟩ (fun _ _ => trivial) with
    | ⟨_, _, hStill, _⟩ => Bool.noConfusion (hStill true)

theorem comes_to_rest_form.stillFixed_needed :
    ¬ StillFromFixed (id : Bool → Bool) id not (fun _ k => k) :=
  fun stillFixed =>
    match comes_to_rest_form (I := Bool) (X := Bool) (next := id) (orbit := id) (stepI := not)
        (shift := fun _ k => k) (bound := everywhere) (rest := everywhere)
        ⟨true, trivial, fun _ _ ha hb => hb.trans ha⟩ (fun _ _ => trivial) stillFixed with
    | ⟨_, _, hStill, _⟩ => Bool.noConfusion (hStill true)

/-- **`Becoming.RegimeMargin.Adjusted.comes_to_rest` at its model, its relational part (Tests 1–8).** -/
theorem comes_to_rest_at_model : type_of% @RegimeMargin.Adjusted.comes_to_rest := by
  intro A g H hi x r rises restsAt band high given
  exact comes_to_rest_form
    (next := RegimeMargin.Adjusted.step A H)
    (orbit := (Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state)
    (stepI := Nat.succ) (shift := Nat.add)
    (bound := fun N => N ≤ hi + hi + hi + 3)
    (rest := RegimeMargin.Adjusted.AtRest A g H)
    (match RegimeMargin.Adjusted.comes_to_rest rises restsAt band high given with
     | ⟨N, le, still, _⟩ => ⟨N, le, fun _ _ h stepEq =>
       Eq.subst (motive := fun y => y = (Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N)
         stepEq.symm
         (Eq.subst (motive := fun p => RegimeMargin.Adjusted.step A H p =
             (Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N)
           h.symm (still 0))⟩)
    (fun q closed => (RegimeMargin.Adjusted.fixed_iff restsAt).mp (closed q _ rfl rfl))
    (fun N closed k => by
      have fixed : RegimeMargin.Adjusted.step A H
          ((Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N) =
          (Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N :=
        closed _ _ rfl rfl
      have stays : Law.orbit (RegimeMargin.Adjusted.step A H)
          ((Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N) k =
          (Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N :=
        (congrArg (Law.orbit (RegimeMargin.Adjusted.step A H)
            ((Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N)) (Nat.one_mul k)).symm.trans
          (Law.orbit_mul (next := RegimeMargin.Adjusted.step A H)
            (s := (Law.run (RegimeMargin.Adjusted.step A H) (x, r)).state N) (p := 1) fixed k)
      show RegimeMargin.Adjusted.step A H (Law.orbit (RegimeMargin.Adjusted.step A H) (x, r) (N + k)) =
        Law.orbit (RegimeMargin.Adjusted.step A H) (x, r) (N + k)
      rw [Law.orbit_add _ (x, r) N k]
      exact (congrArg (RegimeMargin.Adjusted.step A H) stays).trans (fixed.trans stays.symm))

/-- Certificate tying `Becoming.RegimeMargin.Adjusted.comes_to_rest` to `comes_to_rest_at_model`. -/
theorem comes_to_rest_certified :
    @RegimeMargin.Adjusted.comes_to_rest = @comes_to_rest_at_model := rfl

/-! ## 7. `relational_part` for `Becoming.RegimeMargin.Adjusted.falls_iff_below` -/

/-- `P` is closed downward under `le` within `inBand` (`«闭»` along the restricted converse of `le`). -/
def ClosedDownIn {I : Type} (inBand : I → Prop) (le : «际» I) (P : I → Prop) : Prop :=
  «闭» (fun b a => inBand b ∧ le a b) P

/-- `P` agrees with `d` throughout `inBand`. -/
def ExactInBand {I : Type} (inBand : I → Prop) (P d : I → Prop) : Prop :=
  ∀ a, inBand a → (P a ↔ d a)

/-- `x` lies in `inBand`; below `t` under `lt`, `d` holds; otherwise `t` is in `inBand`, `le`-below
`x`, and `d` fails at `t`. -/
def InBandCut {I : Type} (inBand : I → Prop) (le lt : «际» I) (d : I → Prop) (x t : I) : Prop :=
  inBand x ∧ (lt x t → d x) ∧ (lt x t ∨ (inBand t ∧ le t x ∧ ¬ d t))

/-- **Root form of `RegimeMargin.Adjusted.falls_iff_below` (Tests 1–8).** -/
theorem falls_iff_below_form {I : Type} {inBand : I → Prop} {le lt : «际» I} {P d : I → Prop}
    {x t : I} (closed : ClosedDownIn inBand le P) (exact : ExactInBand inBand P d)
    (cut : InBandCut inBand le lt d x t) :
    P x ↔ lt x t :=
  ⟨fun hPx => match cut.2.2 with
    | .inl hlt => hlt
    | .inr ⟨htBand, hle, hnd⟩ => False.elim (hnd ((exact t htBand).mp (closed x t hPx ⟨cut.1, hle⟩))),
   fun hlt => (exact x cut.1).mpr (cut.2.1 hlt)⟩

theorem closedDownIn_unit_everywhere :
    ClosedDownIn (everywhere : Unit → Prop) allRel everywhere :=
  fun _ _ _ _ => trivial

theorem exactInBand_bool_onlyTrue : ExactInBand everywhere onlyTrue onlyTrue :=
  fun _ _ => ⟨fun h => h, fun h => h⟩

theorem cut_bool_onlyTrue :
    InBandCut everywhere (allRel : «际» Bool) noneRel onlyTrue true false :=
  ⟨trivial, fun hf => False.elim hf, .inr ⟨trivial, trivial, fun eq => Bool.noConfusion eq⟩⟩

theorem not_onlyTrue_true_iff_none : ¬ (onlyTrue true ↔ (noneRel : «际» Bool) true false) :=
  fun ⟨mp, _⟩ => mp rfl

theorem not_everywhere_unit_iff_none : ¬ (everywhere () ↔ (noneRel : «际» Unit) () ()) :=
  fun ⟨mp, _⟩ => mp trivial

theorem not_nowhere_unit_iff_all : ¬ (nowhere () ↔ (allRel : «际» Unit) () ()) :=
  fun ⟨_, mpr⟩ => mpr trivial

theorem falls_iff_below_form.needs_closed :
    ¬ ∀ {I : Type} {inBand : I → Prop} {le lt : «际» I} {P d : I → Prop} {x t : I},
      ExactInBand inBand P d → InBandCut inBand le lt d x t → (P x ↔ lt x t) :=
  fun h => not_onlyTrue_true_iff_none
    (@h Bool everywhere allRel noneRel onlyTrue onlyTrue true false
      exactInBand_bool_onlyTrue cut_bool_onlyTrue)

theorem falls_iff_below_form.closed_needed :
    ¬ ClosedDownIn everywhere (allRel : «际» Bool) onlyTrue :=
  fun closed => not_onlyTrue_true_iff_none
    (falls_iff_below_form closed exactInBand_bool_onlyTrue cut_bool_onlyTrue)

theorem falls_iff_below_form.needs_exact :
    ¬ ∀ {I : Type} {inBand : I → Prop} {le lt : «际» I} {P d : I → Prop} {x t : I},
      ClosedDownIn inBand le P → InBandCut inBand le lt d x t → (P x ↔ lt x t) :=
  fun h => not_everywhere_unit_iff_none
    (@h Unit everywhere allRel noneRel everywhere nowhere () () closedDownIn_unit_everywhere
      ⟨trivial, fun hf => False.elim hf, .inr ⟨trivial, trivial, fun hn => hn⟩⟩)

theorem falls_iff_below_form.exact_needed :
    ¬ ExactInBand (everywhere : Unit → Prop) everywhere nowhere :=
  fun exact => not_everywhere_unit_iff_none
    (falls_iff_below_form closedDownIn_unit_everywhere exact
      ⟨trivial, fun hf => False.elim hf, .inr ⟨trivial, trivial, fun hn => hn⟩⟩)

theorem falls_iff_below_form.needs_cut :
    ¬ ∀ {I : Type} {inBand : I → Prop} {le lt : «际» I} {P d : I → Prop} {x t : I},
      ClosedDownIn inBand le P → ExactInBand inBand P d → (P x ↔ lt x t) :=
  fun h => not_nowhere_unit_iff_all
    (@h Unit everywhere allRel allRel nowhere nowhere () () (fun _ _ h _ => h)
      (fun _ _ => ⟨fun h => h, fun h => h⟩))

theorem falls_iff_below_form.cut_needed :
    ¬ InBandCut everywhere (allRel : «际» Unit) allRel nowhere () () :=
  fun cut => not_nowhere_unit_iff_all
    (falls_iff_below_form (fun _ _ h _ => h) (fun _ _ => ⟨fun h => h, fun h => h⟩) cut)

/-- **`Becoming.RegimeMargin.Adjusted.falls_iff_below` at its model, its relational part (Tests 1–8).** -/
theorem falls_iff_below_at_model : type_of% @RegimeMargin.Adjusted.falls_iff_below := by
  intro A H hi x r rises band high given
  exact falls_iff_below_form
    (inBand := fun a => a ≤ hi)
    (le := (· ≤ ·)) (lt := (· < ·))
    (P := fun a => RegimeMargin.Adjusted.RestsBelow A H (a, r))
    (d := fun a => RegimeMargin.Adjusted.falling A H hi r a = true)
    (x := x) (t := RegimeMargin.Adjusted.threshold A H hi r)
    (fun b a hPb ⟨hbi, hle⟩ =>
      RegimeMargin.Adjusted.falls_of_below (p := (a, r)) (q := (b, r))
        rises band ⟨hle, Nat.le_refl r⟩ hbi given hPb)
    (fun a ha => RegimeMargin.Adjusted.rests_iff_falling rises band ha given)
    ⟨high,
     fun hlt => RegimeMargin.leading_true (RegimeMargin.Adjusted.falling A H hi r) (hi + 1) x hlt,
     match Nat.lt_or_ge x (RegimeMargin.Adjusted.threshold A H hi r) with
     | .inl hlt => .inl hlt
     | .inr hge =>
       have t_lt : RegimeMargin.Adjusted.threshold A H hi r < hi + 1 :=
         Nat.lt_of_le_of_lt hge (Nat.lt_succ_of_le high)
       .inr ⟨Nat.le_of_lt_succ t_lt, hge, fun ht =>
         Bool.noConfusion
           ((RegimeMargin.leading_false (RegimeMargin.Adjusted.falling A H hi r) (hi + 1) t_lt).symm.trans ht)⟩⟩

/-- Certificate tying `Becoming.RegimeMargin.Adjusted.falls_iff_below` to `falls_iff_below_at_model`. -/
theorem falls_iff_below_certified :
    @RegimeMargin.Adjusted.falls_iff_below = @falls_iff_below_at_model := rfl

/-! ## 8. `relational_part` for `Becoming.RegimeMargin.Coupled.threshold_falls` -/

/-- `Q` implies `P` everywhere, stated with `«则»`. -/
def AntiMonotone {I : Type} (Q P : I → Prop) : Prop :=
  «则» (fun a _ => Q a) (fun a _ => P a)

/-- When `tP < tQ`, `Q` holds at `tP`. -/
def BelowThreshold {I : Type} (lt : «际» I) (Q : I → Prop) (tP tQ : I) : Prop :=
  lt tP tQ → Q tP

/-- When `tP < tQ`, `P` fails at `tP`. -/
def NotAtThreshold {I : Type} (lt : «际» I) (P : I → Prop) (tP tQ : I) : Prop :=
  lt tP tQ → ¬ P tP

/-- Either `tP < tQ` or `tQ ≤ tP`. -/
def OrderSplit {I : Type} (le lt : «际» I) (tP tQ : I) : Prop :=
  lt tP tQ ∨ le tQ tP

/-- **Root form of `RegimeMargin.Coupled.threshold_falls` (Tests 1–8).** -/
theorem threshold_falls_form {I : Type} {le lt : «际» I} {P Q : I → Prop} {tP tQ : I}
    (anti : AntiMonotone Q P) (belowQ : BelowThreshold lt Q tP tQ)
    (notP : NotAtThreshold lt P tP tQ) (split : OrderSplit le lt tP tQ) :
    le tQ tP :=
  match split with
  | .inl hlt => False.elim (notP hlt (anti tP tP (belowQ hlt)))
  | .inr hle => hle

theorem antiMonotone_unit_everywhere : AntiMonotone (everywhere : Unit → Prop) everywhere :=
  fun _ _ h => h

theorem antiMonotone_unit_nowhere : AntiMonotone (nowhere : Unit → Prop) nowhere :=
  fun _ _ h => h

theorem not_noneRel_unit : ¬ (noneRel : «际» Unit) () () := fun h => h

theorem threshold_falls_form.needs_anti :
    ¬ ∀ {I : Type} {le lt : «际» I} {P Q : I → Prop} {tP tQ : I},
      BelowThreshold lt Q tP tQ → NotAtThreshold lt P tP tQ → OrderSplit le lt tP tQ →
      le tQ tP :=
  fun h => not_noneRel_unit
    (@h Unit noneRel allRel nowhere everywhere () ()
      (fun _ => trivial) (fun _ hp => hp) (.inl trivial))

theorem threshold_falls_form.anti_needed :
    ¬ AntiMonotone (everywhere : Unit → Prop) nowhere :=
  fun anti => not_noneRel_unit
    (threshold_falls_form (le := noneRel) (lt := allRel) (tP := ()) (tQ := ())
      anti (fun _ => trivial) (fun _ hp => hp) (.inl trivial))

theorem threshold_falls_form.needs_belowQ :
    ¬ ∀ {I : Type} {le lt : «际» I} {P Q : I → Prop} {tP tQ : I},
      AntiMonotone Q P → NotAtThreshold lt P tP tQ → OrderSplit le lt tP tQ →
      le tQ tP :=
  fun h => not_noneRel_unit
    (@h Unit noneRel allRel nowhere nowhere () ()
      antiMonotone_unit_nowhere (fun _ hp => hp) (.inl trivial))

theorem threshold_falls_form.belowQ_needed :
    ¬ BelowThreshold (allRel : «际» Unit) nowhere () () :=
  fun belowQ => not_noneRel_unit
    (threshold_falls_form (le := noneRel) (lt := allRel) (P := nowhere) (Q := nowhere)
      antiMonotone_unit_nowhere belowQ (fun _ hp => hp) (.inl trivial))

theorem threshold_falls_form.needs_notP :
    ¬ ∀ {I : Type} {le lt : «际» I} {P Q : I → Prop} {tP tQ : I},
      AntiMonotone Q P → BelowThreshold lt Q tP tQ → OrderSplit le lt tP tQ →
      le tQ tP :=
  fun h => not_noneRel_unit
    (@h Unit noneRel allRel everywhere everywhere () ()
      antiMonotone_unit_everywhere (fun _ => trivial) (.inl trivial))

theorem threshold_falls_form.notP_needed :
    ¬ NotAtThreshold (allRel : «际» Unit) everywhere () () :=
  fun notP => not_noneRel_unit
    (threshold_falls_form (le := noneRel) (lt := allRel) (P := everywhere) (Q := everywhere)
      antiMonotone_unit_everywhere (fun _ => trivial) notP (.inl trivial))

theorem threshold_falls_form.needs_split :
    ¬ ∀ {I : Type} {le lt : «际» I} {P Q : I → Prop} {tP tQ : I},
      AntiMonotone Q P → BelowThreshold lt Q tP tQ → NotAtThreshold lt P tP tQ →
      le tQ tP :=
  fun h => not_noneRel_unit
    (@h Unit noneRel noneRel nowhere nowhere () ()
      antiMonotone_unit_nowhere (fun hf => False.elim hf) (fun hf => False.elim hf))

theorem threshold_falls_form.split_needed :
    ¬ OrderSplit (noneRel : «际» Unit) noneRel () () :=
  fun split => not_noneRel_unit
    (threshold_falls_form (P := nowhere) (Q := nowhere)
      antiMonotone_unit_nowhere (fun hf => False.elim hf) (fun hf => False.elim hf) split)

/-- **`Becoming.RegimeMargin.Coupled.threshold_falls` at its model, its relational part (Tests 1–8).** -/
theorem threshold_falls_at_model : type_of% @RegimeMargin.Coupled.threshold_falls := by
  intro g₁ g₂ H₁ H₂ hi y y' rises₁ rises₂ band le high'
  exact threshold_falls_form
    (le := (· ≤ ·)) (lt := (· < ·))
    (P := fun a => RegimeMargin.Coupled.Ends RegimeMargin.Drawn.whole g₁ g₂ H₁ H₂ Prod.fst (a, y))
    (Q := fun a => RegimeMargin.Coupled.Ends RegimeMargin.Drawn.whole g₁ g₂ H₁ H₂ Prod.fst (a, y'))
    (tP := RegimeMargin.Coupled.threshold g₁ g₂ H₁ H₂ hi y)
    (tQ := RegimeMargin.Coupled.threshold g₁ g₂ H₁ H₂ hi y')
    (fun a _ ends =>
      RegimeMargin.Coupled.ends_of_below (D := RegimeMargin.Drawn.whole) (part := Prod.fst)
        rises₁ rises₂ (fun _ _ b => b.1) (p := (a, y)) (q := (a, y')) ⟨Nat.le_refl a, le⟩ ends)
    (fun hlt =>
      have high_tP : RegimeMargin.Coupled.threshold g₁ g₂ H₁ H₂ hi y ≤ hi :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt
          (RegimeMargin.leading_le (RegimeMargin.Coupled.ending g₁ g₂ H₁ H₂ hi y') (hi + 1)))
      ((RegimeMargin.Coupled.ends_iff rises₁ rises₂ band high_tP high').trans
        ⟨decide_eq_true, of_decide_eq_true⟩).mpr
        (RegimeMargin.leading_true (RegimeMargin.Coupled.ending g₁ g₂ H₁ H₂ hi y') (hi + 1) _ hlt))
    (fun hlt =>
      have high_tP : RegimeMargin.Coupled.threshold g₁ g₂ H₁ H₂ hi y ≤ hi :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt
          (RegimeMargin.leading_le (RegimeMargin.Coupled.ending g₁ g₂ H₁ H₂ hi y') (hi + 1)))
      have high_y : y ≤ hi := Nat.le_trans le high'
      fun ends =>
        Bool.noConfusion
          ((RegimeMargin.leading_false (RegimeMargin.Coupled.ending g₁ g₂ H₁ H₂ hi y) (hi + 1)
            (Nat.lt_succ_of_le high_tP)).symm.trans
            (((RegimeMargin.Coupled.ends_iff rises₁ rises₂ band high_tP high_y).trans
              ⟨decide_eq_true, of_decide_eq_true⟩).mp ends)))
    (Nat.lt_or_ge (RegimeMargin.Coupled.threshold g₁ g₂ H₁ H₂ hi y)
      (RegimeMargin.Coupled.threshold g₁ g₂ H₁ H₂ hi y'))

/-- Certificate tying `Becoming.RegimeMargin.Coupled.threshold_falls` to `threshold_falls_at_model`. -/
theorem threshold_falls_certified :
    @RegimeMargin.Coupled.threshold_falls = @threshold_falls_at_model := rfl

/-! ## 9. `relational_part` for `Becoming.RegimeMargin.Drawn.run_shape` -/

/-- The run's state at `stepI n` lies in `within`. -/
def WithinNext {I X : Type} (within : X → Prop) (state : I → X) (stepI : I → I) (n : I) : Prop :=
  within (state (stepI n))

/-- Every `stepI` transition along `state` is a step of `stepRel`. -/
def StepAlong {I X : Type} (stepRel : «际» X) (state : I → X) (stepI : I → I) : Prop :=
  ∀ k, stepRel (state k) (state (stepI k))

/-- From `within`, a `stepRel`-step neither rising nor falling in `below` climbs or sinks. -/
def SplitStep {X : Type} (within : X → Prop) (stepRel below climbs sinks : «际» X) : Prop :=
  ∀ x y, within x → stepRel x y → ¬ below x y → ¬ below y x → climbs x y ∨ sinks x y

/-- Climbing excludes sinking on the next step. -/
def ClimbsExclusive {X : Type} (stepRel climbs sinks : «际» X) : Prop :=
  ∀ x y z, stepRel x y → stepRel y z → climbs x y → ¬ sinks y z

/-- Sinking excludes climbing on the next step. -/
def SinksExclusive {X : Type} (stepRel climbs sinks : «际» X) : Prop :=
  ∀ x y z, stepRel x y → stepRel y z → sinks x y → ¬ climbs y z

/-- `stepRel` preserves `below`. -/
def StepMono {X : Type} (stepRel below : «际» X) : Prop :=
  ∀ x y x' y', stepRel x x' → stepRel y y' → below x y → below x' y'

/-- Every shifted index `shift n k` lies in `n`'s closure under `stepI` (`«所闭»`). -/
def ReachesShift {I : Type} (stepI : I → I) (shift : I → I → I) (n : I) : Prop :=
  ∀ k, «所闭» (fun i j => j = stepI i) n (shift n k)

/-- **Root form of `RegimeMargin.Drawn.run_shape` (Tests 1–8).** -/
theorem run_shape_form {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
    {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I}
    (hWithin : WithinNext within state stepI n) (hStep : StepAlong stepRel state stepI)
    (hSplit : SplitStep within stepRel below climbs sinks)
    (hClimbEx : ClimbsExclusive stepRel climbs sinks)
    (hSinkEx : SinksExclusive stepRel climbs sinks) (hMono : StepMono stepRel below)
    (hShift : ReachesShift stepI shift n) :
    (¬ below (state (stepI n)) (state (stepI (stepI n))) →
      ¬ below (state (stepI (stepI n))) (state (stepI n)) →
      climbs (state (stepI n)) (state (stepI (stepI n))) ∨
      sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
    (climbs (state n) (state (stepI n)) →
      ¬ below (state (stepI n)) (state (stepI (stepI n))) →
      ¬ below (state (stepI (stepI n))) (state (stepI n)) →
      climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
    (sinks (state n) (state (stepI n)) →
      ¬ below (state (stepI n)) (state (stepI (stepI n))) →
      ¬ below (state (stepI (stepI n))) (state (stepI n)) →
      sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
    (below (state n) (state (stepI n)) →
      ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
    (below (state (stepI n)) (state n) →
      ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  ⟨hSplit _ _ hWithin (hStep (stepI n)),
   fun hClimb nUp nDown =>
     (hSplit _ _ hWithin (hStep (stepI n)) nUp nDown).elim id fun hSink =>
       False.elim (hClimbEx _ _ _ (hStep n) (hStep (stepI n)) hClimb hSink),
   fun hSink nUp nDown =>
     (hSplit _ _ hWithin (hStep (stepI n)) nUp nDown).elim
       (fun hClimb => False.elim (hSinkEx _ _ _ (hStep n) (hStep (stepI n)) hSink hClimb)) id,
   fun hUp k =>
     «闭含所闭» (R := fun i j => j = stepI i) (P := fun i => below (state i) (state (stepI i)))
       (fun i _ hi eq => Eq.subst (motive := fun m => below (state m) (state (stepI m))) eq.symm
         (hMono _ _ _ _ (hStep i) (hStep (stepI i)) hi))
       hUp (hShift k),
   fun hDown k =>
     «闭含所闭» (R := fun i j => j = stepI i) (P := fun i => below (state (stepI i)) (state i))
       (fun i _ hi eq => Eq.subst (motive := fun m => below (state (stepI m)) (state m)) eq.symm
         (hMono _ _ _ _ (hStep (stepI i)) (hStep i) hi))
       hDown (hShift k)⟩

theorem splitStep_false :
    ¬ ((¬ (noneRel : «际» Unit) () () → ¬ (noneRel : «际» Unit) () () →
          (noneRel : «际» Unit) () () ∨ (noneRel : «际» Unit) () ()) ∧
       ((noneRel : «际» Unit) () () → ¬ (noneRel : «际» Unit) () () →
          ¬ (noneRel : «际» Unit) () () → (noneRel : «际» Unit) () ()) ∧
       ((noneRel : «际» Unit) () () → ¬ (noneRel : «际» Unit) () () →
          ¬ (noneRel : «际» Unit) () () → (noneRel : «际» Unit) () ()) ∧
       ((noneRel : «际» Unit) () () → ∀ _ : Unit, (noneRel : «际» Unit) () ()) ∧
       ((noneRel : «际» Unit) () () → ∀ _ : Unit, (noneRel : «际» Unit) () ())) :=
  fun ⟨h1, _⟩ => match h1 (fun f => f) (fun f => f) with
    | .inl f => f
    | .inr f => f

theorem climbEx_false :
    ¬ ((True → True → True ∨ True) ∧
       (True → True → True → False) ∧
       (True → True → True → True) ∧
       (False → ∀ _ : Unit, False) ∧
       (False → ∀ _ : Unit, False)) :=
  fun ⟨_, h2, _⟩ => h2 trivial trivial trivial

theorem sinkEx_false :
    ¬ ((True → True → True ∨ True) ∧
       (True → True → True → True) ∧
       (True → True → True → False) ∧
       (False → ∀ _ : Unit, False) ∧
       (False → ∀ _ : Unit, False)) :=
  fun ⟨_, _, h3, _⟩ => h3 trivial trivial trivial

theorem not_run_shape_bool_mono_fail' :
    ¬ ((¬ ((some (not true) : Option Bool) = some true) → ¬ ((some (not (not true)) : Option Bool) = some true) →
          True ∨ False) ∧
       (True → ¬ ((some (not true) : Option Bool) = some true) → ¬ ((some (not (not true)) : Option Bool) = some true) →
          True) ∧
       (False → ¬ ((some (not true) : Option Bool) = some true) → ¬ ((some (not (not true)) : Option Bool) = some true) →
          False) ∧
       ((some true : Option Bool) = some true → ∀ _ : Bool, (some false : Option Bool) = some true) ∧
       ((some (not true) : Option Bool) = some true → ∀ _ : Bool, (some (not false) : Option Bool) = some true)) :=
  fun ⟨_, _, _, h4, _⟩ => nomatch (h4 rfl true)

theorem not_run_shape_bool_shift_fail' :
    ¬ ((¬ (true = true) → ¬ (true = true) → True ∨ False) ∧
       (True → ¬ (true = true) → ¬ (true = true) → True) ∧
       (False → ¬ (true = true) → ¬ (true = true) → False) ∧
       (true = true → ∀ _ : Bool, false = true) ∧
       (true = true → ∀ _ : Bool, false = true)) :=
  fun ⟨_, _, _, h4, _⟩ => Bool.noConfusion (h4 rfl true)

theorem run_shape_form.needs_within :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      StepAlong stepRel state stepI → SplitStep within stepRel below climbs sinks →
      ClimbsExclusive stepRel climbs sinks → SinksExclusive stepRel climbs sinks →
      StepMono stepRel below → ReachesShift stepI shift n →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => splitStep_false
    (@h Unit Unit nowhere allRel noneRel noneRel noneRel (fun _ => ()) id (fun _ _ => ()) ()
      (fun _ => trivial) (fun _ _ hw _ _ _ => False.elim hw)
      (fun _ _ _ _ _ _ f => f) (fun _ _ _ _ _ _ f => f)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ ()))

theorem run_shape_form.within_needed :
    ¬ WithinNext (nowhere : Unit → Prop) (fun _ : Unit => ()) id () :=
  fun hw => splitStep_false
    (run_shape_form (I := Unit) (X := Unit) (within := nowhere) (stepRel := allRel)
      (below := noneRel) (climbs := noneRel) (sinks := noneRel)
      (state := fun _ => ()) (stepI := id) (shift := fun _ _ => ()) (n := ())
      hw (fun _ => trivial) (fun _ _ h _ _ _ => False.elim h)
      (fun _ _ _ _ _ _ f => f) (fun _ _ _ _ _ _ f => f)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ ()))

theorem run_shape_form.needs_step :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      WithinNext within state stepI n → SplitStep within stepRel below climbs sinks →
      ClimbsExclusive stepRel climbs sinks → SinksExclusive stepRel climbs sinks →
      StepMono stepRel below → ReachesShift stepI shift n →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => splitStep_false
    (@h Unit Unit everywhere noneRel noneRel noneRel noneRel (fun _ => ()) id (fun _ _ => ()) ()
      trivial (fun _ _ _ hr _ _ => False.elim hr)
      (fun _ _ _ _ _ _ f => f) (fun _ _ _ _ _ _ f => f)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ ()))

theorem run_shape_form.step_needed :
    ¬ StepAlong (noneRel : «际» Unit) (fun _ : Unit => ()) id :=
  fun hs => splitStep_false
    (run_shape_form (I := Unit) (X := Unit) (within := everywhere) (stepRel := noneRel)
      (below := noneRel) (climbs := noneRel) (sinks := noneRel)
      (state := fun _ => ()) (stepI := id) (shift := fun _ _ => ()) (n := ())
      trivial hs (fun _ _ _ hr _ _ => False.elim hr)
      (fun _ _ _ _ _ _ f => f) (fun _ _ _ _ _ _ f => f)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ ()))

theorem run_shape_form.needs_split :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      WithinNext within state stepI n → StepAlong stepRel state stepI →
      ClimbsExclusive stepRel climbs sinks → SinksExclusive stepRel climbs sinks →
      StepMono stepRel below → ReachesShift stepI shift n →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => splitStep_false
    (@h Unit Unit everywhere allRel noneRel noneRel noneRel (fun _ => ()) id (fun _ _ => ()) ()
      trivial (fun _ => trivial) (fun _ _ _ _ _ _ f => f) (fun _ _ _ _ _ _ f => f)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ ()))

theorem run_shape_form.split_needed :
    ¬ SplitStep (everywhere : Unit → Prop) allRel noneRel noneRel noneRel :=
  fun hsp => splitStep_false
    (run_shape_form (I := Unit) (X := Unit) (within := everywhere) (stepRel := allRel)
      (below := noneRel) (climbs := noneRel) (sinks := noneRel)
      (state := fun _ => ()) (stepI := id) (shift := fun _ _ => ()) (n := ())
      trivial (fun _ => trivial) hsp (fun _ _ _ _ _ _ f => f) (fun _ _ _ _ _ _ f => f)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ ()))

def optStepRel (a b : Option Bool) : Prop :=
  Option.casesOn a
    (Option.casesOn b False (fun bb => Bool.casesOn bb False True))
    (fun _ => Option.casesOn b False (fun bb => Bool.casesOn bb True False))

def optClimb : «际» (Option Bool) := fun a b => a = none ∧ b = some true
def optSink : «际» (Option Bool) := fun a b => a = some true ∧ b = some false
def optWithin : Option Bool → Prop := fun a => a = some true

theorem not_optClimb_false :
    ¬ ((¬ (noneRel : «际» (Option Bool)) (some true) (some false) →
          ¬ (noneRel : «际» (Option Bool)) (some false) (some true) →
          optClimb (some true) (some false) ∨ optSink (some true) (some false)) ∧
       (optClimb none (some true) →
          ¬ (noneRel : «际» (Option Bool)) (some true) (some false) →
          ¬ (noneRel : «际» (Option Bool)) (some false) (some true) →
          optClimb (some true) (some false)) ∧
       (optSink none (some true) →
          ¬ (noneRel : «际» (Option Bool)) (some true) (some false) →
          ¬ (noneRel : «际» (Option Bool)) (some false) (some true) →
          optSink (some true) (some false)) ∧
       ((noneRel : «际» (Option Bool)) none (some true) →
          ∀ _ : Option Bool, (noneRel : «际» (Option Bool)) none (some true)) ∧
       ((noneRel : «际» (Option Bool)) (some true) none →
          ∀ _ : Option Bool, (noneRel : «际» (Option Bool)) (some true) none)) :=
  fun ⟨_, h2, _⟩ => nomatch (h2 ⟨rfl, rfl⟩ (fun f => f) (fun f => f)).1

theorem not_optSink_false :
    ¬ ((¬ (noneRel : «际» (Option Bool)) (some true) (some false) →
          ¬ (noneRel : «际» (Option Bool)) (some false) (some true) →
          optSink (some true) (some false) ∨ optClimb (some true) (some false)) ∧
       (optSink none (some true) →
          ¬ (noneRel : «际» (Option Bool)) (some true) (some false) →
          ¬ (noneRel : «际» (Option Bool)) (some false) (some true) →
          optSink (some true) (some false)) ∧
       (optClimb none (some true) →
          ¬ (noneRel : «际» (Option Bool)) (some true) (some false) →
          ¬ (noneRel : «际» (Option Bool)) (some false) (some true) →
          optClimb (some true) (some false)) ∧
       ((noneRel : «际» (Option Bool)) none (some true) →
          ∀ _ : Option Bool, (noneRel : «际» (Option Bool)) none (some true)) ∧
       ((noneRel : «际» (Option Bool)) (some true) none →
          ∀ _ : Option Bool, (noneRel : «际» (Option Bool)) (some true) none)) :=
  fun ⟨_, _, h3, _⟩ => nomatch (h3 ⟨rfl, rfl⟩ (fun f => f) (fun f => f)).1

theorem optStepAlong : StepAlong optStepRel id optStep :=
  fun k => match k with
    | none => trivial
    | some true => trivial
    | some false => trivial

theorem optSplitStep : SplitStep optWithin optStepRel noneRel optClimb optSink :=
  fun x y hx hr _ _ => match x with
    | none => nomatch hx
    | some false => nomatch hx
    | some true => match y with
      | none => False.elim hr
      | some true => False.elim hr
      | some false => .inr ⟨rfl, rfl⟩

theorem optSplitStep_swap : SplitStep optWithin optStepRel noneRel optSink optClimb :=
  fun x y hx hr _ _ => match x with
    | none => nomatch hx
    | some false => nomatch hx
    | some true => match y with
      | none => False.elim hr
      | some true => False.elim hr
      | some false => .inl ⟨rfl, rfl⟩

theorem optSinksEx : SinksExclusive optStepRel optClimb optSink :=
  fun _ _ _ _ _ ⟨_, hy⟩ ⟨hc, _⟩ => nomatch (hy.symm.trans hc)

theorem optClimbsEx_swap : ClimbsExclusive optStepRel optSink optClimb :=
  fun _ _ _ _ _ ⟨_, hy⟩ ⟨hc, _⟩ => nomatch (hy.symm.trans hc)

theorem run_shape_form.needs_climbEx :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      WithinNext within state stepI n → StepAlong stepRel state stepI →
      SplitStep within stepRel below climbs sinks → SinksExclusive stepRel climbs sinks →
      StepMono stepRel below → ReachesShift stepI shift n →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => not_optClimb_false
    (@h (Option Bool) (Option Bool) optWithin optStepRel noneRel optClimb optSink id optStep
      (fun a _ => a) none rfl optStepAlong optSplitStep optSinksEx
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ none))

theorem run_shape_form.climbEx_needed :
    ¬ ClimbsExclusive optStepRel optClimb optSink :=
  fun hce => not_optClimb_false
    (run_shape_form (I := Option Bool) (X := Option Bool) (within := optWithin)
      (stepRel := optStepRel) (below := noneRel) (climbs := optClimb) (sinks := optSink)
      (state := id) (stepI := optStep) (shift := fun a _ => a) (n := none)
      rfl optStepAlong optSplitStep hce optSinksEx
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ none))

theorem run_shape_form.needs_sinkEx :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      WithinNext within state stepI n → StepAlong stepRel state stepI →
      SplitStep within stepRel below climbs sinks → ClimbsExclusive stepRel climbs sinks →
      StepMono stepRel below → ReachesShift stepI shift n →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => not_optSink_false
    (@h (Option Bool) (Option Bool) optWithin optStepRel noneRel optSink optClimb id optStep
      (fun a _ => a) none rfl optStepAlong optSplitStep_swap optClimbsEx_swap
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ none))

theorem run_shape_form.sinkEx_needed :
    ¬ SinksExclusive optStepRel optSink optClimb :=
  fun hse => not_optSink_false
    (run_shape_form (I := Option Bool) (X := Option Bool) (within := optWithin)
      (stepRel := optStepRel) (below := noneRel) (climbs := optSink) (sinks := optClimb)
      (state := id) (stepI := optStep) (shift := fun a _ => a) (n := none)
      rfl optStepAlong optSplitStep_swap optClimbsEx_swap hse
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ => «所闭之自反» _ none))

theorem run_shape_form.needs_mono :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      WithinNext within state stepI n → StepAlong stepRel state stepI →
      SplitStep within stepRel below climbs sinks → ClimbsExclusive stepRel climbs sinks →
      SinksExclusive stepRel climbs sinks → ReachesShift stepI shift n →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => not_run_shape_bool_mono_fail'
    (@h Bool (Option Bool) everywhere allRel (fun x _ => x = some true) allRel noneRel
      (fun b => some b) not (fun _ _ => false) true
      trivial (fun _ => trivial) (fun _ _ _ _ _ _ => .inl trivial)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ _ _ _ _ f _ => False.elim f) (fun _ => «缘在所闭» rfl))

theorem run_shape_form.mono_needed :
    ¬ StepMono (allRel : «际» (Option Bool)) (fun x _ => x = some true) :=
  fun hm => not_run_shape_bool_mono_fail'
    (run_shape_form (I := Bool) (X := Option Bool) (within := everywhere) (stepRel := allRel)
      (below := fun x _ => x = some true) (climbs := allRel) (sinks := noneRel)
      (state := fun b => some b) (stepI := not) (shift := fun _ _ => false) (n := true)
      trivial (fun _ => trivial) (fun _ _ _ _ _ _ => .inl trivial)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ _ _ _ _ f _ => False.elim f) hm
      (fun _ => «缘在所闭» rfl))

theorem run_shape_form.needs_shift :
    ¬ ∀ {I X : Type} {within : X → Prop} {stepRel below climbs sinks : «际» X}
        {state : I → X} {stepI : I → I} {shift : I → I → I} {n : I},
      WithinNext within state stepI n → StepAlong stepRel state stepI →
      SplitStep within stepRel below climbs sinks → ClimbsExclusive stepRel climbs sinks →
      SinksExclusive stepRel climbs sinks → StepMono stepRel below →
      (¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n))) ∨
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (climbs (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        climbs (state (stepI n)) (state (stepI (stepI n)))) ∧
      (sinks (state n) (state (stepI n)) →
        ¬ below (state (stepI n)) (state (stepI (stepI n))) →
        ¬ below (state (stepI (stepI n))) (state (stepI n)) →
        sinks (state (stepI n)) (state (stepI (stepI n)))) ∧
      (below (state n) (state (stepI n)) →
        ∀ k, below (state (shift n k)) (state (stepI (shift n k)))) ∧
      (below (state (stepI n)) (state n) →
        ∀ k, below (state (stepI (shift n k))) (state (shift n k))) :=
  fun h => not_run_shape_bool_shift_fail'
    (@h Bool Bool everywhere Eq (fun x _ => x = true) allRel noneRel
      id id (fun _ _ => false) true
      trivial (fun _ => rfl) (fun _ _ _ _ _ _ => .inl trivial)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ _ _ _ _ f _ => False.elim f)
      (fun _ _ _ _ eq _ h1 => Eq.subst (motive := fun z => z = true) eq h1))

theorem run_shape_form.shift_needed :
    ¬ ReachesShift (id : Bool → Bool) (fun _ _ => false) true :=
  fun hsh => not_run_shape_bool_shift_fail'
    (run_shape_form (I := Bool) (X := Bool) (within := everywhere) (stepRel := Eq)
      (below := fun x _ => x = true) (climbs := allRel) (sinks := noneRel)
      (state := id) (stepI := id) (shift := fun _ _ => false) (n := true)
      trivial (fun _ => rfl) (fun _ _ _ _ _ _ => .inl trivial)
      (fun _ _ _ _ _ _ f => False.elim f) (fun _ _ _ _ _ f _ => False.elim f)
      (fun _ _ _ _ eq _ h1 => Eq.subst (motive := fun z => z = true) eq h1) hsh)

/-- **`Becoming.RegimeMargin.Drawn.run_shape` at its model, its relational part (Tests 1–8).** -/
theorem run_shape_at_model : type_of% @RegimeMargin.Drawn.run_shape := by
  intro V D A rises H s n
  exact run_shape_form
    (within := fun p : V × V => D.le p.2 p.1)
    (stepRel := fun p q : V × V => q = D.step A H p)
    (below := D.Below) (climbs := D.Climbs H) (sinks := D.Sinks H)
    (state := (Law.run (D.step A H) s).state) (stepI := Nat.succ) (shift := Nat.add) (n := n)
    (RegimeMargin.Drawn.given_le_level A H (Law.orbit (D.step A H) s n))
    (fun _ => rfl)
    (fun _ _ hw stepEq nUp nDown => by
      subst stepEq
      exact RegimeMargin.Drawn.climbs_or_sinks hw nUp nDown)
    (fun _ _ _ h1 h2 hClimb hSink => by
      subst h1; subst h2
      exact absurd
        (D.le_trans ((D.total _ H).elim (fun h => absurd h hClimb.2.2.2.2) id) hSink.2.2.1)
        hSink.2.2.2.2)
    (fun _ _ _ h1 h2 hSink hClimb => by
      subst h1; subst h2
      exact absurd
        (D.le_trans hClimb.2.2.1 ((D.total _ H).elim id (fun h => absurd h hSink.2.2.2.2)))
        hClimb.2.2.2.2)
    (fun _ _ _ _ h1 h2 hBelow => by
      subst h1; subst h2
      exact RegimeMargin.Drawn.step_mono rises H hBelow)
    (fun k => Nat.rec («所闭之自反» _ n)
      (fun _ ih => «所闭之传递» ih («缘在所闭» rfl)) k)

/-- Certificate tying `Becoming.RegimeMargin.Drawn.run_shape` to `run_shape_at_model`. -/
theorem run_shape_certified :
    @RegimeMargin.Drawn.run_shape = @run_shape_at_model := rfl

/-! ## 10. `relational_part` for `Becoming.act_courses_unselected`: `act_courses_unselected_form` -/

/-- Target `g` lies in `f`'s closure under `rel` (`«所闭»`). -/
def WithinRel {F : Type} (rel : «际» F) (f g : F) : Prop :=
  «所闭» rel f g

/-- `l` and `l'` agree under `alike` at every formation in `f`'s `rel`-closure (`«所闭»`). -/
def AlikeOnClosure {F H : Type} (rel : «际» F) (f : F) (alike : F → H → H → Prop)
    (l l' : H) : Prop :=
  ∀ h, «所闭» rel f h → alike h l l'

/-- `select` selects `l` and `l'` alike whenever `alike g l l'` holds. -/
def SelectsAlike {F H : Type} (alike : F → H → H → Prop) (g : F) (l l' : H)
    (select : H → Prop) : Prop :=
  alike g l l' → (select l ↔ select l')

/-- **Root form of `Becoming.act_courses_unselected` (Tests 1–8).** -/
theorem act_courses_unselected_form {F H : Type} {rel : «际» F} {f g : F}
    {alike : F → H → H → Prop} {l l' : H} {select : H → Prop}
    (within : WithinRel rel f g) (onClosure : AlikeOnClosure rel f alike l l')
    (selects : SelectsAlike alike g l l' select) :
    select l ↔ select l' :=
  selects (onClosure g within)

theorem not_true_iff_false : ¬ (onlyTrue true ↔ onlyTrue false) :=
  fun ⟨mp, _⟩ => Bool.noConfusion (mp rfl)

theorem act_courses_unselected_form.needs_within :
    ¬ ∀ {F H : Type} {rel : «际» F} {f g : F} {alike : F → H → H → Prop} {l l' : H}
        {select : H → Prop},
      AlikeOnClosure rel f alike l l' → SelectsAlike alike g l l' select →
      (select l ↔ select l') :=
  fun h => not_true_iff_false
    (@h Bool Bool noneRel true false (fun x _ _ => x = true) true false onlyTrue
      (fun _ hw => hw (fun b => b = true) (fun _ _ _ rel => False.elim rel) rfl)
      (fun hf => False.elim (Bool.noConfusion hf)))

theorem act_courses_unselected_form.within_needed :
    ¬ WithinRel (noneRel : «际» Bool) true false :=
  fun hw => not_true_iff_false
    (act_courses_unselected_form (alike := fun x (_ _ : Bool) => x = true) (l := true) (l' := false)
      (select := onlyTrue) hw
      (fun _ h => h (fun b => b = true) (fun _ _ _ rel => False.elim rel) rfl)
      (fun hf => False.elim (Bool.noConfusion hf)))

theorem act_courses_unselected_form.needs_onClosure :
    ¬ ∀ {F H : Type} {rel : «际» F} {f g : F} {alike : F → H → H → Prop} {l l' : H}
        {select : H → Prop},
      WithinRel rel f g → SelectsAlike alike g l l' select →
      (select l ↔ select l') :=
  fun h => not_true_iff_false
    (@h Unit Bool noneRel () () (fun _ _ _ => False) true false onlyTrue
      («所闭之自反» noneRel ()) (fun hf => False.elim hf))

theorem act_courses_unselected_form.onClosure_needed :
    ¬ AlikeOnClosure (noneRel : «际» Unit) () (fun _ (_ _ : Bool) => False) true false :=
  fun ho => not_true_iff_false
    (act_courses_unselected_form (rel := noneRel) (f := ()) (g := ())
      (alike := fun _ (_ _ : Bool) => False) (l := true) (l' := false) (select := onlyTrue)
      («所闭之自反» noneRel ()) ho (fun hf => False.elim hf))

theorem act_courses_unselected_form.needs_selects :
    ¬ ∀ {F H : Type} {rel : «际» F} {f g : F} {alike : F → H → H → Prop} {l l' : H}
        {select : H → Prop},
      WithinRel rel f g → AlikeOnClosure rel f alike l l' →
      (select l ↔ select l') :=
  fun h => not_true_iff_false
    (@h Unit Bool noneRel () () (fun _ _ _ => True) true false onlyTrue
      («所闭之自反» noneRel ()) (fun _ _ => trivial))

theorem act_courses_unselected_form.selects_needed :
    ¬ SelectsAlike (fun _ (_ _ : Bool) => True) () true false onlyTrue :=
  fun hs => not_true_iff_false
    (act_courses_unselected_form (rel := noneRel) (f := ()) (g := ())
      (alike := fun _ (_ _ : Bool) => True) (l := true) (l' := false) (select := onlyTrue)
      («所闭之自反» noneRel ()) (fun _ _ => trivial) hs)

/-- **`Becoming.act_courses_unselected` at its model, its relational part (Tests 1–8).** -/
theorem act_courses_unselected_at_model : type_of% @act_courses_unselected := by
  intro F C law W obs part f select act act' present start na naAct naAct' through actThrough
    feasible feasible' agree g within t selects
  exact act_courses_unselected_form
    (rel := ((law.withAct part act).course present start).CoupledFromEither W
      ((law.withAct part act').course present start) obs)
    (f := f) (g := g)
    (alike := fun h l l' => W.AlikeThroughUpTo obs h l l' t)
    (l := (law.withAct part act).levels present start)
    (l' := (law.withAct part act').levels present start)
    (select := select)
    within
    (fun h within_h s _ =>
      Flow.alike_within_coupling
        (L := (law.withAct part act).course present start)
        (L' := (law.withAct part act').course present start)
        (W := W.withLevel ((law.withAct part act).levels present start))
        (W' := W.withLevel ((law.withAct part act').levels present start))
        (fun t' _ c _ _ =>
          ((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct) W).mpr
            feasible).on [c] t')
        (fun t' _ c _ _ =>
          ((ExchangeLaw.course_balances_iff (ExchangeLaw.withAct_nonanticipating na naAct') W).mpr
            feasible').on [c] t')
        (fun _ => rfl)
        (fun _ _ _ _ => rfl)
        (fun h' _ t' alike g' c' within' couples =>
          match q : part h' with
          | false =>
            (ExchangeLaw.Through.responds
              (W := W.withLevel ((law.withAct part act).levels present start))
              (W' := W.withLevel ((law.withAct part act').levels present start))
              through (ExchangeLaw.withAct_follows present start)
              (ExchangeLaw.withAct_follows present start)) h' q t' alike c'
          | true =>
            have same := actThrough h' (congrArg Bool.not q) t' _ _ alike c'
            have both := agree t' h' ((law.withAct part act').levels present start) c' q
              ⟨g', within', couples⟩
            ⟨(ExchangeLaw.withAct_take_of_part q t' _ c').trans (same.1.trans
                (both.1.trans (ExchangeLaw.withAct_take_of_part q t' _ c').symm)),
             (ExchangeLaw.withAct_give_of_part q t' _ c').trans (same.2.trans
                (both.2.trans (ExchangeLaw.withAct_give_of_part q t' _ c').symm))⟩)
        s h within_h)
    (fun hAlike => selects _ _ hAlike)

/-- Certificate tying `Becoming.act_courses_unselected` to `act_courses_unselected_at_model`. -/
theorem act_courses_unselected_certified :
    @act_courses_unselected = @act_courses_unselected_at_model := rfl

end Connected

end RootForms

end Becoming
