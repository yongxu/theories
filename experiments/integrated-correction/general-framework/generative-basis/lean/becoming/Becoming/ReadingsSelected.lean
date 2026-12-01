import Becoming.StepsAhead
import Becoming.ReadingsSpread
import Becoming.SelectionHorizon
import Becoming.Kernel.Modal

/-!
# When a follower of enforced verdicts outgrows a competitor

A carried reading gives a verdict at each situation and an act for each verdict. The two kinds
visit one course of situations. Their counts multiply exactly by the offspring numbers of their
respective acts at the situation visited. Both readings and enactments are fixed along descent.
Reading: this models selection among inherited evaluations.

* **Comparing two readings.** Both kinds start present and the competitor leaves positive offspring
  per parent at every step. One carrier already follows `F` on the course. Both carriers use the
  same injective enactment. Offspring number enforces `F` through it, meaning every other act leaves
  strictly fewer offspring at each visited situation. A strict numerical advantage is then exactly a
  verdict departure by the competitor (`ahead_iff_departs`, through `ahead_iff_does_otherwise`).
  If the competitor's multiplier is bounded at departures, the follower outgrows it by every
  factor exactly when the competitor departs at arbitrarily late steps (`follower_outgrows_iff_departures_recur`).
  If the follower's multiplier is bounded there, and a schedule marks exactly the departures, the
  competitor keeps a share exactly when the number of marked steps is bounded
  (`departing_keepsShare_iff_departures_bounded`). The act versions assume the first act leaves most.
  For a competitor tracking a separately supplied reference `T`, the marks are precisely steps
  at which `T` and `F` differ. The quantified recurrence concerns step indices.
* **What count agreement identifies.** With decidable equality of acts, two readings agree in count
  for every offspring function, course, common start and time exactly when they act alike at every
  situation (`counted_alike_iff`, by unfolding the model and testing one step). For Boolean acts
  and verdicts on an inhabited situation type, enactments may vary between readings. No certificate
  closed under agreement in every such count experiment is sound and complete for `Tracks T` (`no_count_certificate_of_tracking`, by
  `Kernel.Modal.agree_refutes_closed_cert`). By application, a constant offspring function counts distinct acts alike from a common start.
* **Witnesses.** `ThreeVerdicts.middle_outgrows_last` compares the two lower verdicts in a
  one-situation course with three offspring numbers. The middle outgrows the last by every factor
  while departing from the enforced verdict at every step. In `OppositeAhead.opposite_outgrows_tracker`
  the outgrown kind tracks its reference everywhere. For the two `Inverted` witnesses, take the
  constant course on `Unit`, both starts one, Boolean acts and `K := 2`. Under `favouring` the
  direct tracker and an inverted reading under inverting enactment have equal counts while their
  verdicts always differ. Under one constant enactment the same holds for a tracker and its
  opposite. These applications isolate shared enactment and injectivity respectively. In
  `MetOnce.departing_keeps_half` the competitor departs only initially. After the first reproduction
  it has half the tracker's count. By arithmetic this is one third of their combined count.
* **Paced selection and cohorts.** On `RuleCapture`'s paced course, let carriers be present at
  `s`, weakly favoured thereafter, with bounded other offspring per parent at strict steps
  thereafter. They outgrow the others exactly when strict steps occur arbitrarily late
  (`paced_outgrows_iff_ahead_without_end`). Outgrowth forces arbitrarily late strict steps on
  every such course even without the three premises (`paced_ahead_without_end_of_outgrows`).
  In generations the kind count equals `counts` given no departures, no entries and equality
  of each in-kind parent's offspring number with that of the act at its situation (`kind_eq_counts`).
  The region wrappers `carrying_step_at_least` and `carrying_step_at_most` apply the two kind bounds
  of `StepsAhead`. The first uses no departures and one lower bound for all in-kind parents, the
  second no entries and one upper bound. `StepsAhead.kinds_outgrow_of_ahead_without_end` calls the
  underlying kind bounds.

With positive starts and positive multipliers an outgrown kind remains present at every finite
step. Offspring number is a function of situation and act. A situation can encode shares. Different
offspring numbers at the same situation and act would violate this exact model. The comparison is
pairwise and allows other kinds in a cohort.

Reading: for an application with `F := T`, calibration concerns whether offspring number enforces
that reference, implementation concerns the common injective enactment, and recognition concerns
which departures the course actually visits. Recurrence is one side of the equivalence.
Reading: interpreting a real course this way requires evidence. The formal comparison draws no
normative conclusion. The World witnesses of a reading spreading while its line draws down a
required condition are `ReadingsSpread.Commons.overdrawn_spreads_then_ends` and
`SelectionHorizon.selected_draw_ends`. The comparison here is joined to cohorts by `kind_eq_counts`.
Reading: its agreement test resembles `Web.selects_alike_iff` and `Training.trained_alike_iff`;
a formal bridge to a World course remains open.

This module has no axiom.
-/

namespace Becoming

namespace ReadingsSelected

open StepsAhead

variable {X V A : Type}

/-! ## A carried evaluation and its count -/

/-- A carried evaluation: the verdict it gives at each situation, and the act each verdict gives. -/
structure Carried (X V A : Type) where
  reads : X → V
  enacts : V → A

/-- What a carrier does at a situation: the act its verdict there gives. -/
def Carried.does (c : Carried X V A) (x : X) : A := c.enacts (c.reads x)

/-- The reading tracks a reference: it gives the reference's verdict at every situation. The
reference `T` is supplied; nothing here says it ought to be tracked. -/
def Tracks (T : X → V) (c : Carried X V A) : Prop := ∀ x, c.reads x = T x

/-- The count of a kind of carriers along a course of situations met, readings inherited exactly:
each parent leaves `leaves x a` offspring where it does `a` at the situation `x` met. -/
def counts (leaves : X → A → Nat) (course : Nat → X) (c : Carried X V A) (start : Nat) : Nat → Nat
  | 0 => start
  | t + 1 => counts leaves course c start t * leaves (course t) (c.does (course t))

/-- What the carried evaluation does leaves most along the course: at each situation met, every act
other than its own leaves strictly fewer offspring. A premise on `leaves`. -/
def LeavesMost (leaves : X → A → Nat) (course : Nat → X) (c : Carried X V A) : Prop :=
  ∀ t a, a ≠ c.does (course t) → leaves (course t) a < leaves (course t) (c.does (course t))

/-- Offspring number enforces the verdicts `F` along a course through an enactment `e`: at each
situation met, every act other than the one `F`'s verdict gives leaves strictly fewer offspring.
The enforced verdicts and any reference to be tracked are supplied separately. -/
def Enforces (leaves : X → A → Nat) (e : V → A) (F : X → V) (course : Nat → X) : Prop :=
  ∀ t a, a ≠ e (F (course t)) → leaves (course t) a < leaves (course t) (e (F (course t)))

/-- A kind's count multiplies at each step by the offspring its act leaves at the situation met.
By definition. -/
theorem counts_multiplies (leaves : X → A → Nat) (course : Nat → X) (c : Carried X V A) (start : Nat) :
    Multiplies (counts leaves course c start) (fun t => leaves (course t) (c.does (course t))) :=
  fun _ => rfl

/-- **Doing alike at the situations met, counted alike.** Two carried evaluations that do the same
act at every situation the course meets have equal counts at every step from equal starts, under
any way of leaving offspring. Nothing is asked of their readings or enactments apart, nor of
situations not met. -/
theorem counts_eq_of_does_alike {leaves : X → A → Nat} {course : Nat → X} {c c' : Carried X V A}
    (alike : ∀ s, c.does (course s) = c'.does (course s)) (start : Nat) :
    ∀ t, counts leaves course c start t = counts leaves course c' start t
  | 0 => rfl
  | t + 1 =>
    (congrArg (· * leaves (course t) (c.does (course t)))
        (counts_eq_of_does_alike alike start t)).trans
      (congrArg (fun a => counts leaves course c' start t * leaves (course t) a) (alike t))

/-- Doing alike at the situations met, neither outgrows the other from equal starts: equal counts
keep a share at the multiple one. -/
theorem not_outgrows_of_does_alike {leaves : X → A → Nat} {course : Nat → X} {c c' : Carried X V A}
    (alike : ∀ s, c.does (course s) = c'.does (course s)) (start : Nat) :
    ¬ Outgrows (counts leaves course c start) (counts leaves course c' start) :=
  not_outgrows_of_keepsShare ⟨1, fun t =>
    Nat.le_of_eq ((counts_eq_of_does_alike alike start t).trans (Nat.one_mul _).symm)⟩

/-- A way of leaving offspring that favours one act at each situation: the act `target x` leaves two
offspring at the situation `x` and every other act one. Used by the witnesses. -/
def favouring [DecidableEq A] (target : X → A) : X → A → Nat :=
  fun x a => if a = target x then 2 else 1

/-- The favoured act leaves two. -/
theorem favouring_target [DecidableEq A] (target : X → A) (x : X) :
    favouring target x (target x) = 2 :=
  if_pos rfl

/-- Every other act leaves one. -/
theorem favouring_other [DecidableEq A] {target : X → A} {x : X} {a : A} (ne : a ≠ target x) :
    favouring target x a = 1 :=
  if_neg ne

/-- Under `favouring` every act leaves at least one offspring and at most two. -/
theorem favouring_bounds [DecidableEq A] (target : X → A) (x : X) (a : A) :
    0 < favouring target x a ∧ favouring target x a ≤ 2 :=
  match decEq a (target x) with
  | isTrue eq => by
    subst eq
    exact ⟨Nat.lt_of_lt_of_le (Nat.succ_pos 1) (Nat.le_of_eq (favouring_target target x).symm),
      Nat.le_of_eq (favouring_target target x)⟩
  | isFalse ne =>
    ⟨Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_of_eq (favouring_other ne).symm),
      Nat.le_trans (Nat.le_of_eq (favouring_other ne)) (Nat.le_succ 1)⟩

/-- `favouring` at the act a verdict gives enforces that verdict, along every course. -/
theorem favouring_enforces [DecidableEq A] (e : V → A) (F : X → V) (course : Nat → X) :
    Enforces (favouring fun x => e (F x)) e F course := fun t _ ne =>
  Nat.lt_of_le_of_lt (Nat.le_of_eq (favouring_other ne))
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
      (Nat.le_of_eq (favouring_target (fun x => e (F x)) (course t)).symm))

/-- **Agreement of counts under all offspring functions identifies acts.** With decidable equality
of acts, two carried evaluations have equal counts under every way of leaving offspring, every course, every common start and every step exactly when
they do the same act at every situation. Near-definitional: `counts` reads a carrier only through
`Carried.does`. Left to right, the way of leaving offspring that favours the first's act
(`favouring`) tells them apart in one step. -/
theorem counted_alike_iff [DecidableEq A] (c c' : Carried X V A) :
    (∀ (leaves : X → A → Nat) (course : Nat → X) (start t : Nat),
        counts leaves course c start t = counts leaves course c' start t) ↔
      ∀ x, c.does x = c'.does x :=
  ⟨fun same x₀ =>
    match decEq (c'.does x₀) (c.does x₀) with
    | isTrue eq => eq.symm
    | isFalse ne => by
      have told := same (favouring c.does) (fun _ => x₀) 1 1
      change 1 * favouring c.does x₀ (c.does x₀) = 1 * favouring c.does x₀ (c'.does x₀) at told
      rw [favouring_target, favouring_other ne] at told
      exact absurd told (by decide),
   fun alike _ course start t => counts_eq_of_does_alike (fun s => alike (course s)) start t⟩

/-! ## The law on acts -/

/-- **A step is ahead exactly where the second does otherwise.** Where what `c` does leaves most
along the course, at each step `c'` leaves strictly fewer offspring than `c` exactly when `c'` does
another act at the situation met. -/
theorem ahead_iff_does_otherwise {leaves : X → A → Nat} {course : Nat → X} {c c' : Carried X V A}
    (most : LeavesMost leaves course c) (t : Nat) :
    leaves (course t) (c'.does (course t)) < leaves (course t) (c.does (course t)) ↔
      c'.does (course t) ≠ c.does (course t) :=
  ⟨fun lt same =>
    absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (congrArg (leaves (course t)) same).symm))
      (Nat.lt_irrefl _),
   fun otherwise => most t _ otherwise⟩

/-- **The kind whose act leaves most is never behind.** Where what `c` does leaves most along the
course, at every step `c'` leaves at most as many offspring as `c`. No equality of acts is
decided. -/
theorem never_behind_of_leavesMost {leaves : X → A → Nat} {course : Nat → X} {c c' : Carried X V A}
    (most : LeavesMost leaves course c) (t : Nat) :
    leaves (course t) (c'.does (course t)) ≤ leaves (course t) (c.does (course t)) :=
  match Nat.lt_or_ge (leaves (course t) (c.does (course t)))
      (leaves (course t) (c'.does (course t))) with
  | .inr ge => ge
  | .inl lt =>
    Nat.le_of_lt (most t _ fun same =>
      absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq (congrArg (leaves (course t)) same)))
        (Nat.lt_irrefl _))

/-- **The kind whose act leaves most outgrows another by every factor exactly when the other does
otherwise at situations met without end.** Let what `c` does leave most along the course; let `c'`
leave at least one offspring at every step and at most `K` at the steps at which it does another act
than `c`; let both kinds be present at the start. Then `c`'s count outgrows `c'`'s by every factor
exactly when, after every step, a situation is met at which `c'` does another act than `c`.
`StepsAhead.outgrows_iff_ahead_without_end` at the two counts; no bound on `c`'s numbers is asked. -/
theorem outgrows_iff_does_otherwise_recurs {leaves : X → A → Nat} {course : Nat → X}
    {c c' : Carried X V A} {K start start' : Nat}
    (most : LeavesMost leaves course c)
    (positive : ∀ t, 0 < leaves (course t) (c'.does (course t)))
    (bounded : ∀ t, c'.does (course t) ≠ c.does (course t) →
      leaves (course t) (c'.does (course t)) ≤ K)
    (present : 0 < start) (other : 0 < start') :
    Outgrows (counts leaves course c start) (counts leaves course c' start') ↔
      ∀ t, ∃ s, t ≤ s ∧ c'.does (course s) ≠ c.does (course s) :=
  (outgrows_iff_ahead_without_end (K := K) (counts_multiplies leaves course c start)
      (counts_multiplies leaves course c' start') present other
      (never_behind_of_leavesMost most) positive
      (fun t lt => bounded t ((ahead_iff_does_otherwise most t).mp lt))).trans
    (without_end_congr (ahead_iff_does_otherwise most))

/-- **The other kind keeps a share exactly when the steps at which it does otherwise are bounded in
number.** Let what `c` does leave most along the course; let `c'` leave at least one offspring at
every step, and `c` at most `K` at the steps at which `c'` does another act; let both kinds be
present at the start. For any schedule `on` marking exactly the steps at which `c'` does another act
than `c`: `c`'s count never exceeds one fixed multiple of `c'`'s exactly when the number of marked
steps is bounded. `StepsAhead.keepsShare_iff_ahead_bounded` at the two counts. -/
theorem keepsShare_iff_does_otherwise_bounded {leaves : X → A → Nat} {course : Nat → X}
    {c c' : Carried X V A} {K start start' : Nat} {on : Nat → Bool}
    (most : LeavesMost leaves course c)
    (positive : ∀ t, 0 < leaves (course t) (c'.does (course t)))
    (bounded : ∀ t, c'.does (course t) ≠ c.does (course t) →
      leaves (course t) (c.does (course t)) ≤ K)
    (present : 0 < start) (other : 0 < start')
    (marks : ∀ t, on t = true ↔ c'.does (course t) ≠ c.does (course t)) :
    KeepsShare (counts leaves course c start) (counts leaves course c' start') ↔
      ∃ B, ∀ n, Frequency.count on n ≤ B :=
  keepsShare_iff_ahead_bounded (K := K) (counts_multiplies leaves course c start)
    (counts_multiplies leaves course c' start') present other
    (never_behind_of_leavesMost most) positive
    (fun t lt => bounded t ((ahead_iff_does_otherwise most t).mp lt))
    (fun t => (marks t).trans (ahead_iff_does_otherwise most t).symm)

/-! ## Comparing a follower of the enforced verdicts with a competitor -/

/-- Where `c` gives `F`'s verdict at every situation met and offspring number enforces `F` through
`c`'s enactment, what `c` does leaves most along the course. -/
theorem leavesMost_of_enforces {leaves : X → A → Nat} {course : Nat → X} {F : X → V}
    {c : Carried X V A}
    (follows : ∀ t, c.reads (course t) = F (course t))
    (enforces : Enforces leaves c.enacts F course) : LeavesMost leaves course c := fun t a ne => by
  show leaves (course t) a < leaves (course t) (c.enacts (c.reads (course t)))
  rw [follows t]
  exact enforces t a fun same => ne (same.trans (congrArg c.enacts (follows t)).symm)

/-- Where the second reading gives the enforced verdict at the situation met, and is enacted as the
first is, the two do the same act there. -/
theorem does_alike_of_follows {course : Nat → X} {F : X → V} {c c' : Carried X V A}
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w) {t : Nat}
    (same : c'.reads (course t) = F (course t)) : c'.does (course t) = c.does (course t) :=
  (alike (c'.reads (course t))).trans (congrArg c.enacts (same.trans (follows t).symm))

/-- **Under one enactment that tells verdicts apart, doing otherwise is reading otherwise.** Let `c`
give `F`'s verdict at every situation met, `c'` be enacted as `c` is, and `c`'s enactment give
different acts for different verdicts. Then at each step `c'` does another act than `c` exactly when
`c'`'s verdict at the situation met is not `F`'s. Left to right uses `alike` only; right to left
uses `apart` too. -/
theorem does_otherwise_iff_departs {course : Nat → X} {F : X → V} {c c' : Carried X V A}
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w)
    (apart : ∀ w w', c.enacts w = c.enacts w' → w = w') (t : Nat) :
    c'.does (course t) ≠ c.does (course t) ↔ c'.reads (course t) ≠ F (course t) :=
  ⟨fun otherwise same => otherwise (does_alike_of_follows follows alike same),
   fun departs same =>
    departs ((apart _ _ ((alike (c'.reads (course t))).symm.trans same)).trans (follows t))⟩

/-- **A step is ahead exactly where the second reading departs from the enforced verdict.** Let `c`
give `F`'s verdict at every situation met, `c'` be enacted as `c` is, `c`'s enactment give different
acts for different verdicts, and offspring number enforce `F` along the course through that
enactment. Then at each step `c'` leaves strictly fewer offspring than `c` exactly when `c'`'s
verdict at the situation met is not `F`'s. `ahead_iff_does_otherwise` read through
`does_otherwise_iff_departs`. -/
theorem ahead_iff_departs {leaves : X → A → Nat} {course : Nat → X} {F : X → V}
    {c c' : Carried X V A}
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w)
    (apart : ∀ w w', c.enacts w = c.enacts w' → w = w')
    (enforces : Enforces leaves c.enacts F course) (t : Nat) :
    leaves (course t) (c'.does (course t)) < leaves (course t) (c.does (course t)) ↔
      c'.reads (course t) ≠ F (course t) :=
  (ahead_iff_does_otherwise (leavesMost_of_enforces follows enforces) t).trans
    (does_otherwise_iff_departs follows alike apart t)

/-- **The follower of the enforced verdicts outgrows a reading by every factor exactly when that
reading departs from them at situations met without end.** Let `c` give `F`'s verdict at every
situation met, `c'` be enacted as `c` is, by an enactment giving different acts for different
verdicts, and offspring number enforce `F` along the course through it; let `c'` leave at least one
offspring at every step and at most `K` at the steps at which its verdict is not `F`'s, and both
kinds be present at the start. Then `c`'s count outgrows `c'`'s by every factor exactly when, after
every step, a situation is met at which `c'`'s verdict is not `F`'s.
`outgrows_iff_does_otherwise_recurs` read through `does_otherwise_iff_departs`; no bound on the
follower's numbers is asked. -/
theorem follower_outgrows_iff_departures_recur {leaves : X → A → Nat} {course : Nat → X}
    {F : X → V} {c c' : Carried X V A} {K start start' : Nat}
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w)
    (apart : ∀ w w', c.enacts w = c.enacts w' → w = w')
    (enforces : Enforces leaves c.enacts F course)
    (positive : ∀ t, 0 < leaves (course t) (c'.does (course t)))
    (bounded : ∀ t, c'.reads (course t) ≠ F (course t) →
      leaves (course t) (c'.does (course t)) ≤ K)
    (present : 0 < start) (other : 0 < start') :
    Outgrows (counts leaves course c start) (counts leaves course c' start') ↔
      ∀ t, ∃ s, t ≤ s ∧ c'.reads (course s) ≠ F (course s) :=
  (outgrows_iff_does_otherwise_recurs (leavesMost_of_enforces follows enforces) positive
      (fun t otherwise => bounded t ((does_otherwise_iff_departs follows alike apart t).mp otherwise))
      present other).trans
    (without_end_congr (does_otherwise_iff_departs follows alike apart))

/-- **The departing reading keeps a share exactly when the steps at which it departs are bounded in
number.** Let `c` give `F`'s verdict at every situation met, `c'` be enacted as `c` is, by an
enactment giving different acts for different verdicts, and offspring number enforce `F` along the
course through it; let `c'` leave at least one offspring at every step, `c` leave at most `K` at the
steps at which `c'`'s verdict is not `F`'s, and both kinds be present at the start. For any schedule
`on` marking exactly the steps at which `c'`'s verdict at the situation met is not `F`'s: `c`'s
count never exceeds one fixed multiple of `c'`'s exactly when the number of marked steps is bounded.
`keepsShare_iff_does_otherwise_bounded` read through `does_otherwise_iff_departs`. -/
theorem departing_keepsShare_iff_departures_bounded {leaves : X → A → Nat} {course : Nat → X}
    {F : X → V} {c c' : Carried X V A} {K start start' : Nat} {on : Nat → Bool}
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w)
    (apart : ∀ w w', c.enacts w = c.enacts w' → w = w')
    (enforces : Enforces leaves c.enacts F course)
    (positive : ∀ t, 0 < leaves (course t) (c'.does (course t)))
    (bounded : ∀ t, c'.reads (course t) ≠ F (course t) →
      leaves (course t) (c.does (course t)) ≤ K)
    (present : 0 < start) (other : 0 < start')
    (marks : ∀ t, on t = true ↔ c'.reads (course t) ≠ F (course t)) :
    KeepsShare (counts leaves course c start) (counts leaves course c' start') ↔
      ∃ B, ∀ n, Frequency.count on n ≤ B :=
  keepsShare_iff_does_otherwise_bounded (leavesMost_of_enforces follows enforces) positive
    (fun t otherwise => bounded t ((does_otherwise_iff_departs follows alike apart t).mp otherwise))
    present other
    (fun t => (marks t).trans (does_otherwise_iff_departs follows alike apart t).symm)

/-- At each situation, a tracker of `T` departs from `F` exactly where `T` does. -/
theorem tracker_departs_iff {T F : X → V} {c' : Carried X V A} (tracks : Tracks T c') (x : X) :
    c'.reads x ≠ F x ↔ T x ≠ F x :=
  ⟨fun departs same => departs ((tracks x).trans same),
   fun departs same => departs ((tracks x).symm.trans same)⟩

/-- **The tracker of a reference is outgrown by every factor exactly when the reference departs
from the enforced verdicts at situations met without end.** Under the premises of
`follower_outgrows_iff_departures_recur`, let `c'` track a reference `T`. Then `c`'s count outgrows
`c'`'s by every factor exactly when, after every step, a situation is met at which `T`'s verdict is
not `F`'s. That law with `c'`'s verdicts rewritten by `Tracks`; `T` is supplied, and nothing says
`F` or `T` ought to be followed. -/
theorem tracker_outgrown_iff_reference_departs {leaves : X → A → Nat} {course : Nat → X}
    {F T : X → V} {c c' : Carried X V A} {K start start' : Nat}
    (tracks : Tracks T c')
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w)
    (apart : ∀ w w', c.enacts w = c.enacts w' → w = w')
    (enforces : Enforces leaves c.enacts F course)
    (positive : ∀ t, 0 < leaves (course t) (c'.does (course t)))
    (bounded : ∀ t, c'.reads (course t) ≠ F (course t) →
      leaves (course t) (c'.does (course t)) ≤ K)
    (present : 0 < start) (other : 0 < start') :
    Outgrows (counts leaves course c start) (counts leaves course c' start') ↔
      ∀ t, ∃ s, t ≤ s ∧ T (course s) ≠ F (course s) :=
  (follower_outgrows_iff_departures_recur follows alike apart enforces positive bounded present
      other).trans
    (without_end_congr fun s => tracker_departs_iff tracks (course s))

/-- **The tracker of a reference keeps a share exactly when the steps at which the reference
departs from the enforced verdicts are bounded in number.** Under the premises of
`departing_keepsShare_iff_departures_bounded`, let `c'` track a reference `T`, and let the schedule
`on` mark exactly the steps at which `T`'s verdict at the situation met is not `F`'s. Then `c`'s
count never exceeds one fixed multiple of `c'`'s exactly when the number of marked steps is bounded.
That law with `c'`'s verdicts rewritten by `Tracks`. -/
theorem tracker_keepsShare_iff_reference_departs_bounded {leaves : X → A → Nat} {course : Nat → X}
    {F T : X → V} {c c' : Carried X V A} {K start start' : Nat} {on : Nat → Bool}
    (tracks : Tracks T c')
    (follows : ∀ t, c.reads (course t) = F (course t))
    (alike : ∀ w, c'.enacts w = c.enacts w)
    (apart : ∀ w w', c.enacts w = c.enacts w' → w = w')
    (enforces : Enforces leaves c.enacts F course)
    (positive : ∀ t, 0 < leaves (course t) (c'.does (course t)))
    (bounded : ∀ t, c'.reads (course t) ≠ F (course t) →
      leaves (course t) (c.does (course t)) ≤ K)
    (present : 0 < start) (other : 0 < start')
    (marks : ∀ t, on t = true ↔ T (course t) ≠ F (course t)) :
    KeepsShare (counts leaves course c start) (counts leaves course c' start') ↔
      ∃ B, ∀ n, Frequency.count on n ≤ B :=
  departing_keepsShare_iff_departures_bounded follows alike apart enforces positive bounded present
    other (fun t => (marks t).trans (tracker_departs_iff tracks (course t)).symm)

/-! ## A competitor can outgrow another while always departing -/

namespace ThreeVerdicts

/-- Three acts leave three, two and one offspring respectively at the single situation. -/
def leaves (_ : Unit) : Option Bool → Nat
  | none => 3
  | some true => 2
  | some false => 1

/-- Every member gives the fixed verdict and enacts it directly. -/
def fixed (v : Option Bool) : Carried Unit (Option Bool) (Option Bool) := ⟨fun _ => v, id⟩

local notation "course" => (fun _ : Nat => ())

/-- Enforcement, departure at every step, and outgrowth of a third kind hold together. -/
theorem middle_outgrows_last :
    Enforces leaves id (fun _ => none) course ∧
      (∀ t, (fixed (some true)).reads (course t) ≠ none) ∧
      Outgrows (counts leaves course (fixed (some true)) 1)
        (counts leaves course (fixed (some false)) 1) := by
  refine ⟨?_, fun _ => Option.some_ne_none true, ?_⟩
  · intro _ a ne
    cases a with
    | none => exact absurd rfl ne
    | some b => cases b with
      | false => exact Nat.le_succ 2
      | true => exact Nat.lt_succ_self 2
  · exact outgrows_of_ahead_without_end (K := 1)
      (counts_multiplies leaves course (fixed (some true)) 1).atLeast
      (counts_multiplies leaves course (fixed (some false)) 1).atMost Nat.one_pos
      (fun _ => Nat.le_succ 1) (fun _ => Nat.le_succ 1) (fun _ _ => Nat.le_refl 1)
      (fun t => ⟨t, Nat.le_refl t, Nat.lt_succ_self 1⟩)

end ThreeVerdicts

/-! ## Witness (where the verdict falls): the reference tracked everywhere and outgrown -/

namespace OppositeAhead

/-- The reference: the verdict `true` at the one situation. -/
def reference : Unit → Bool := fun _ => true

/-- Offspring per parent: one where the act is `true`, two where it is `false`. -/
def leaves : Unit → Bool → Nat := fun _ a => bif a then 1 else 2

/-- The one situation, met at every step. -/
def course : Nat → Unit := fun _ => ()

/-- The reading that gives the reference's verdict, enacted as it stands. -/
def tracker : Carried Unit Bool Bool := ⟨fun _ => true, id⟩

/-- The reading that gives the opposite verdict, enacted as it stands. -/
def opposite : Carried Unit Bool Bool := ⟨fun _ => false, id⟩

/-- **Witness: tracking a reference everywhere, and outgrown by every factor.** Offspring number
enforces the verdict `false` along the course through the opposite reading's enactment; the opposite
reading's count outgrows the tracker's by every factor, by `tracker_outgrown_iff_reference_departs`
with the opposite reading as the follower of the enforced verdicts; the tracker gives the
reference's verdict at every situation, and the opposite reading does at none. Every premise of the
law holds here (the proof is a call of it); what fails is that the reference is what offspring number
enforces. -/
theorem opposite_outgrows_tracker :
    Enforces leaves opposite.enacts (fun _ => false) course ∧
      Outgrows (counts leaves course opposite 1) (counts leaves course tracker 1) ∧
      Tracks reference tracker ∧ ∀ x, opposite.reads x ≠ reference x :=
  have enforces : Enforces leaves opposite.enacts (fun _ => false) course := fun _ a ne =>
    match a, ne with
    | true, _ => Nat.lt_succ_self 1
    | false, ne => absurd rfl ne
  have tracks : Tracks reference tracker := fun _ => rfl
  ⟨enforces,
   (tracker_outgrown_iff_reference_departs (leaves := leaves) (course := course)
      (F := fun _ => false) (T := reference) (c := opposite) (c' := tracker) (K := 1)
      (start := 1) (start' := 1) tracks
      (fun _ => rfl) (fun _ => rfl) (fun _ _ same => same) enforces
      (fun _ => Nat.one_pos) (fun _ _ => Nat.le_refl 1) Nat.one_pos Nat.one_pos).mpr
    (fun t => ⟨t, Nat.le_refl t, fun same => Bool.noConfusion (same : true = false)⟩),
   tracks, fun _ same => Bool.noConfusion (same : false = true)⟩

end OppositeAhead

/-! ## Witnesses (the act a verdict gives): opposite readings never told apart -/

namespace Inverted

/-- The reading that gives the reference's verdict, enacted as it stands. -/
def direct (T : X → Bool) : Carried X Bool Bool := ⟨T, id⟩

/-- The reading that gives the opposite verdict, under an enactment that inverts it. -/
def inverted (T : X → Bool) : Carried X Bool Bool := ⟨fun x => !T x, fun v => !v⟩

/-- The reading that gives the reference's verdict, under an enactment giving `a₀` whatever the
verdict. -/
def mergedWith (T : X → Bool) (a₀ : A) : Carried X Bool A := ⟨T, fun _ => a₀⟩

/-- The reading that gives the opposite verdict, under the same enactment. -/
def mergedAgainst (T : X → Bool) (a₀ : A) : Carried X Bool A := ⟨fun x => !T x, fun _ => a₀⟩

/-- **Witness: without one enactment the law on acts does not pass to verdicts.** For any reference
`T` with two verdicts: the reading that tracks `T`, enacted as it stands, and the reading opposite to
`T` at every situation, under an enactment that inverts it, have equal counts under every way of
leaving offspring, every course, every start and every step, and neither outgrows the other.
Near-definitional: `counts_eq_of_does_alike` at two carriers that do alike. The other premises of
`follower_outgrows_iff_departures_recur` are met together, at `F := T`, `c` the tracker and `c'` the
opposite reading: the tracker follows `T`; its enactment gives different acts for different
verdicts; under `favouring T` offspring number enforces `T` through it on every course, every act
leaving at least one and at most two; and the opposite reading departs at every situation, so on
every course without end. For the constant course on `Unit`, common start one and `K := 2`, only `alike` fails. -/
theorem counted_alike_reads_opposite (T : X → Bool) :
    (∀ (leaves : X → Bool → Nat) (course : Nat → X) (start t : Nat),
        counts leaves course (direct T) start t = counts leaves course (inverted T) start t) ∧
      Tracks T (direct T) ∧ (∀ x, (inverted T).reads x ≠ T x) ∧
      (∀ w w', (direct T).enacts w = (direct T).enacts w' → w = w') ∧
      (∀ course : Nat → X, Enforces (favouring T) (direct T).enacts T course) ∧
      (∀ x a, 0 < favouring T x a ∧ favouring T x a ≤ 2) ∧
      ∀ (leaves : X → Bool → Nat) (course : Nat → X) (start : Nat),
        ¬ Outgrows (counts leaves course (direct T) start)
          (counts leaves course (inverted T) start) :=
  have alike : ∀ x, (direct T).does x = (inverted T).does x := fun x =>
    (ListTests.not_not (T x)).symm
  ⟨fun _ course start t => counts_eq_of_does_alike (fun s => alike (course s)) start t,
   fun _ => rfl, fun x => ListTests.not_ne_self (T x), fun _ _ same => same,
   fun course => favouring_enforces id T course, favouring_bounds T,
   fun _ course start => not_outgrows_of_does_alike (fun s => alike (course s)) start⟩

/-- **Witness: without an enactment that tells verdicts apart the law on acts does not pass to
verdicts.** For any reference `T` with two verdicts and any act `a₀` with decidable act equality: under one enactment for both
that gives `a₀` whatever the verdict, the reading that tracks `T` and the reading opposite to it at
every situation have equal counts under every way of leaving offspring, every course, every start
and every step, and neither outgrows the other. Near-definitional: `counts_eq_of_does_alike` at two
carriers that do alike. The other premises of `follower_outgrows_iff_departures_recur` are met
together, at `F := T`: the tracker follows `T`; the two are enacted alike; under `favouring` at
`a₀` offspring number enforces `T` through the enactment on every course, every act leaving at least
one and at most two; and the opposite reading departs at every situation. For the constant course on `Unit`, Boolean acts, common start one and `K := 2`, only `apart` fails. -/
theorem merged_counted_alike [DecidableEq A] (T : X → Bool) (a₀ : A) :
    (∀ (leaves : X → A → Nat) (course : Nat → X) (start t : Nat),
        counts leaves course (mergedWith T a₀) start t =
          counts leaves course (mergedAgainst T a₀) start t) ∧
      (∀ w, (mergedAgainst T a₀).enacts w = (mergedWith T a₀).enacts w) ∧
      Tracks T (mergedWith T a₀) ∧ (∀ x, (mergedAgainst T a₀).reads x ≠ T x) ∧
      (∀ course : Nat → X,
        Enforces (favouring fun _ => a₀) (mergedWith T a₀).enacts T course) ∧
      (∀ (x : X) (a : A), 0 < favouring (fun _ => a₀) x a ∧ favouring (fun _ => a₀) x a ≤ 2) ∧
      ∀ (leaves : X → A → Nat) (course : Nat → X) (start : Nat),
        ¬ Outgrows (counts leaves course (mergedWith T a₀) start)
          (counts leaves course (mergedAgainst T a₀) start) :=
  ⟨fun _ _ start t =>
    counts_eq_of_does_alike (c := mergedWith T a₀) (c' := mergedAgainst T a₀) (fun _ => rfl) start t,
   fun _ => rfl, fun _ => rfl, fun x => ListTests.not_ne_self (T x),
   fun course => favouring_enforces (fun _ => a₀) T course, favouring_bounds fun _ => a₀,
   fun _ _ start =>
    not_outgrows_of_does_alike (c := mergedWith T a₀) (c' := mergedAgainst T a₀) (fun _ => rfl)
      start⟩

end Inverted

/-- **No certificate read off offspring counts is sound and complete for tracking.** For any
reference `T` with Boolean verdicts and acts, arbitrary enactments and one situation `x`: let `cert` be
a property of carried evaluations that two evaluations counted alike (under every way of leaving offspring, every course,
start and step) share. If `cert` holds only of trackers of `T`, it does not hold of the tracker
enacted as it stands; if it holds of every tracker, it holds of the reading opposite to `T` at every
situation under the inverting enactment; so it is not both. `Kernel.Modal.agree_refutes_closed_cert`
at the agreement "counted alike", with `Inverted.counted_alike_reads_opposite`. The situation is
needed: with none, every reading tracks `T`. -/
theorem no_count_certificate_of_tracking (T : X → Bool) (x : X)
    (cert : Carried X Bool Bool → Prop)
    (closed : Kernel.Modal.Closed
      (fun c c' => ∀ (leaves : X → Bool → Nat) (course : Nat → X) (start t : Nat),
        counts leaves course c start t = counts leaves course c' start t) cert) :
    ((∀ c, cert c → Tracks T c) → ¬ cert (Inverted.direct T)) ∧
      ((∀ c, Tracks T c → cert c) → cert (Inverted.inverted T)) ∧
      ¬ ((∀ c, Tracks T c → cert c) ∧ (∀ c, cert c → Tracks T c)) :=
  Kernel.Modal.agree_refutes_closed_cert (PropU := Tracks T)
    (Inverted.counted_alike_reads_opposite T).1 (Inverted.counted_alike_reads_opposite T).2.1
    (fun tracks => (Inverted.counted_alike_reads_opposite T).2.2.1 x (tracks x)) cert closed

/-! ## Witness (the situation met): a departure met once, half kept for ever -/

namespace MetOnce

/-- The reference: the verdict `true` at both situations. -/
def reference : Bool → Bool := fun _ => true

/-- Offspring per parent: two where the act is `true`, one where it is `false`. -/
def leaves : Bool → Bool → Nat := fun _ a => bif a then 2 else 1

/-- The situation `true` is met at the first step and `false` at every later one. -/
def course : Nat → Bool
  | 0 => true
  | _ + 1 => false

/-- The reading that gives the reference's verdict, enacted as it stands. -/
def tracker : Carried Bool Bool Bool := ⟨fun _ => true, id⟩

/-- The reading that departs from the reference at the situation `true` and agrees with it at
`false`. -/
def departing : Carried Bool Bool Bool := ⟨fun x => !x, id⟩

/-- Every act leaves at least one offspring and at most two. -/
theorem leaves_bounds : ∀ (x a : Bool), 0 < leaves x a ∧ leaves x a ≤ 2
  | _, true => ⟨Nat.succ_pos 1, Nat.le_refl 2⟩
  | _, false => ⟨Nat.one_pos, Nat.le_succ 1⟩

/-- From the second step on the tracker's count is exactly twice the departing reading's. -/
theorem tracker_twice_departing :
    ∀ t, counts leaves course tracker 1 (t + 1) = 2 * counts leaves course departing 1 (t + 1)
  | 0 => rfl
  | t + 1 =>
    show counts leaves course tracker 1 (t + 1) * 2 =
        2 * (counts leaves course departing 1 (t + 1) * 2) from
      (congrArg (· * 2) (tracker_twice_departing t)).trans (mul_assoc_nat 2 _ 2)

/-- **Witness: the departure must go on being met.** At every situation every act other than the
one the reference's verdict gives leaves strictly fewer offspring; the tracker tracks the reference
and the departing reading does not: it departs at the first step, where the situation `true` is met,
and at no later step. From the second step on the tracker's count is exactly twice the departing
reading's, and the tracker does not outgrow it: by `follower_outgrows_iff_departures_recur`, whose
premises all hold here (the proof is a call of it), since no departure is met from the second step
on. -/
theorem departing_keeps_half :
    (∀ x a, a ≠ reference x → leaves x a < leaves x (reference x)) ∧
      Tracks reference tracker ∧ ¬ Tracks reference departing ∧
      departing.reads (course 0) ≠ reference (course 0) ∧
      (∀ s, 1 ≤ s → departing.reads (course s) = reference (course s)) ∧
      (∀ t, counts leaves course tracker 1 (t + 1) = 2 * counts leaves course departing 1 (t + 1)) ∧
      ¬ Outgrows (counts leaves course tracker 1) (counts leaves course departing 1) :=
  have enforced : ∀ x a, a ≠ reference x → leaves x a < leaves x (reference x) := fun _ a ne =>
    match a, ne with
    | false, _ => Nat.lt_succ_self 1
    | true, ne => absurd rfl ne
  have later : ∀ s, 1 ≤ s → departing.reads (course s) = reference (course s) := fun s after =>
    match s, after with
    | 0, after => absurd after (Nat.not_succ_le_zero 0)
    | _ + 1, _ => rfl
  ⟨enforced, fun _ => rfl, fun tracks => Bool.noConfusion (tracks true : false = true),
   fun same => Bool.noConfusion (same : false = true), later, tracker_twice_departing,
   fun outgrows =>
    match (follower_outgrows_iff_departures_recur (leaves := leaves) (course := course)
        (F := reference) (c := tracker) (c' := departing) (K := 2) (start := 1) (start' := 1)
        (fun _ => rfl) (fun _ => rfl) (fun _ _ same => same) (fun t a ne => enforced (course t) a ne)
        (fun t => (leaves_bounds (course t) _).1) (fun t _ => (leaves_bounds (course t) _).2)
        Nat.one_pos Nat.one_pos).mp outgrows 1 with
    | ⟨s, after, departs⟩ => departs (later s after)⟩

end MetOnce

/-! ## Joins: the two-level course, and kinds in generations -/

section Paced

open RuleCapture

variable {hR : CarrierCounts → CarrierCounts → CarrierCounts} {reads : Nat → Bool}
    {c : CarrierCounts × CarrierCounts}
local notation "q" => Pace.paced CarrierCounts.select hR reads c

/-- **On the two-level course, strict carrier advantage without end passes every factor.** From a
step `s` with carriers present, let the rule in force weakly favour the carriers at every step, the
others' offspring per parent be at most `K` at the steps at which it favours the carriers strictly,
and such steps come without end. Then for each factor `M`, from some step on, the carriers are more
than `M` times the others. `StepsAhead.outgrows_of_ahead_without_end` at the course from `s`;
`SelectionHorizon.persistent_advantage_exceeds` is the case in which every step is strict. -/
theorem paced_outgrows_of_ahead_without_end {s K : Nat}
    (present : 0 < (q s).1.carrier)
    (weak : ∀ j, CarrierCounts.favours (q (s + j)).2)
    (bounded : ∀ j, SelectionHorizon.StrictlyFavours (q (s + j)).2 → (q (s + j)).2.other ≤ K)
    (recurs : ∀ t, ∃ j, t ≤ j ∧ SelectionHorizon.StrictlyFavours (q (s + j)).2)
    (M : Nat) : ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier := by
  have ma : Multiplies (fun i => (q (s + i)).1.carrier) (fun i => (q (s + i)).2.carrier) :=
    fun i => congrArg CarrierCounts.carrier (Pace.paced_fast_succ c (s + i))
  have mb : Multiplies (fun i => (q (s + i)).1.other) (fun i => (q (s + i)).2.other) :=
    fun i => congrArg CarrierCounts.other (Pace.paced_fast_succ c (s + i))
  obtain ⟨t₀, past⟩ := outgrows_of_ahead_without_end (K := K) ma.atLeast mb.atMost present
    (fun i => Nat.lt_of_lt_of_le (q (s + i)).2.other_pos (weak i)) weak bounded recurs M
  refine ⟨s + t₀, fun t after => ?_⟩
  obtain ⟨k, rfl⟩ := le_dest after
  rw [Nat.add_assoc]
  exact past (t₀ + k) (Nat.le_add_right t₀ k)

/-- **On the two-level course, passing every factor forces strict carrier advantage without end.**
Under every rule-revision `hR`, every way of reading the rule and every start: if for each factor
`M`, from some step on, the carriers are more than `M` times the others, then after every step comes
a step at which the rule in force favours the carriers strictly. No premise beyond the course:
`StepsAhead.ahead_without_end_of_outgrows`, the others being present and leaving offspring by
`CarrierCounts.other_pos`. The conclusion locates arbitrarily late strict steps. -/
theorem paced_ahead_without_end_of_outgrows
    (outgrows : ∀ M, ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier) :
    ∀ t, ∃ j, t ≤ j ∧ SelectionHorizon.StrictlyFavours (q j).2 := by
  have ma : Multiplies (fun i => (q i).1.carrier) (fun i => (q i).2.carrier) :=
    fun i => congrArg CarrierCounts.carrier (Pace.paced_fast_succ c i)
  have mb : Multiplies (fun i => (q i).1.other) (fun i => (q i).2.other) :=
    fun i => congrArg CarrierCounts.other (Pace.paced_fast_succ c i)
  exact ahead_without_end_of_outgrows ma.atMost mb.atLeast (q 0).1.other_pos
    (fun i => (q i).2.other_pos) outgrows

/-- **On the two-level course, the carriers pass every factor exactly when the rule favours them
strictly without end**, where from a step `s` with carriers present the rule in force weakly
favours the carriers at every step and the others' offspring per parent are at most `K` at the steps
at which it favours the carriers strictly. The pair `paced_ahead_without_end_of_outgrows`,
`paced_outgrows_of_ahead_without_end`. -/
theorem paced_outgrows_iff_ahead_without_end {s K : Nat}
    (present : 0 < (q s).1.carrier)
    (weak : ∀ j, CarrierCounts.favours (q (s + j)).2)
    (bounded : ∀ j, SelectionHorizon.StrictlyFavours (q (s + j)).2 → (q (s + j)).2.other ≤ K) :
    (∀ M, ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier) ↔
      ∀ t, ∃ j, t ≤ j ∧ SelectionHorizon.StrictlyFavours (q j).2 :=
  ⟨paced_ahead_without_end_of_outgrows,
   fun recurs => paced_outgrows_of_ahead_without_end present weak bounded fun t => by
    obtain ⟨j, after, strict⟩ := recurs (s + t)
    obtain ⟨k, rfl⟩ := le_dest after
    rw [Nat.add_assoc] at strict
    exact ⟨t + k, Nat.le_add_right t k, strict⟩⟩

end Paced

/-- **A closed kind whose parents match the act’s offspring number is counted by `counts`.** For generations `G`, a Boolean kind, a way of leaving offspring, a course and a carried
evaluation `c`: if no offspring of a member of the kind leaves it, no offspring of an outsider
enters it, and every member of the kind in the family at `t` leaves exactly the offspring `c`'s act
leaves at the situation met at `t`, then the number of the kind at every step is `counts` from the
number at the start. The two one-step bounds of `StepsAhead` at one `k`. This is where the model
applies to cohorts as it stands: every member of the kind leaving the same number at a step is the
model's own assumption. -/
theorem kind_eq_counts {α : Type} {G : SelectionTerm.Generations α} {kind : α → Bool}
    {leaves : X → A → Nat} {course : Nat → X} {c : Carried X V A}
    (kept : ∀ t p, p ∈ G.family t → kind p = true → ∀ q, q ∈ G.kids t p → kind q = true)
    (closed : ∀ t p, p ∈ G.family t → kind p = false → ∀ q, q ∈ G.kids t p → kind q = false)
    (acts : ∀ t p, p ∈ G.family t → kind p = true →
      G.offspringNumber t p = leaves (course t) (c.does (course t))) :
    ∀ t, total (G.family t) (fun p => bif kind p then 1 else 0) =
      counts leaves course c (total (G.family 0) (fun p => bif kind p then 1 else 0)) t
  | 0 => rfl
  | t + 1 =>
    (Nat.le_antisymm
        (kind_step_at_most (closed t) fun p mem yes => Nat.le_of_eq (acts t p mem yes))
        (kind_step_at_least (kept t) fun p mem yes => Nat.le_of_eq (acts t p mem yes).symm)).trans
      (congrArg (· * leaves (course t) (c.does (course t))) (kind_eq_counts kept closed acts t))

/-- **A region of readings no carrier's offspring leave, each carrier leaving at least `k`,
multiplies by at least `k` in the step.** `StepsAhead.kind_step_at_least` at `ReadingsSpread`'s
count of a region (`Generations.carrying`): if at step `t` every offspring of a member whose reading
lies in the region has its reading in the region, and every such member leaves at least `k`
offspring, the number of carriers at `t`, times `k`, is at most the number at `t + 1`. -/
theorem carrying_step_at_least {α Sig : Type} {G : SelectionTerm.Generations α} {read : α → Sig}
    {inR : Sig → Bool} {t k : Nat}
    (kept : ∀ p, p ∈ G.family t → inR (read p) = true →
      ∀ q, q ∈ G.kids t p → inR (read q) = true)
    (least : ∀ p, p ∈ G.family t → inR (read p) = true → k ≤ G.offspringNumber t p) :
    (G.carrying read inR).sum t * k ≤ (G.carrying read inR).sum (t + 1) := by
  show total ((G.carrying read inR).family t) (fun x => bif inR (read x) then 1 else 0) * k ≤
    total ((G.carrying read inR).family (t + 1)) (fun x => bif inR (read x) then 1 else 0)
  rw [SelectionTerm.Generations.carrying_family (G := G) (read := read) (inR := inR) t,
    SelectionTerm.Generations.carrying_family (G := G) (read := read) (inR := inR) (t + 1)]
  exact kind_step_at_least (kind := fun x => inR (read x)) kept least

/-- **A region of readings no outsider's offspring enter, each carrier leaving at most `k`,
multiplies by at most `k` in the step.** `StepsAhead.kind_step_at_most` at `ReadingsSpread`'s count
of a region: if at step `t` every offspring of a member whose reading lies outside the region has
its reading outside it, and every member with its reading in the region leaves at most `k`
offspring, the number of carriers at `t + 1` is at most the number at `t` times `k`. -/
theorem carrying_step_at_most {α Sig : Type} {G : SelectionTerm.Generations α} {read : α → Sig}
    {inR : Sig → Bool} {t k : Nat}
    (closed : ∀ p, p ∈ G.family t → inR (read p) = false →
      ∀ q, q ∈ G.kids t p → inR (read q) = false)
    (most : ∀ p, p ∈ G.family t → inR (read p) = true → G.offspringNumber t p ≤ k) :
    (G.carrying read inR).sum (t + 1) ≤ (G.carrying read inR).sum t * k := by
  show total ((G.carrying read inR).family (t + 1)) (fun x => bif inR (read x) then 1 else 0) ≤
    total ((G.carrying read inR).family t) (fun x => bif inR (read x) then 1 else 0) * k
  rw [SelectionTerm.Generations.carrying_family (G := G) (read := read) (inR := inR) t,
    SelectionTerm.Generations.carrying_family (G := G) (read := read) (inR := inR) (t + 1)]
  exact kind_step_at_most (kind := fun x => inR (read x)) closed most

end ReadingsSelected

end Becoming
