import Becoming.ComparingCourses
import Becoming.EvaluativeIndependence

/-!
# Comparing courses by how they keep widening

On a fixed web and continuation, a strict partial order puts every course that keeps
widening on a tail above every course that stops. Where stopping on either course
implies stopping on the other, this order agrees with eventual widening. A family
admits such a strict order extending every eventual widening exactly when no course
that stops eventually widens one that keeps widening. For continuation by name,
recurring bounds on each stopping course's simultaneous admissions suffice.

The order uses `strictJoin_irrefl`, `strictJoin_trans` and the strict order laws of
`EventuallyWidens`. On all sequences of levels, a witness of each status lets every
finite record extend to either one by `Sequences.dense_of_tail`. The paired-record
result applies the same extension to a comparison that strictly ranks the two statuses.
The saturation and lagging examples use `OwnCondition.not_monotone` and
`LagWitness.tailOrder_decides`.
-/

namespace Becoming.Web

variable {F C : Type} {W : Web F C} {R : Nat → F → F → Prop}
variable {l m : Nat → C → Nat}

/-- From some step onward the course keeps its admissions along the continuation
and opens again after every step. -/
def KeepsWideningOnTail (W : Web F C) (R : Nat → F → F → Prop) (l : Nat → C → Nat) : Prop :=
  ∃ T, W.KeepsWidening R l T

/-- Courses with the same levels from some step onward inherit each other's
widening from some step, for the same web and continuation. -/
theorem KeepsWideningOnTail.of_agree {h : Nat} (agree : ∀ t, h ≤ t → l t = m t)
    (keeps : W.KeepsWideningOnTail R l) : W.KeepsWideningOnTail R m := by
  obtain ⟨T, keeps⟩ := keeps
  let B := T + h
  have kept := keeps.later (Nat.le_add_right T h)
  have same {s : Nat} (after : B ≤ s) (f : F) :
      W.Admits (l s) s f ↔ W.Admits (m s) s f :=
    have eqv := agree s (Nat.le_trans (Nat.le_add_left h T) after)
    ⟨Eq.subst (motive := fun v => W.Admits v s f) eqv,
     Eq.subst (motive := fun v => W.Admits v s f) eqv.symm⟩
  refine ⟨B, ?_, ?_⟩
  · intro s u after later f admitted
    obtain ⟨g, link, held⟩ := kept.1 s u after later f ((same after f).mpr admitted)
    exact ⟨g, link, (same (Nat.le_trans after later) g).mp held⟩
  · intro s after
    obtain ⟨u, later, g, admitted, fresh⟩ := kept.2 s after
    exact ⟨u, later, g, (same (Nat.le_trans after later) g).mp admitted,
      fun f link held => fresh f link ((same after f).mpr held)⟩

/-- Any finite record of levels extends to a course whose widening status
equals that of any specified level path. -/
theorem widening_after_record (r : Run (Sequences.process (C → Nat))) (h : Nat)
    (m : Nat → C → Nat) :
    ∃ q, r.AgreeUpTo h q ∧ (W.KeepsWideningOnTail R q.act ↔ W.KeepsWideningOnTail R m) := by
  have dense := Sequences.dense_of_tail
    (P := fun s => W.KeepsWideningOnTail R s ↔ W.KeepsWideningOnTail R m) m
    (fun {h _} same =>
      ⟨fun keeps => keeps.of_agree (h := h) (fun t after => (same t after).symm),
       fun keeps => keeps.of_agree same⟩)
  obtain ⟨q, same, agree⟩ := dense r h
  exact ⟨q, agree, same⟩

/-- On all sequences of levels a finite stretch of a run verifies keeping
widening exactly when every course keeps widening. A stretch verifies failure
exactly when every course fails. -/
theorem widening_record_iff (r : Run (Sequences.process (C → Nat))) :
    (Verified (fun q => W.KeepsWideningOnTail R q.act) r ↔ ∀ m, W.KeepsWideningOnTail R m) ∧
    (Verified (fun q => ¬ W.KeepsWideningOnTail R q.act) r ↔ ∀ m, ¬ W.KeepsWideningOnTail R m) :=
  ⟨⟨fun ⟨h, cert⟩ m => match widening_after_record (W := W) (R := R) r h m with
      | ⟨q, agree, same⟩ => same.mp (cert q agree),
    fun all => ⟨0, fun q _ => all q.act⟩⟩,
   ⟨fun ⟨h, cert⟩ m => match widening_after_record (W := W) (R := R) r h m with
      | ⟨q, agree, same⟩ => fun keeps => cert q agree (same.mpr keeps),
    fun none_ => ⟨0, fun q _ => none_ q.act⟩⟩⟩

/-- Given one course keeping widening from some step and another for which this
fails, keeping widening from some step is neither verifiable nor refutable on
the process of all level sequences. -/
theorem widening_neither (keeps : W.KeepsWideningOnTail R l) (stops : ¬ W.KeepsWideningOnTail R m) :
    ¬ Verifiable (fun r : Run (Sequences.process (C → Nat)) => W.KeepsWideningOnTail R r.act) ∧
    ¬ Refutable (fun r : Run (Sequences.process (C → Nat)) => W.KeepsWideningOnTail R r.act) :=
  (Sequences.neither_of_tail (P := W.KeepsWideningOnTail R)
    (fun same => KeepsWideningOnTail.of_agree same) keeps stops).2

end Becoming.Web

namespace Becoming.Web

variable {F C : Type} {W : Web F C} {R : Nat → F → F → Prop}

/-- Read a comparison of two courses on the process that records both levels at each step. -/
def PairedComparison (above : (Nat → C → Nat) → (Nat → C → Nat) → Prop)
    (r : Run (Sequences.process ((C → Nat) × (C → Nat)))) : Prop :=
  above (fun t => (r.act t).1) (fun t => (r.act t).2)

/-- Suppose one course keeps widening on a tail and another fails to. If each such
pair is ranked strictly in that direction, every finite paired record extends to a
strict verdict in either direction. Ranking the first above the second is neither
verifiable nor refutable on all paired level sequences. -/
theorem widening_comparison_record {l m : Nat → C → Nat}
    {above : (Nat → C → Nat) → (Nat → C → Nat) → Prop}
    (keeps : W.KeepsWideningOnTail R l) (stops : ¬ W.KeepsWideningOnTail R m)
    (rank : ∀ a b, W.KeepsWideningOnTail R a → ¬ W.KeepsWideningOnTail R b →
      above a b ∧ ¬ above b a) :
    Dense (PairedComparison (fun a b => above a b ∧ ¬ above b a)) ∧
    Dense (PairedComparison (fun a b => above b a ∧ ¬ above a b)) ∧
    ¬ Verifiable (PairedComparison above) ∧ ¬ Refutable (PairedComparison above) := by
  let K := W.KeepsWideningOnTail R
  have same {a x : Nat → C → Nat} {h : Nat} (agree : ∀ t, h ≤ t → x t = a t) :
      K a ↔ K x :=
    ⟨fun k => KeepsWideningOnTail.of_agree (fun t late => (agree t late).symm) k,
     fun k => KeepsWideningOnTail.of_agree agree k⟩
  have fill (x y : Nat → C → Nat) {out : (Nat → C → Nat) → (Nat → C → Nat) → Prop}
      (force : ∀ a b, (K a ↔ K x) → (K b ↔ K y) → out a b) : Dense (PairedComparison out) :=
    Sequences.dense_of_tail
      (P := fun s : Nat → ((C → Nat) × (C → Nat)) => out (fun t => (s t).1) (fun t => (s t).2))
      (fun t => (x t, y t)) fun {_} {_} agree => force _ _
        (same fun t late => congrArg Prod.fst (agree t late))
        (same fun t late => congrArg Prod.snd (agree t late))
  have forward : Dense (PairedComparison (fun a b => above a b ∧ ¬ above b a)) :=
    fill l m fun a b ha hb => rank a b (ha.mpr keeps) (fun k => stops (hb.mp k))
  have back : Dense (PairedComparison (fun a b => above b a ∧ ¬ above a b)) :=
    fill m l fun a b ha hb => rank b a (hb.mpr keeps) (fun k => stops (ha.mp k))
  exact ⟨forward, back,
    not_verifiable_of_adheres (r := Sequences.run (fun t => (l t, m t)))
      (Adheres.mono (fun _ v => v.2) (back _)) (rank l m keeps stops).1,
    not_refutable_of_adheres (r := Sequences.run (fun t => (m t, l t)))
      (Adheres.mono (fun _ v => v.1) (forward _)) (rank l m keeps stops).2⟩

end Becoming.Web

namespace Becoming.Web

variable {F C A : Type} {W : Web F C} {R : Nat → F → F → Prop}
variable {l m : Nat → C → Nat}

/-- Failure to keep widening on the upper course entails failure on the lower. -/
def StopsBelow (W : Web F C) (R : Nat → F → F → Prop) (l m : Nat → C → Nat) : Prop :=
  ¬ W.KeepsWideningOnTail R l → ¬ W.KeepsWideningOnTail R m

/-- Compare first by keeping widening and then, at equal status, by eventual
widening. The two clauses retain an eventual widening along which stopping
passes downward or give priority when this implication holds only one way. -/
def WidensByKeeping (W : Web F C) (R : Nat → F → F → Prop) (l m : Nat → C → Nat) : Prop :=
  (W.EventuallyWidens l m ∧ W.StopsBelow R l m) ∨
  (W.StopsBelow R l m ∧ ¬ W.StopsBelow R m l)

/-- On all level paths of any fixed web and continuation the comparison by
keeping widening is a strict partial order. -/
theorem widensByKeeping_order : EvaluativeIndependence.StrictOrder (W.WidensByKeeping R) :=
  ⟨fun _ => strictJoin_irrefl (P := W.StopsBelow R)
      (S := fun a b => W.EventuallyWidens a b ∧ W.StopsBelow R a b)
      (fun h => EventuallyWidens.irrefl h.1),
   fun _ _ _ => strictJoin_trans (P := W.StopsBelow R)
      (S := fun a b => W.EventuallyWidens a b ∧ W.StopsBelow R a b)
      (fun ab bc => ⟨ab.1.trans bc.1, fun stop => bc.2 (ab.2 stop)⟩)
      (fun ab bc stop => bc (ab stop)) (fun h => h.2)⟩

/-- If failure to keep widening on either course entails failure on the other, the order ranks
them exactly when the first eventually widens the second. -/
theorem widensByKeeping_iff_of_same (same : (¬ W.KeepsWideningOnTail R l) ↔ (¬ W.KeepsWideningOnTail R m)) :
    W.WidensByKeeping R l m ↔ W.EventuallyWidens l m :=
  ⟨fun | .inl h => h.1
       | .inr h => (h.2 same.mpr).elim,
   fun h => .inl ⟨h, same.mp⟩⟩

/-- A course that keeps widening from some step ranks strictly above one
that keeps widening from no step. -/
theorem widensByKeeping_of_keeps (keep : W.KeepsWideningOnTail R l)
    (stop : ¬ W.KeepsWideningOnTail R m) : W.WidensByKeeping R l m :=
  .inr ⟨fun _ => stop, fun back => back stop keep⟩

/-- On a specified family of courses the order is strict, contains every
eventual widening and ranks every keeper above every nonkeeper. -/
structure RanksWideningOnTail (W : Web F C) (R : Nat → F → F → Prop)
    (course : A → Nat → C → Nat) (above : A → A → Prop) : Prop where
  order : EvaluativeIndependence.StrictOrder above
  widens : ∀ a b, W.EventuallyWidens (course a) (course b) → above a b
  keeps : ∀ a b, W.KeepsWideningOnTail R (course a) →
    ¬ W.KeepsWideningOnTail R (course b) → above a b

/-- On any specified family, a strict order that contains every eventual
widening and ranks each keeper above each nonkeeper exists exactly when no
nonkeeper eventually widens a keeper. The reverse implication constructs the
order without a decision procedure for keeping widening. -/
theorem ranksWideningOnTail_iff (course : A → Nat → C → Nat) :
    (∃ above, W.RanksWideningOnTail R course above) ↔
      ∀ a b, W.EventuallyWidens (course a) (course b) →
        ¬ W.KeepsWideningOnTail R (course a) → ¬ W.KeepsWideningOnTail R (course b) :=
  ⟨fun ⟨_, ranks⟩ a b wide stop keep =>
     ranks.order.1 a (ranks.order.2 a b a (ranks.widens a b wide) (ranks.keeps b a keep stop)),
   fun compatible => ⟨fun a b => W.WidensByKeeping R (course a) (course b),
     ⟨⟨fun a => widensByKeeping_order.1 (course a),
       fun a b c => widensByKeeping_order.2 (course a) (course b) (course c)⟩,
      fun a b wide => .inl ⟨wide, compatible a b wide⟩,
      fun _ _ => widensByKeeping_of_keeps⟩⟩⟩

/-- On any family, even a relation that merely avoids reversing eventual
widening and puts every keeper above every nonkeeper suffices to construct
a strict partial order containing every eventual widening with the same priority.
Conversely, such a strict order itself meets the two weaker requirements. -/
theorem ranksWideningOnTail_iff_no_reverse (course : A → Nat → C → Nat) :
    (∃ above, W.RanksWideningOnTail R course above) ↔
      ∃ above : A → A → Prop,
        (∀ a b, W.EventuallyWidens (course a) (course b) → ¬ above b a) ∧
        ∀ a b, W.KeepsWideningOnTail R (course a) →
          ¬ W.KeepsWideningOnTail R (course b) → above a b :=
  ⟨fun ⟨above, ranks⟩ => ⟨above, fun a b wide back =>
      ranks.order.1 a (ranks.order.2 a b a (ranks.widens a b wide) back), ranks.keeps⟩,
   fun ⟨_, forward, priority⟩ => (ranksWideningOnTail_iff course).mpr
     (fun a b wide stop keep => forward a b wide (priority b a keep stop))⟩

end Becoming.Web

namespace Becoming

namespace Web

/-- A family admits a strict order extending every eventual widening and putting every by-name
keeper above every nonkeeper if each nonkeeper returns within an admission bound of its own. -/
theorem ranksWideningOnTail_of_admission_bounds {F C A : Type} {W : Web F C}
    {course : A → Nat → C → Nat}
    (bounded : ∀ a, ¬ W.KeepsWideningOnTail itself (course a) →
      W.ReturnsWithinAdmissionBound (course a)) :
    ∃ above, W.RanksWideningOnTail itself course above := by
  apply (ranksWideningOnTail_iff (W := W) (R := itself) (course := course)).mpr
  intro a b widens stops keeps
  obtain ⟨U, opens⟩ := keeps
  obtain ⟨T, includes⟩ := (eventuallyWidens_iff.mp widens).1
  exact not_includesFrom_of_admission_bound (bounded a stops) opens includes

end Web

namespace LagWitness

open OwnCondition

/-- The three level paths compared on the own-condition web. -/
inductive CourseName where
  | rising | lagging | travelling

/-- The rising path admits the names through the current step, the lagging one those before
it, and the travelling one only the current name. -/
def byNameCourse : CourseName → Nat → Nat → Nat
  | .rising => rising
  | .lagging => lagging
  | .travelling => travelling

/-- On these three paths a strict order respecting every eventual widening places rising above
lagging by eventual widening, then lagging above travelling by keeping widening by name.
The status-first order and the stock tail order both rank lagging above travelling,
and neither eventually widens the other. -/
theorem rising_above_lagging_above_travelling :
    (∃ above, web.RanksWideningOnTail Web.itself byNameCourse above ∧
      above .rising .lagging ∧ above .lagging .travelling) ∧
    web.KeepsWideningOnTail Web.itself rising ∧ web.KeepsWideningOnTail Web.itself lagging ∧
    ¬ web.KeepsWideningOnTail Web.itself travelling ∧ web.EventuallyWidens rising lagging ∧
    web.WidensByKeeping Web.itself lagging travelling ∧ web.TailOrder lagging travelling ∧
    ¬ web.EventuallyWidens lagging travelling ∧ ¬ web.EventuallyWidens travelling lagging := by
  have rise : web.KeepsWideningOnTail Web.itself rising := ⟨0, rising_keeps_widening⟩
  have keeps : web.KeepsWideningOnTail Web.itself lagging :=
    ⟨0, lagging_keeps_widening⟩
  have widens : web.EventuallyWidens rising lagging :=
    Web.WidensWithoutEnd.eventually ⟨Delayed.rising_widens.1, fun t =>
      ⟨t, t, Nat.le_refl t, rising_iff.mpr (Nat.le_refl t),
       fun admitted => Nat.lt_irrefl t (lagging_iff.mp admitted)⟩⟩
  have bounded : web.ReturnsWithinAdmissionBound travelling := by
    refine ⟨1, fun t => ⟨t, Nat.le_refl t, ?_⟩⟩
    intro fs distinct all
    apply length_le_of_sub (m := [t]) distinct
    intro f mem
    have same := travelling_iff.mp (all f mem)
    cases same
    exact List.Mem.head _
  have stops : ¬ web.KeepsWideningOnTail Web.itself travelling :=
    fun ⟨U, opens⟩ => Web.not_includesFrom_of_admission_bound (T := 0) bounded opens
      (fun _ _ _ h => h)
  have ⟨above, order⟩ := Web.ranksWideningOnTail_of_admission_bounds
    (W := web) (course := byNameCourse) (fun
      | .rising, no => (no rise).elim
      | .lagging, no => (no keeps).elim
      | .travelling, _ => bounded)
  exact ⟨⟨above, order, order.widens .rising .lagging widens,
      order.keeps .lagging .travelling keeps stops⟩,
    rise, keeps, stops, widens, Web.widensByKeeping_of_keeps keeps stops, tailOrder_decides⟩

end LagWitness

namespace OwnCondition

/-- On the own-condition web, keeping widening by name ranks rising above full. At every
step full includes the whole rising range and also admits the next name, which rising lacks. -/
theorem rising_above_full :
    web.WidensByKeeping Web.itself rising full ∧ web.Includes full rising ∧
      ∀ t, web.Admits (full t) t (t + 1) ∧ ¬ web.Admits (rising t) t (t + 1) :=
  ⟨Web.widensByKeeping_of_keeps ⟨0, not_monotone.2.1⟩
     (fun ⟨T, keeps⟩ => not_monotone.2.2 T keeps),
   not_monotone.1.1, fun t => ⟨full_admits, fun h => Nat.not_succ_le_self t (rising_iff.mp h)⟩⟩

/-- On all level sequences of the own-condition web, keeping widening by name on a tail is
neither verifiable nor refutable by a finite stretch. Rising keeps widening and full stops. -/
theorem keeping_widening_neither :
    ¬ Verifiable (fun r : Run (Sequences.process (Nat → Nat)) =>
      web.KeepsWideningOnTail Web.itself r.act) ∧
    ¬ Refutable (fun r : Run (Sequences.process (Nat → Nat)) =>
      web.KeepsWideningOnTail Web.itself r.act) :=
  Web.widening_neither (l := rising) (m := full) ⟨0, not_monotone.2.1⟩
    (fun ⟨T, keeps⟩ => not_monotone.2.2 T keeps)

/-- On all courses of the own-condition web there is no strict order extending every
eventual widening and placing every by-name keeper above every nonkeeper. This gives
the saturation reading of `not_monotone` for eventual widening. -/
theorem no_order_on_all_courses :
    ¬ ∃ above, web.RanksWideningOnTail Web.itself (fun l : Nat → Nat → Nat => l) above :=
  fun order => (Web.ranksWideningOnTail_iff (W := web) (R := Web.itself)
    (course := fun l : Nat → Nat → Nat => l)).mp order full rising full_eventually_widens_rising
      (fun ⟨T, keeps⟩ => not_monotone.2.2 T keeps) ⟨0, rising_keeps_widening⟩

end OwnCondition

end Becoming
