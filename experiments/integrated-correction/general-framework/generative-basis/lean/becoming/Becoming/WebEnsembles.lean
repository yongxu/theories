import Becoming.Correlation
import Becoming.Tolerance
import Becoming.Lasting
import Becoming.RisingIteration

/-!
# Web ensembles: laws of webs whose links are kept by independent steps

The core's laws of giving on webs are stated for one web at a time: more giving, or more
tolerance, never gives less along a course (`Tolerance.tolerating_mono`,
`Tolerance.KeepsInclusionInto.course`), and a monotone law keeps an order along its orbits
(`Lasting.orbit_mono`, `Lasting.below_orbit`). `Becoming.PairChance` already reads one fixed pair
over error courses drawn by chance. This module reads ensembles of two kinds over a course of
independent steps (`Typicality.courses`): of **webs**, where the law itself depends on the course,
each step keeping a link or not; and, as the case of a constant law, of **starts** on one fixed web,
each step setting a formation's start. The correlation laws (`ensemble_correlate`,
`kept_correlate`) hold under every product weighting of `Correlation`; the share laws, the windows
and the tails use one weight `p : q` for every step (`Typicality.weight`), and the witnesses
`p = q = 1`. The first two bullets below hold for both kinds; the kept-link webs are of the first
kind; the triad and the threshold window are of the second.

* **Events read off an orbit are rising where the law rises with the course**
  (`orbit_event_rising`). Let configurations be ordered by a transitive relation, let each course's
  law keep the order, let the law of a higher course give at least what the law of a lower one
  gives from the same configuration, let starts rise with the course, and let a reading be upward
  in the order. Then the reading at any step is a rising event of the course (`Correlation.Rising`).
  The proof calls `Lasting.below_orbit`, the comparison of a growth with a monotone map's orbit. A
  fixed web with random starts is the case of a constant law (`fixed_web_event_rising`, through
  `Lasting.orbit_mono`).
* **Holdings cluster, and so do withholdings** (`ensemble_correlate`), under every product
  weighting, so each step may keep its link with its own weight: a composition of
  `orbit_event_rising` with `Correlation.ProductWeighting.harris` and `harris_falling`. **Each
  holding's share rises with the kept share** (`ensemble_share_mono`), one weight for every step: a
  composition with `Correlation.rising_share_mono`.
* **Webs with kept links** (`keptThreshold`). A formation gives at the next step where it gave, or
  where at least `k a` of its waits gave through links the course keeps. With every `k a = 1` the
  formations that give at step `t` are exactly those reached from the start by a chain of at most
  `t` kept links (`kept_reach`, to the chain predicate `KeptReach`). On a web whose formations are
  listed in `all`, reach by a chain of any length is reach within `all.length` links
  (`kept_reach_within`, the stock `Iteration.iter_within_length` with the decidedness that the
  Boolean law supplies), so a formation is connected to the start along kept links exactly where it
  gives at step `all.length` (`kept_connected`). So connection events are among its events, and they
  are positively correlated (`kept_correlate` at that step, under every product weighting: links of
  different reliabilities) and their share is nondecreasing in the kept share (`kept_share_mono`),
  for every finite web: Harris's use of his inequality in percolation. A shared
  link makes the correlation strict (`Witness.shared_link_correlates`: on links source–hub,
  hub–left and hub–right, kept with `p = q = 1`, reaching the left and reaching the right by step 2
  have `2 · 2 = 4 < 1 · 8 = 8`).
* **A cascade makes correlation out of independent starts** (`Witness.cascade_manufactures_correlation`).
  The triad of the thresholds-of-waiting record (`Tolerance.Triad`, tolerance `0`), with each
  formation's start an independent step at `p = q = 1`, read through the Boolean form of the
  tolerating law (`toleratingB`, tied to `Tolerance.tolerating`'s course by `toleratingB_course`):
  the first two formations are independent at the start (`16 = 16`) and strictly correlated one
  step later (`4 < 8`). At step 2 the two events are one event (checked), so step 1 is the case
  that is not self-correlation.
* **A threshold window of one tolerating formation** (`threshold_above`, `threshold_below`). A
  formation waiting once on each of `n` other formations whose starts are independent steps,
  tolerating `f` withholdings (`hubGives`), withholds on at most `n·p·q / m²` of the whole weight
  once its tolerance is above the expected number of withholdings by a margin
  (`q·n + m ≤ (p + q)·(f + 1)`), and gives on at most that share once its tolerance is below it by
  the margin (`(p + q)·f + m ≤ q·n`). These are the stock Chebyshev windows
  `ConditionalWeights.fallsTo_bound` and `deviates_bound` read on the formation's event through one
  inclusion each; what is new is that the formation's count of withholdings is the course's count
  of zeros (`hub_count`). The formation reaches `Tolerance.tolerating` through the definition of
  `toleratingB` (`toleratingB_iff`), not through a further proof. Read with the margin `m` of order
  `√n`, the window in `f / n` narrows like `1/√n`; that reading varies `n` and is not a statement
  here. Both sides also have the stock exponential tail `Typicality.concentrated`, read on the
  formation's events for every tolerance (`gives_tail`; `withholds_tail`, through flipping every
  step, `mass_flip`). Row WD's Condorcet jury (`JudgingTogether.jury_vanishes`, `jury_tail`, on
  its branch) is the majority case; it is cited, not reproved. This is a window for one formation;
  it says nothing of a threshold for a whole web.

What is not here: a giant component, a critical probability on a lattice, the narrowing window of
every symmetric monotone property (Friedgut–Kalai), and size scaling. In the crosswalk's terms,
percolation is carried in part: positive association of connection events (`kept_connected` with
`kept_correlate`) and monotonicity in the
kept share, for every finite web.
-/

namespace Becoming
namespace WebEnsembles

open Typicality ConditionalWeights Correlation

/-! ## Events read off an orbit -/

/-- **An event read off an orbit rises with the course where the law does.** For a transitive
order on configurations, laws `g w` that each keep the order (`mono`), a law of a higher course
giving at least what a lower one gives from each configuration (`more`), starts rising with the
course (`starts`) and an upward reading (`upward`), the reading at step `t` is a rising event.
Through `Lasting.below_orbit`. -/
theorem orbit_event_rising {V : Type} {rel : V → V → Prop}
    (trans : ∀ a b c, rel a b → rel b c → rel a c) {g : List Bool → V → V}
    (mono : ∀ w a b, rel a b → rel (g w a) (g w b))
    (more : ∀ w w', Below w w' → ∀ a, rel (g w a) (g w' a))
    {start : List Bool → V} (starts : ∀ w w', Below w w' → rel (start w) (start w'))
    {read : V → Bool} (upward : ∀ a b, rel a b → read a = true → read b = true) (t : Nat) :
    Rising (fun w => read (Law.orbit (g w) (start w) t)) :=
  fun w w' below holds =>
    upward _ _ (Lasting.below_orbit trans (mono w') (x := Law.orbit (g w) (start w))
      (starts w w' below) (fun n => more w w' below (Law.orbit (g w) (start w) n)) t) holds

/-- **One fixed law, starts rising with the course.** The case of `orbit_event_rising` with a
constant law, through `Lasting.orbit_mono`, with no transitivity needed. -/
theorem fixed_web_event_rising {V : Type} {rel : V → V → Prop} {g : V → V}
    (mono : ∀ a b, rel a b → rel (g a) (g b)) {start : List Bool → V}
    (starts : ∀ w w', Below w w' → rel (start w) (start w')) {read : V → Bool}
    (upward : ∀ a b, rel a b → read a = true → read b = true) (t : Nat) :
    Rising (fun w => read (Law.orbit g (start w) t)) :=
  fun w w' below holds => upward _ _ (Lasting.orbit_mono mono (starts w w' below) t) holds

/-- **Holdings cluster, and so do withholdings.** Under the premises of `orbit_event_rising`, and
under every product weighting of the courses (`Correlation.ProductWeighting`; one weight `p : q` for
every step is `weight_product p q`, whose whole is `(p + q) ^ n`), two upward readings at any steps
are positively correlated, and so are their withholdings: a composition of `orbit_event_rising`
with `ProductWeighting.harris` and, for the complements, `ProductWeighting.harris_falling`. -/
theorem ensemble_correlate {V : Type} {rel : V → V → Prop}
    (trans : ∀ a b c, rel a b → rel b c → rel a c) {g : List Bool → V → V}
    (mono : ∀ w a b, rel a b → rel (g w a) (g w b))
    (more : ∀ w w', Below w w' → ∀ a, rel (g w a) (g w' a))
    {start : List Bool → V} (starts : ∀ w w', Below w w' → rel (start w) (start w'))
    {read₁ read₂ : V → Bool} (up₁ : ∀ a b, rel a b → read₁ a = true → read₁ b = true)
    (up₂ : ∀ a b, rel a b → read₂ a = true → read₂ b = true)
    {W : List Bool → Nat} {P Q T : Nat → Nat} (h : ProductWeighting W P Q T) (t₁ t₂ n : Nat) :
    mass (Typicality.courses n) W (fun w => read₁ (Law.orbit (g w) (start w) t₁)) *
        mass (Typicality.courses n) W (fun w => read₂ (Law.orbit (g w) (start w) t₂)) ≤
      mass (Typicality.courses n) W
          (fun w => read₁ (Law.orbit (g w) (start w) t₁) && read₂ (Law.orbit (g w) (start w) t₂)) *
        T n ∧
    mass (Typicality.courses n) W (fun w => !read₁ (Law.orbit (g w) (start w) t₁)) *
        mass (Typicality.courses n) W (fun w => !read₂ (Law.orbit (g w) (start w) t₂)) ≤
      mass (Typicality.courses n) W
          (fun w => !read₁ (Law.orbit (g w) (start w) t₁) && !read₂ (Law.orbit (g w) (start w) t₂)) *
        T n :=
  ⟨h.harris (orbit_event_rising trans mono more starts up₁ t₁)
      (orbit_event_rising trans mono more starts up₂ t₂) n,
   h.harris_falling (orbit_event_rising trans mono more starts up₁ t₁).not
      (orbit_event_rising trans mono more starts up₂ t₂).not n⟩

/-- **Each holding's share rises with the kept share.** Under the premises of
`orbit_event_rising`, where `p : q ≤ p' : q'` as ratios, an upward reading's share under `p' : q'`
is at least its share under `p : q`: a composition of `orbit_event_rising` with
`Correlation.rising_share_mono`, read as shares through `ConditionalWeights.whole_typical`. -/
theorem ensemble_share_mono {V : Type} {rel : V → V → Prop}
    (trans : ∀ a b c, rel a b → rel b c → rel a c) {g : List Bool → V → V}
    (mono : ∀ w a b, rel a b → rel (g w a) (g w b))
    (more : ∀ w w', Below w w' → ∀ a, rel (g w a) (g w' a))
    {start : List Bool → V} (starts : ∀ w w', Below w w' → rel (start w) (start w'))
    {read : V → Bool} (upward : ∀ a b, rel a b → read a = true → read b = true) (t : Nat)
    {p q p' q' : Nat} (order : p * q' ≤ p' * q) (n : Nat) :
    (share (Typicality.courses n) (weight p q) (fun w => read (Law.orbit (g w) (start w) t))).le
      (share (Typicality.courses n) (weight p' q') (fun w => read (Law.orbit (g w) (start w) t))) :=
  show mass (Typicality.courses n) (weight p q) (fun w => read (Law.orbit (g w) (start w) t)) *
        mass (Typicality.courses n) (weight p' q') (fun _ => true) ≤
      mass (Typicality.courses n) (weight p' q') (fun w => read (Law.orbit (g w) (start w) t)) *
        mass (Typicality.courses n) (weight p q) (fun _ => true) by
  rw [whole_typical, whole_typical]
  exact rising_share_mono order (orbit_event_rising trans mono more starts upward t) n

/-! ## Webs with kept links -/

/-- The number of members of a list passing a test is monotone in the test. -/
theorem countTrue_mono {β : Type} {f f' : β → Bool} (sub : ∀ x, f x = true → f' x = true) :
    ∀ l : List β, Tolerance.countTrue f l ≤ Tolerance.countTrue f' l
  | [] => Nat.le_refl 0
  | b :: l => by
    show (bif f b then Tolerance.countTrue f l + 1 else Tolerance.countTrue f l) ≤
      (bif f' b then Tolerance.countTrue f' l + 1 else Tolerance.countTrue f' l)
    have ih := countTrue_mono sub l
    cases hb : f b with
    | true => rw [sub b hb]; exact Nat.succ_le_succ ih
    | false => cases f' b with
      | true => exact Nat.le_succ_of_le ih
      | false => exact ih

/-- A count never falls when the list grows by one member. -/
theorem countTrue_le_cons {β : Type} (f : β → Bool) (y : β) (l : List β) :
    Tolerance.countTrue f l ≤ Tolerance.countTrue f (y :: l) := by
  show Tolerance.countTrue f l ≤
    (bif f y then Tolerance.countTrue f l + 1 else Tolerance.countTrue f l)
  cases f y with
  | true => exact Nat.le_succ _
  | false => exact Nat.le_refl _

/-- A member passing the test is counted. -/
theorem one_le_countTrue {β : Type} {f : β → Bool} {x : β} :
    ∀ {l : List β}, x ∈ l → f x = true → 1 ≤ Tolerance.countTrue f l
  | _ :: l, .head _, hx => by
    show 1 ≤ (bif f x then Tolerance.countTrue f l + 1 else Tolerance.countTrue f l)
    rw [hx]
    exact Nat.succ_le_succ (Nat.zero_le _)
  | y :: _, .tail _ m, hx => Nat.le_trans (one_le_countTrue m hx) (countTrue_le_cons f y _)

/-- What is counted is a member passing the test. -/
theorem exists_of_countTrue {β : Type} {f : β → Bool} :
    ∀ {l : List β}, 1 ≤ Tolerance.countTrue f l → ∃ x, x ∈ l ∧ f x = true
  | [], pos => absurd pos (Nat.not_succ_le_zero 0)
  | y :: l, pos => by
    cases hy : f y with
    | true => exact ⟨y, .head l, hy⟩
    | false =>
      have same : Tolerance.countTrue f (y :: l) = Tolerance.countTrue f l := by
        show (bif f y then Tolerance.countTrue f l + 1 else Tolerance.countTrue f l) = _
        rw [hy]
        rfl
      match exists_of_countTrue (Nat.le_trans pos (Nat.le_of_eq same)) with
      | ⟨x, m, hx⟩ => exact ⟨x, .tail y m, hx⟩

/-- **A formation on a web whose links are kept by the course.** Each formation `a` lists its
waits as pairs of a formation and the position of the course that keeps the link (`ups a`, read by
`Correlation.entry`, counted from the latest step). Under `keptThreshold k ups w` a formation gives
at the next step where it gave, or where at least `k a` of its waits gave through links that `w`
keeps. With every `k a = 1` this is reach along kept links (`kept_reach`). -/
def keptThreshold {α : Type} (k : α → Nat) (ups : α → List (α × Nat)) (w : List Bool)
    (s : α → Bool) (a : α) : Bool :=
  s a || Nat.ble (k a) (Tolerance.countTrue (fun e => entry w e.2 && s e.1) (ups a))

/-- More giving now gives at least as much giving next, on each web. -/
theorem keptThreshold_mono {α : Type} (k : α → Nat) (ups : α → List (α × Nat)) (w : List Bool)
    (s s' : α → Bool) (sub : ∀ a, s a = true → s' a = true) (a : α)
    (gives : keptThreshold k ups w s a = true) : keptThreshold k ups w s' a = true :=
  match ListTests.or_cases gives with
  | .inl gave => ListTests.or_left _ (sub a gave)
  | .inr enough => ListTests.or_right _ (Nat.ble_eq_true_of_le (Nat.le_trans
      (Nat.le_of_ble_eq_true enough)
      (countTrue_mono (fun e both => bool_and_true (bool_of_and_true both).1
        (sub e.1 (bool_of_and_true both).2)) (ups a))))

/-- A web keeping more links gives at least as much from the same configuration. -/
theorem keptThreshold_more {α : Type} (k : α → Nat) (ups : α → List (α × Nat))
    {w w' : List Bool} (below : Below w w') (s : α → Bool) (a : α)
    (gives : keptThreshold k ups w s a = true) : keptThreshold k ups w' s a = true :=
  match ListTests.or_cases gives with
  | .inl gave => ListTests.or_left _ gave
  | .inr enough => ListTests.or_right _ (Nat.ble_eq_true_of_le (Nat.le_trans
      (Nat.le_of_ble_eq_true enough)
      (countTrue_mono (fun e both => bool_and_true (entry_rises below e.2 (bool_of_and_true both).1)
        (bool_of_and_true both).2) (ups a))))

/-- **Reach along kept links within `t` steps.** `KeptReach ups w s₀ t b`: formation `b` gives at
the start, or is reached from a formation that does by a chain of at most `t` links, each listed
among the waits of the formation it leads to (`(a, i) ∈ ups b`) and kept by the course
(`entry w i = true`). -/
inductive KeptReach {α : Type} (ups : α → List (α × Nat)) (w : List Bool) (s₀ : α → Bool) :
    Nat → α → Prop
  | start {b : α} : s₀ b = true → KeptReach ups w s₀ 0 b
  | stay {t : Nat} {b : α} : KeptReach ups w s₀ t b → KeptReach ups w s₀ (t + 1) b
  | link {t : Nat} {a b : α} {i : Nat} : KeptReach ups w s₀ t a → (a, i) ∈ ups b →
      entry w i = true → KeptReach ups w s₀ (t + 1) b

/-- What is reached along kept links within `t` steps gives at step `t` under every threshold `1`. -/
theorem reach_gives {α : Type} {ups : α → List (α × Nat)} {w : List Bool} {s₀ : α → Bool}
    {t : Nat} {b : α} (reached : KeptReach ups w s₀ t b) :
    Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ t b = true := by
  induction reached with
  | start h => exact h
  | stay _ ih => exact ListTests.or_left _ ih
  | link _ mem kept ih =>
    exact ListTests.or_right _ (Nat.ble_eq_true_of_le (one_le_countTrue mem (bool_and_true kept ih)))

/-- **With every threshold `1`, giving is reach along kept links.** At every step `t`, formation
`b` gives under `keptThreshold (fun _ => 1) ups w` from the start `s₀` exactly where it is reached
from the start by a chain of at most `t` kept links. -/
theorem kept_reach {α : Type} (ups : α → List (α × Nat)) (w : List Bool) (s₀ : α → Bool) :
    ∀ t b, Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ t b = true ↔ KeptReach ups w s₀ t b
  | 0, _ => ⟨fun h => .start h, reach_gives⟩
  | t + 1, b =>
    ⟨fun gives => match ListTests.or_cases gives with
      | .inl gave => .stay ((kept_reach ups w s₀ t b).mp gave)
      | .inr enough => match exists_of_countTrue (Nat.le_of_ble_eq_true enough) with
        | ⟨e, mem, both⟩ =>
          .link ((kept_reach ups w s₀ t e.1).mp (bool_of_and_true both).2) mem
            (bool_of_and_true both).1,
     reach_gives⟩

/-- The step of reach along kept links, on predicates of formations: `b` is reached where it was,
or where one of its waits `a` was reached through a link the course keeps. -/
abbrev keptStep {α : Type} (ups : α → List (α × Nat)) (w : List Bool) (X : α → Prop) (b : α) :
    Prop :=
  X b ∨ ∃ a i, (a, i) ∈ ups b ∧ entry w i = true ∧ X a

/-- Reach along kept links within `t` steps is the `t`-th predicate iterate (`Iteration.iter`) of
`keptStep` from the start. -/
theorem keptReach_iter {α : Type} {ups : α → List (α × Nat)} {w : List Bool} {s₀ : α → Bool}
    {t : Nat} {b : α} (reached : KeptReach ups w s₀ t b) :
    Iteration.iter (keptStep ups w) (fun a => s₀ a = true) t b := by
  induction reached with
  | start h => exact h
  | stay _ ih => exact Or.inl ih
  | link _ mem kept ih => exact Or.inr ⟨_, _, mem, kept, ih⟩

/-- The converse of `keptReach_iter`. -/
theorem iter_keptReach {α : Type} {ups : α → List (α × Nat)} {w : List Bool} {s₀ : α → Bool} :
    ∀ t b, Iteration.iter (keptStep ups w) (fun a => s₀ a = true) t b → KeptReach ups w s₀ t b
  | 0, _, h => .start h
  | t + 1, b, h =>
    match (h : keptStep ups w (Iteration.iter (keptStep ups w) (fun a => s₀ a = true) t) b) with
    | .inl here => .stay (iter_keptReach t b here)
    | .inr ⟨_, _, mem, kept, there⟩ => .link (iter_keptReach t _ there) mem kept

/-- **Reach by a chain of any length is reach within as many links as there are formations.** On a
web whose formations are all listed in `all`, a formation reached from the start along kept links
by a chain of any length is reached by one of at most `all.length` links. The proof calls the stock
`Iteration.iter_within_length` on `keptStep`, whose commutation premise comes from
`Iteration.commutes_false` and from the decidedness of reach within `all.length` links, which is
whether the formation gives under the Boolean law (`kept_reach`). Without such decidedness the
shortening of a rising iteration can need excluded middle (`Iteration.singleton_rise_needs_em`). -/
theorem kept_reach_within {α : Type} (ups : α → List (α × Nat)) (w : List Bool) (s₀ : α → Bool)
    {all : List α} (every : ∀ a, a ∈ all) {t : Nat} {b : α} (reached : KeptReach ups w s₀ t b) :
    KeptReach ups w s₀ all.length b :=
  have mono : Iteration.MonotoneStep (keptStep ups w) := fun sub _ h =>
    match h with
    | .inl here => .inl (sub _ here)
    | .inr ⟨a, i, mem, kept, there⟩ => .inr ⟨a, i, mem, kept, sub a there⟩
  have decided : Decided (Iteration.iter (keptStep ups w) (fun a => s₀ a = true) all.length b) :=
    match h : Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ all.length b with
    | true => .inl (keptReach_iter ((kept_reach ups w s₀ all.length b).mp h))
    | false => .inr fun it => Bool.noConfusion (h.symm.trans
        ((kept_reach ups w s₀ all.length b).mpr (iter_keptReach all.length b it)))
  have comm : Iteration.CommutesWithImplication (keptStep ups w)
      (Iteration.iter (keptStep ups w) (fun a => s₀ a = true) all.length b) :=
    fun W z inner outer => match decided with
      | .inl holds => holds
      | .inr fails =>
        (Iteration.commutes_false (mono := mono) (every := every) W z
          (mono (X := fun t => (W t → Iteration.iter (keptStep ups w) (fun a => s₀ a = true)
              all.length b) → Iteration.iter (keptStep ups w) (fun a => s₀ a = true) all.length b)
            (Y := fun t => (W t → False) → False)
            (fun _ h nw => fails (h fun x => (nw x).elim)) z inner)
          (fun step => fails (outer step))).elim
  iter_keptReach all.length b
    (Iteration.iter_within_length (mono := mono) (start := fun _ here => Or.inl here)
      (comm := comm) (within := fun x _ => every x) t (keptReach_iter reached))

/-- **Connection along kept links is giving at step `all.length`.** On a web whose formations are
all listed in `all`, with every threshold `1`, formation `b` is connected to the start along kept
links (reached by some chain of kept links) exactly where it gives at step `all.length` under
`keptThreshold`. So the connection event of `b` is that Boolean event of the course, and
`kept_correlate` and `kept_share_mono` at step `all.length` are laws of connection events. -/
theorem kept_connected {α : Type} (ups : α → List (α × Nat)) (w : List Bool) (s₀ : α → Bool)
    {all : List α} (every : ∀ a, a ∈ all) (b : α) :
    (∃ t, KeptReach ups w s₀ t b) ↔
      Law.orbit (keptThreshold (fun _ => 1) ups w) s₀ all.length b = true :=
  ⟨fun ⟨_, reached⟩ => (kept_reach ups w s₀ all.length b).mpr
      (kept_reach_within ups w s₀ every reached),
   fun gives => ⟨all.length, (kept_reach ups w s₀ all.length b).mp gives⟩⟩

/-- **Events of webs with kept links are positively correlated.** For every finite web of
formations with thresholds `k`, links kept by the steps of the course, a fixed start, and every
product weighting of the courses (so links may differ in reliability; on courses of `n` steps the
link read at position `i` is step `n - 1 - i` of the weighting), the events that formation `b`
gives at step `t₁` and that formation `c` gives at step `t₂` have
`mass (b) · mass (c) ≤ mass (b ∧ c) · T n`: `ensemble_correlate` at `keptThreshold`. With every
`k = 1` these are the events that `b` and `c` are reached from the start along kept links within
`t₁` and `t₂` steps (`kept_reach`); at `t₁ = t₂ = all.length`, for a list `all` of every formation,
they are the events that `b` and `c` are connected to the start (`kept_connected`). -/
theorem kept_correlate {α : Type} (k : α → Nat) (ups : α → List (α × Nat)) (s₀ : α → Bool)
    (b c : α) {W : List Bool → Nat} {P Q T : Nat → Nat} (h : ProductWeighting W P Q T)
    (t₁ t₂ n : Nat) :
    mass (Typicality.courses n) W (fun w => Law.orbit (keptThreshold k ups w) s₀ t₁ b) *
        mass (Typicality.courses n) W (fun w => Law.orbit (keptThreshold k ups w) s₀ t₂ c) ≤
      mass (Typicality.courses n) W
          (fun w => Law.orbit (keptThreshold k ups w) s₀ t₁ b &&
            Law.orbit (keptThreshold k ups w) s₀ t₂ c) * T n :=
  (ensemble_correlate (rel := fun s s' : α → Bool => ∀ a, s a = true → s' a = true)
    (g := keptThreshold k ups) (start := fun _ => s₀)
    (read₁ := fun s => s b) (read₂ := fun s => s c)
    (fun _ _ _ ab bc a h => bc a (ab a h))
    (fun w s s' sub a => keptThreshold_mono k ups w s s' sub a)
    (fun _ _ below s a => keptThreshold_more k ups below s a)
    (fun _ _ _ _ h => h) (fun _ _ sub h => sub b h) (fun _ _ sub h => sub c h) h t₁ t₂ n).1

/-- **Their share is nondecreasing in the kept share**: `ensemble_share_mono` at `keptThreshold`.
Where `p : q ≤ p' : q'`, the share of the courses on which formation `b` gives at step `t` is at
least as large under `p' : q'`. -/
theorem kept_share_mono {α : Type} (k : α → Nat) (ups : α → List (α × Nat)) (s₀ : α → Bool)
    (b : α) (t : Nat) {p q p' q' : Nat} (order : p * q' ≤ p' * q) (n : Nat) :
    (share (Typicality.courses n) (weight p q) (fun w => Law.orbit (keptThreshold k ups w) s₀ t b)).le
      (share (Typicality.courses n) (weight p' q')
        (fun w => Law.orbit (keptThreshold k ups w) s₀ t b)) :=
  ensemble_share_mono (rel := fun s s' : α → Bool => ∀ a, s a = true → s' a = true)
    (g := keptThreshold k ups) (start := fun _ => s₀) (read := fun s => s b)
    (fun _ _ _ ab bc a h => bc a (ab a h))
    (fun w s s' sub a => keptThreshold_mono k ups w s s' sub a)
    (fun _ _ below s a => keptThreshold_more k ups below s a)
    (fun _ _ _ _ h => h) (fun _ _ sub h => sub b h) t order n

/-! ## The tolerating law, read in truth values -/

/-- The tolerating law of `Tolerance` on configurations of truth values: a formation gives at the
next step where at most `tol a` of what it waits on withheld. -/
def toleratingB {α : Type} (tol : α → Nat) (ups : α → List α) (s : α → Bool) (a : α) : Bool :=
  Nat.ble (Tolerance.countTrue (fun b => !s b) (ups a)) (tol a)

/-- `toleratingB` is `Tolerance.tolerating` (through `Tolerance.allBut_iff_count`). -/
theorem toleratingB_iff {α : Type} {tol : α → Nat} {ups : α → List α} {s : α → Bool} {a : α} :
    toleratingB tol ups s a = true ↔ Tolerance.tolerating tol ups (fun b => s b = true) a :=
  ⟨fun h => (Tolerance.allBut_iff_count s (tol a) (ups a)).mpr (Nat.le_of_ble_eq_true h),
   fun h => Nat.ble_eq_true_of_le ((Tolerance.allBut_iff_count s (tol a) (ups a)).mp h)⟩

/-- The course of `toleratingB` is the course of `Tolerance.tolerating`, at every step. -/
theorem toleratingB_course {α : Type} (tol : α → Nat) (ups : α → List α) (s : α → Bool) :
    ∀ t a, (Law.run (Tolerance.tolerating tol ups) (fun b => s b = true)).state t a ↔
      Law.orbit (toleratingB tol ups) s t a = true
  | 0, _ => Iff.rfl
  | t + 1, _ =>
    ⟨fun h => toleratingB_iff.mpr
        (Tolerance.AllBut.mono_set (fun b => (toleratingB_course tol ups s t b).mp) h),
     fun h => Tolerance.AllBut.mono_set (fun b => (toleratingB_course tol ups s t b).mpr)
        (toleratingB_iff.mp h)⟩

/-- `toleratingB` keeps inclusion: `Tolerance.tolerating_keeps` through `toleratingB_iff`. -/
theorem toleratingB_mono {α : Type} (tol : α → Nat) (ups : α → List α) :
    ∀ s s' : α → Bool, (∀ a, s a = true → s' a = true) →
      ∀ a, toleratingB tol ups s a = true → toleratingB tol ups s' a = true :=
  fun s s' sub a gives => toleratingB_iff.mpr
    (Tolerance.tolerating_keeps tol ups (fun b => s b = true) (fun b => s' b = true) sub a
      (toleratingB_iff.mp gives))

/-! ## A threshold window of one tolerating formation -/

/-- Counting a test over the positions `0, …, n` is counting it at `0` and, shifted by one, over
`0, …, n - 1`. -/
theorem count_upto_succ (f : Nat → Bool) : ∀ n,
    Tolerance.countTrue f (Undecided.upto (n + 1)) =
      Tolerance.countTrue (fun i => f (i + 1)) (Undecided.upto n) + (bif f 0 then 1 else 0)
  | 0 => by
    show (bif f 0 then 0 + 1 else 0) = 0 + (bif f 0 then 1 else 0)
    cases f 0 with
    | false => rfl
    | true => rfl
  | n + 1 => by
    show (bif f (n + 1) then Tolerance.countTrue f (Undecided.upto (n + 1)) + 1
        else Tolerance.countTrue f (Undecided.upto (n + 1))) =
      (bif f (n + 1) then Tolerance.countTrue (fun i => f (i + 1)) (Undecided.upto n) + 1
        else Tolerance.countTrue (fun i => f (i + 1)) (Undecided.upto n)) + (bif f 0 then 1 else 0)
    rw [count_upto_succ f n]
    cases f (n + 1) with
    | false => rfl
    | true => exact Nat.add_right_comm _ _ _

/-- Of the positions `0, …, n - 1` of a course of `n` steps, those whose value is `false` number
its zeros. -/
theorem count_zeros : ∀ w : List Bool,
    Tolerance.countTrue (fun i => !entry w i) (Undecided.upto w.length) = zeros w
  | [] => rfl
  | b :: w =>
    (count_upto_succ (fun i => !entry (b :: w) i) w.length).trans (by
      show Tolerance.countTrue (fun i => !entry w i) (Undecided.upto w.length) +
          (bif !b then 1 else 0) = zeros (b :: w)
      rw [count_zeros w]
      cases b with
      | false => rfl
      | true => rfl)

/-- On a course of `n` steps, the positions `0, …, n - 1` with value `false` number its zeros. -/
theorem hub_count {n : Nat} {w : List Bool} (len : w.length = n) :
    Tolerance.countTrue (fun i => !entry w i) (Undecided.upto n) = zeros w :=
  (congrArg (fun k => Tolerance.countTrue (fun i => !entry w i) (Undecided.upto k)) len).symm.trans
    (count_zeros w)

/-- **A formation waiting once on each of `n` other formations, tolerating `f` withholdings.** The
formations `0, …, n - 1` start giving as the steps of the course say (`entry w`), independently;
formation `n`, which is not among them, reads `toleratingB` with tolerance `f` on all of them, and
`hubGives f n w` is whether it gives at the next step. -/
def hubGives (f n : Nat) (w : List Bool) : Bool :=
  toleratingB (fun _ => f) (fun _ => Undecided.upto n) (entry w) n

/-- On a course of `n` steps the formation gives exactly where the course has at most `f` zeros. -/
theorem hubGives_eq {f n : Nat} {w : List Bool} (len : w.length = n) :
    hubGives f n w = Nat.ble (zeros w) f :=
  congrArg (fun c => Nat.ble c f) (hub_count len)

/-- With `a` ones and `b ≥ f + 1` zeros among `n` steps, and `q·n + m ≤ (p + q)·(f + 1)`, the
level falls by the margin: `q·a + m ≤ p·b`. -/
theorem falls_arith {p q f m n a b : Nat} (above : q * n + m ≤ (p + q) * (f + 1))
    (many : f + 1 ≤ b) (sum : a + b = n) : q * a + m ≤ p * b :=
  le_of_add_le_add_right (q * b)
    (calc q * a + m + q * b = q * a + q * b + m := Nat.add_right_comm _ _ _
      _ = q * n + m := congrArg (· + m) ((Nat.mul_add q a b).symm.trans (congrArg (q * ·) sum))
      _ ≤ (p + q) * (f + 1) := above
      _ ≤ (p + q) * b := Nat.mul_le_mul_left _ many
      _ = p * b + q * b := add_mul_split p q b)

/-- With `a` ones and `b ≤ f` zeros among `n` steps, and `(p + q)·f + m ≤ q·n`, the level rises by
the margin: `p·b + m ≤ q·a`. -/
theorem rises_arith {p q f m n a b : Nat} (below : (p + q) * f + m ≤ q * n) (few : b ≤ f)
    (sum : a + b = n) : p * b + m ≤ q * a :=
  le_of_add_le_add_right (q * b)
    (calc p * b + m + q * b = p * b + q * b + m := Nat.add_right_comm _ _ _
      _ = (p + q) * b + m := congrArg (· + m) (add_mul_split p q b).symm
      _ ≤ (p + q) * f + m := Nat.add_le_add_right (Nat.mul_le_mul_left _ few) _
      _ ≤ q * n := below
      _ = q * a + q * b := (congrArg (q * ·) sum).symm.trans (Nat.mul_add q a b))

/-- **Above the window the formation seldom withholds.** Where its tolerance stands above the
expected number of withholdings by the margin `m` (`q·n + m ≤ (p + q)·(f + 1)`), the courses on
which it withholds weigh, times `m·m`, at most `n·p·q·(p + q)^n`. This is the stock
`ConditionalWeights.fallsTo_bound` read on the formation's event: each course on which it withholds
has at least `f + 1` zeros (`hubGives_eq`), so its level falls by the margin
(`ConditionalWeights.fallsTo`, `falls_arith`). -/
theorem threshold_above (p q f m n : Nat) (above : q * n + m ≤ (p + q) * (f + 1)) :
    mass (Typicality.courses n) (weight p q) (fun w => !hubGives f n w) * (m * m) ≤
      n * (p * q * (p + q) ^ n) :=
  Nat.le_trans
    (Nat.mul_le_mul_right _ (mass_mono (after := fallsTo p q m) (weight p q) fun w mem withholds =>
      have len : w.length = n := mem_courses_iff.mp mem
      have many : f + 1 ≤ zeros w :=
        match Nat.lt_or_ge f (zeros w) with
        | .inl lt => lt
        | .inr ge => Bool.noConfusion ((Nat.ble_eq_true_of_le ge).symm.trans
            ((hubGives_eq len).symm.trans (ListTests.false_of_not withholds)))
      decide_eq_true (falls_arith above many ((ones_add_zeros w).trans len))))
    (fallsTo_bound p q m n)

/-- **Below the window the formation seldom gives.** Where its tolerance stands below the expected
number of withholdings by the margin `m` (`(p + q)·f + m ≤ q·n`), the courses on which it gives
weigh, times `m·m`, at most `n·p·q·(p + q)^n`. This is the stock
`ConditionalWeights.deviates_bound` read on the formation's event: each course on which it gives has
at most `f` zeros (`hubGives_eq`), so its deviation reaches the margin
(`ConditionalWeights.deviates`, `rises_arith`). -/
theorem threshold_below (p q f m n : Nat) (below : (p + q) * f + m ≤ q * n) :
    mass (Typicality.courses n) (weight p q) (hubGives f n) * (m * m) ≤
      n * (p * q * (p + q) ^ n) :=
  Nat.le_trans
    (Nat.mul_le_mul_right _ (mass_mono (after := deviates p q m) (weight p q) fun w mem gives =>
      have len : w.length = n := mem_courses_iff.mp mem
      have few : zeros w ≤ f := Nat.le_of_ble_eq_true ((hubGives_eq len).symm.trans gives)
      ListTests.or_right _ (decide_eq_true (rises_arith below few ((ones_add_zeros w).trans len)))))
    (deviates_bound p q m n)

/-- Where `k + f ≤ n`, a course of `n` steps on which the formation gives has at least `k` ones, so
its entry is at most its entry in `Typicality.atLeast`. -/
theorem gives_atLeast {p q f k n : Nat} (enough : k + f ≤ n) {w : List Bool}
    (len : w.length = n) :
    (if hubGives f n w = true then weight p q w else 0) ≤ Typicality.atLeast p q k w :=
  match h : hubGives f n w with
  | false => Nat.zero_le _
  | true =>
    have few : zeros w ≤ f := Nat.le_of_ble_eq_true ((hubGives_eq len).symm.trans h)
    have ones_ok : k ≤ ones w :=
      le_of_add_le_add_right f (Nat.le_trans enough
        (Nat.le_trans (Nat.le_of_eq ((ones_add_zeros w).trans len).symm)
          (Nat.add_le_add_left few _)))
    show weight p q w ≤ (if k ≤ ones w then weight p q w else 0) by
      rw [if_pos ones_ok]; exact Nat.le_refl _

/-- **The giving side's exponential tail.** Where `k + f ≤ n`, every course on which the formation
gives has at least `k` ones, so for every `u ≥ v` the courses on which it gives weigh, times
`u ^ k · v ^ n`, at most `(p·u + q·v) ^ n · v ^ k`. This is the stock tilted tail
`Typicality.concentrated` read on the formation's event through one inclusion (`gives_atLeast`); it
holds for every tolerance, with no window premise. -/
theorem gives_tail (p q f k n : Nat) {u v : Nat} (le : v ≤ u) (enough : k + f ≤ n) :
    mass (Typicality.courses n) (weight p q) (hubGives f n) * (u ^ k * v ^ n) ≤
      (p * u + q * v) ^ n * v ^ k :=
  Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.le_of_eq (mass_eq_total (weight p q) (hubGives f n) (Typicality.courses n)))
      (Typicality.total_le_mem (g := Typicality.atLeast p q k) (Typicality.courses n)
        fun _ mem => gives_atLeast enough (mem_courses_iff.mp mem))))
    (Typicality.concentrated p q k n le)

/-- Flipping every step exchanges the weights of `true` and `false`. -/
theorem weight_flip (p q : Nat) : ∀ w : List Bool, weight p q (w.map not) = weight q p w
  | [] => rfl
  | true :: w => congrArg (q * ·) (weight_flip p q w)
  | false :: w => congrArg (p * ·) (weight_flip p q w)

/-- Flipping every step makes the ones the zeros. -/
theorem zeros_flip : ∀ w : List Bool, zeros (w.map not) = ones w
  | [] => rfl
  | true :: w => congrArg (· + 1) (zeros_flip w)
  | false :: w => zeros_flip w

/-- Flipping every step keeps the length. -/
theorem length_flip : ∀ w : List Bool, (w.map not).length = w.length
  | [] => rfl
  | _ :: w => congrArg (· + 1) (length_flip w)

/-- **The courses of `n` steps are closed under flipping every step**: a sum over them is the sum
of the flipped summand. -/
theorem total_flip : ∀ (n : Nat) (f : List Bool → Nat),
    total (Typicality.courses n) f = total (Typicality.courses n) (fun w => f (w.map not))
  | 0, _ => rfl
  | n + 1, f =>
    calc total (Typicality.courses (n + 1)) f
        = total (Typicality.courses n) (fun w => f (true :: w) + f (false :: w)) :=
          Typicality.total_extend f _
      _ = total (Typicality.courses n) (fun w => f (true :: w.map not) + f (false :: w.map not)) :=
          total_flip n _
      _ = total (Typicality.courses n) (fun w => f (false :: w.map not) + f (true :: w.map not)) :=
          Typicality.total_congr (fun _ => Nat.add_comm _ _) _
      _ = total (Typicality.courses (n + 1)) (fun w => f (w.map not)) :=
          (Typicality.total_extend (fun w => f (w.map not)) _).symm

/-- **Flipping every step exchanges `p` and `q`**: an event weighs under `p : q` what its flip
weighs under `q : p`. -/
theorem mass_flip (p q n : Nat) (e : List Bool → Bool) :
    mass (Typicality.courses n) (weight p q) e =
      mass (Typicality.courses n) (weight q p) (fun w => e (w.map not)) :=
  (mass_eq_total (weight p q) e _).trans ((total_flip n _).trans
    ((Typicality.total_congr (fun w => congrArg (fun c => if e (w.map not) = true then c else 0)
        (weight_flip p q w)) _).trans
      (mass_eq_total (weight q p) (fun w => e (w.map not)) _).symm))

/-- A course of `n` steps whose flip makes the formation withhold has at least `f + 1` ones. -/
theorem withholds_atLeast {p q f n : Nat} {w : List Bool} (len : w.length = n) :
    (if (!hubGives f n (w.map not)) = true then weight q p w else 0) ≤
      Typicality.atLeast q p (f + 1) w :=
  match h : hubGives f n (w.map not) with
  | true => Nat.zero_le _
  | false =>
    have many : f + 1 ≤ ones w :=
      match Nat.lt_or_ge f (ones w) with
      | .inl lt => lt
      | .inr ge => Bool.noConfusion ((Nat.ble_eq_true_of_le ge).symm.trans
          ((congrArg (fun c => Nat.ble c f) (zeros_flip w)).symm.trans
            ((hubGives_eq ((length_flip w).trans len)).symm.trans h)))
    show weight q p w ≤ (if f + 1 ≤ ones w then weight q p w else 0) by
      rw [if_pos many]; exact Nat.le_refl _

/-- **The withholding side's exponential tail.** For every `u ≥ v`, the courses on which the
formation withholds weigh, times `u ^ (f + 1) · v ^ n`, at most `(q·u + p·v) ^ n · v ^ (f + 1)`:
flipping every step (`mass_flip`) turns its at least `f + 1` zeros into ones, and the stock tilted
tail `Typicality.concentrated` at `q : p` bounds those. It holds for every tolerance, with no window
premise. -/
theorem withholds_tail (p q f n : Nat) {u v : Nat} (le : v ≤ u) :
    mass (Typicality.courses n) (weight p q) (fun w => !hubGives f n w) * (u ^ (f + 1) * v ^ n) ≤
      (q * u + p * v) ^ n * v ^ (f + 1) :=
  Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_trans
      (Nat.le_of_eq ((mass_flip p q n _).trans
        (mass_eq_total (weight q p) _ (Typicality.courses n))))
      (Typicality.total_le_mem (g := Typicality.atLeast q p (f + 1)) (Typicality.courses n)
        fun _ mem => withholds_atLeast (mem_courses_iff.mp mem))))
    (Typicality.concentrated q p (f + 1) n le)

/-! ## Witnesses -/

/-- Four formations: a source, a hub, and two leaves. -/
inductive Star where
  | source
  | hub
  | left
  | right

namespace Star

/-- Links source–hub (step 0 of the course), hub–left (step 1) and hub–right (step 2), each listed
at both of its ends. -/
def links : Star → List (Star × Nat)
  | source => [(hub, 0)]
  | hub => [(source, 0), (left, 1), (right, 2)]
  | left => [(hub, 1)]
  | right => [(hub, 2)]

/-- At the start only the source gives. -/
def atSource : Star → Bool
  | source => true
  | hub => false
  | left => false
  | right => false

end Star

/-- The triad's starts read off three steps of the course. -/
def triadStart (w : List Bool) : Tolerance.Triad → Bool
  | .first => entry w 0
  | .second => entry w 1
  | .third => entry w 2

/-- The triad's starts rise with the course. -/
theorem triadStart_rises : ∀ w w' : List Bool, Below w w' →
    ∀ a, triadStart w a = true → triadStart w' a = true
  | _, _, below, .first, h => entry_rises below 0 h
  | _, _, below, .second, h => entry_rises below 1 h
  | _, _, below, .third, h => entry_rises below 2 h

/-- Whether formation `a` of the triad gives at step `t` under tolerance `0`, from the starts read
off the course `w`. -/
def triadGives (t : Nat) (a : Tolerance.Triad) (w : List Bool) : Bool :=
  Law.orbit (toleratingB Tolerance.Triad.tol0 Tolerance.Triad.ups) (triadStart w) t a

/-- The triad's events are rising, so `Correlation.harris` applies to them: `fixed_web_event_rising`
with `toleratingB_mono`. -/
theorem triadGives_rising (t : Nat) (a : Tolerance.Triad) : Rising (triadGives t a) :=
  fixed_web_event_rising (rel := fun s s' : Tolerance.Triad → Bool => ∀ x, s x = true → s' x = true)
    (g := toleratingB Tolerance.Triad.tol0 Tolerance.Triad.ups) (start := triadStart)
    (read := fun s => s a) (toleratingB_mono _ _) triadStart_rises (fun _ _ sub h => sub a h) t

namespace Witness

/-- **A shared link makes the correlation strict.** On the star with links source–hub, hub–left and
hub–right, each kept by a step at `p = q = 1`, reach from the source (`keptThreshold` with every
threshold `1`, which is `KeptReach` by `kept_reach`): reaching the left by step 2 and reaching the
right by step 2 each hold on 2 of the 8 courses and together on 1, so `2 · 2 = 4 < 1 · 8 = 8`. -/
theorem shared_link_correlates :
    mass (Typicality.courses 3) (weight 1 1)
        (fun w => Law.orbit (keptThreshold (fun _ => 1) Star.links w) Star.atSource 2 .left) *
      mass (Typicality.courses 3) (weight 1 1)
        (fun w => Law.orbit (keptThreshold (fun _ => 1) Star.links w) Star.atSource 2 .right) <
    mass (Typicality.courses 3) (weight 1 1)
        (fun w => Law.orbit (keptThreshold (fun _ => 1) Star.links w) Star.atSource 2 .left &&
          Law.orbit (keptThreshold (fun _ => 1) Star.links w) Star.atSource 2 .right) * 2 ^ 3 := by
  decide

/-- **A cascade makes correlation out of independent starts.** In the triad under tolerance `0`
(each formation gives where both others gave), with the three starts independent steps at
`p = q = 1`: the first two formations are independent at the start (`2 · 8 = 16 = 4 · 4`) and
strictly positively correlated one step later (`2 · 2 = 4 < 1 · 8 = 8`); the Boolean course is the
course of `Tolerance.tolerating` at step 1 (`toleratingB_course`); and at step 2 the two
formations' events are one event on every course, so a strict inequality there would be the
self-correlation of one event. -/
theorem cascade_manufactures_correlation :
    mass (Typicality.courses 3) (weight 1 1) (fun w => triadGives 0 .first w && triadGives 0 .second w) *
        2 ^ 3 =
      mass (Typicality.courses 3) (weight 1 1) (triadGives 0 .first) *
        mass (Typicality.courses 3) (weight 1 1) (triadGives 0 .second) ∧
    mass (Typicality.courses 3) (weight 1 1) (triadGives 1 .first) *
        mass (Typicality.courses 3) (weight 1 1) (triadGives 1 .second) <
      mass (Typicality.courses 3) (weight 1 1)
          (fun w => triadGives 1 .first w && triadGives 1 .second w) * 2 ^ 3 ∧
    (∀ w a, ((Law.run (Tolerance.tolerating Tolerance.Triad.tol0 Tolerance.Triad.ups)
        (fun x => triadStart w x = true)).state 1 a ↔ triadGives 1 a w = true)) ∧
    (Typicality.courses 3).all (fun w => triadGives 2 .first w == triadGives 2 .second w) = true :=
  ⟨by decide, by decide, fun w a => toleratingB_course _ _ (triadStart w) 1 a, by decide⟩

end Witness

end WebEnsembles
end Becoming
