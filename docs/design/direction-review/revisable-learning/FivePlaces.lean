import Probe

/-!
Five-place instance of `Redistribution.Law` (`left`, `right`, `centre`, `a`, `b`),
all with threshold `2`, send lists `left ↦ [centre, a]`, `right ↦ [centre, b]`,
`centre ↦ [a, b]`, and outflow-only terminals `a ↦ []`, `b ↦ []`.

All reachability, short-chain uniqueness, side-grain removal, retry, and arbitrary
multi-round alternation results are derived from the general criteria in `Probe.lean`
and actual `fire` transitions without hardcoding any side policy into the dynamics.
-/

namespace Redistribution.FivePlaces
open Dao.Core.Unfolding

/-- The five sites of the experiment. -/
inductive Place where
  | left
  | right
  | centre
  | a
  | b
  deriving DecidableEq, Repr

/-- Unified redistribution law for the five places: threshold `2` everywhere,
one grain per listed recipient, and no return from `a` or `b`. -/
def fiveLaw : Law Place where
  threshold _ := 2
  send
    | .left => [.centre, .a]
    | .right => [.centre, .b]
    | .centre => [.a, .b]
    | .a => []
    | .b => []
  positive _ := by decide
  bounded p := by cases p <;> decide
  other p := by cases p <;> decide

/-- Initial resting distribution: one grain at `left` and `right`, none elsewhere. -/
def start : Field Place
  | .left => 1
  | .right => 1
  | .centre => 0
  | .a => 0
  | .b => 0

/-- The pair `(x, y)` is one of the two opposite output sides `(a, b)` or `(b, a)`. -/
def OppositeSide (x y : Place) : Prop :=
  (x = .a ∧ y = .b) ∨ (x = .b ∧ y = .a)

/-- A resting configuration armed on side `x` against opposite side `y`:
`left` and `right` are below threshold, `centre` and `x` hold `1`, and `y` holds `0`. -/
def Armed (s : Field Place) (x y : Place) : Prop :=
  OppositeSide x y ∧ s .left < 2 ∧ s .right < 2 ∧ s .centre = 1 ∧ s x = 1 ∧ s y = 0

/-- State obtained by probing `centre` and firing `centre` then `x` via `fire`. -/
abbrev afterProbe (s : Field Place) (x : Place) : Field Place :=
  fire fiveLaw (fire fiveLaw (addOne s .centre) .centre) x

/-- Expected release-word sequence for `n` successive one-grain probes at `centre`,
starting from an `Armed s x y` distribution. -/
def altWords (x y : Place) : Nat → List (List Place)
  | 0 => []
  | 1 => [[.centre, x]]
  | n + 2 => [.centre, x] :: [] :: altWords y x n

/-- End state after `n` successive one-grain probes at `centre`, computed strictly
by iterating `addOne` and `fire`. -/
def altState (s : Field Place) (x y : Place) : Nat → Field Place
  | 0 => s
  | 1 => afterProbe s x
  | n + 2 => altState (addOne (afterProbe s x) .centre) y x n

/-! ## General theorems for any `Armed` configuration -/

theorem OppositeSide.symm {x y : Place} (h : OppositeSide x y) : OppositeSide y x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem OppositeSide.ne_centre {x y : Place} (h : OppositeSide x y) :
    x ≠ .centre ∧ y ≠ .centre ∧ x ≠ y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem Armed.rest {s : Field Place} {x y : Place} (h : Armed s x y) :
    Rest fiveLaw s := by
  rcases h with ⟨hside, hL, hR, hC, hx, hy⟩
  intro p
  dsimp [Ready, fiveLaw]
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases p <;> omega

theorem Armed.ready_probe {s : Field Place} {x y : Place} (h : Armed s x y) :
    Ready fiveLaw (addOne s .centre) .centre := by
  rw [ready_addOne_self_iff]
  have hC := h.2.2.2.1
  change (2 : Int) ≤ s .centre + 1
  omega

/-- General two-step criterion applied to any `Armed s x y` state:
probing `centre` can reach `q ≠ centre` within two releases iff `q = x`. -/
theorem Armed.probeReachesTwo_iff {s : Field Place} {x y : Place} (h : Armed s x y)
    {q : Place} (hq : q ≠ .centre) :
    ProbeReachesTwo fiveLaw s .centre q ↔ q = x := by
  rw [probeReachesTwoIff h.rest hq.symm]
  rcases h with ⟨hside, hL, hR, hC, hx, hy⟩
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases q with
  | left | right =>
    exact ⟨fun ⟨_, hd⟩ => by simp [deficit, share, fiveLaw] at hd; omega, fun hEq => by cases hEq⟩
  | centre => exact False.elim (hq rfl)
  | a | b => simp [Ready, deficit, share, fiveLaw, hC, hx, hy]

theorem Armed.afterProbe_values {s : Field Place} {x y : Place} (h : Armed s x y) :
    afterProbe s x .left = s .left ∧
    afterProbe s x .right = s .right ∧
    afterProbe s x .centre = 0 ∧
    afterProbe s x x = 0 ∧
    afterProbe s x y = 1 := by
  rcases h with ⟨hside, _, _, hC, hx, hy⟩
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [afterProbe, fire, addOne, add, fiveLaw, hC, hx, hy]

theorem Armed.afterProbe_rest {s : Field Place} {x y : Place} (h : Armed s x y) :
    Rest fiveLaw (afterProbe s x) := by
  have hv := h.afterProbe_values
  rcases h with ⟨hside, hL, hR, _, _, _⟩
  intro p
  dsimp [Ready, fiveLaw]
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases p <;> omega

theorem Armed.toRest_probe {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y) :
    ToRest fiveLaw (addOne s .centre) w t ↔ w = [.centre, x] ∧ t = afterProbe s x :=
  toRest_addOne_two_iff h.rest h.ready_probe h.1.ne_centre.1
    (fun _ hq => h.probeReachesTwo_iff hq) h.afterProbe_rest

theorem Armed.trace_probe {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y) (htr : Trace (process fiveLaw) (addOne s .centre) w t) :
    (w = [] ∧ t = addOne s .centre) ∨
    (w = [.centre] ∧ t = fire fiveLaw (addOne s .centre) .centre) ∨
    (w = [.centre, x] ∧ t = afterProbe s x) :=
  trace_addOne_two h.rest h.ready_probe h.1.ne_centre.1
    (fun _ hq => h.probeReachesTwo_iff hq) h.afterProbe_rest htr

theorem Armed.other_side_not_in_probe_trace {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y) (htr : Trace (process fiveLaw) (addOne s .centre) w t) :
    y ∉ w := by
  have hne := h.1.ne_centre
  rcases h.trace_probe htr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · simp
  · simp [hne.2.1]
  · simp [hne.2.1, hne.2.2.symm]

/-- After settling at `afterProbe s x`, adding one grain at `centre` reloads into an
`Armed` configuration on the opposite side `(y, x)` (in particular at rest). -/
theorem Armed.retry_armed_swapped {s : Field Place} {x y : Place} (h : Armed s x y) :
    Armed (addOne (afterProbe s x) .centre) y x := by
  have hv := h.afterProbe_values
  have hne := h.1.ne_centre
  refine ⟨h.1.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [addOne_ne _ (by decide), hv.1]; exact h.2.1
  · rw [addOne_ne _ (by decide), hv.2.1]; exact h.2.2.1
  · rw [addOne_self, hv.2.2.1]; rfl
  · rw [addOne_ne _ hne.2.1, hv.2.2.2.2]
  · rw [addOne_ne _ hne.1, hv.2.2.2.1]

/-- The silent reload triggers no release and stays at `addOne (afterProbe s x) .centre`. -/
theorem Armed.retry_toRest {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y) :
    ToRest fiveLaw (addOne (afterProbe s x) .centre) w t ↔
      w = [] ∧ t = addOne (afterProbe s x) .centre :=
  toRest_of_rest_iff h.retry_armed_swapped.rest

/-! ## Removing the side grain without changing `centre` -/

theorem Armed.removed_same_centre {s : Field Place} {x y : Place} (h : Armed s x y) :
    add s x (-1) .centre = s .centre :=
  add_ne s h.1.ne_centre.1.symm (-1)

theorem Armed.removed_rest {s : Field Place} {x y : Place} (h : Armed s x y) :
    Rest fiveLaw (add s x (-1)) := by
  rcases h with ⟨hside, hL, hR, hC, hx, hy⟩
  intro p
  dsimp [Ready, fiveLaw]
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases p <;> simp [add] <;> omega

theorem Armed.removed_ready_probe {s : Field Place} {x y : Place} (h : Armed s x y) :
    Ready fiveLaw (addOne (add s x (-1)) .centre) .centre := by
  rw [ready_addOne_self_iff, h.removed_same_centre]
  have hC := h.2.2.2.1
  change (2 : Int) ≤ s .centre + 1
  omega

theorem Armed.removed_no_second {s : Field Place} {x y : Place} (h : Armed s x y)
    {q : Place} (hq : q ≠ .centre) :
    ¬ ProbeReachesTwo fiveLaw (add s x (-1)) .centre q := by
  rw [probeReachesTwoIff h.removed_rest hq.symm]
  rintro ⟨_, hd⟩
  rcases h with ⟨hside, hL, hR, _, hx, hy⟩
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases q with
  | centre => exact hq rfl
  | left | right => simp [deficit, share, add, fiveLaw] at hd; omega
  | a | b => simp [deficit, share, add, fiveLaw, hx, hy] at hd

theorem Armed.removed_toRest {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y) :
    ToRest fiveLaw (addOne (add s x (-1)) .centre) w t ↔
      w = [.centre] ∧ t = fire fiveLaw (addOne (add s x (-1)) .centre) .centre :=
  toRest_addOne_one_iff h.removed_rest h.removed_ready_probe
    (fun _ hq => h.removed_no_second hq)

theorem Armed.removed_trace {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y)
    (htr : Trace (process fiveLaw) (addOne (add s x (-1)) .centre) w t) :
    (w = [] ∧ t = addOne (add s x (-1)) .centre) ∨
    (w = [.centre] ∧ t = fire fiveLaw (addOne (add s x (-1)) .centre) .centre) :=
  trace_addOne_one h.removed_rest h.removed_ready_probe
    (fun _ hq => h.removed_no_second hq) htr

theorem Armed.removed_no_ab {s t : Field Place} {x y : Place} {w : List Place}
    (h : Armed s x y)
    (htr : Trace (process fiveLaw) (addOne (add s x (-1)) .centre) w t) :
    .a ∉ w ∧ .b ∉ w := by
  rcases h.removed_trace htr with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

/-! ## Arbitrary multi-round alternation by induction -/

theorem altWords_length (x y : Place) : ∀ n, (altWords x y n).length = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    simp [altWords, altWords_length y x n]

/-- Existence and quiescence of the `n`-round alternating probe sequence from any `Armed` state. -/
theorem Armed.probeRounds_exists :
    ∀ n {s : Field Place} {x y : Place}, Armed s x y →
      ProbeRounds fiveLaw .centre s (altWords x y n) (altState s x y n) ∧
        Rest fiveLaw (altState s x y n)
  | 0, _, _, _, h => ⟨.nil _, h.rest⟩
  | 1, _, _, _, h =>
    ⟨.cons (h.toRest_probe.mpr ⟨rfl, rfl⟩) (.nil _), h.afterProbe_rest⟩
  | n + 2, _, _, _, h => by
    obtain ⟨hrest_tail, hq⟩ := Armed.probeRounds_exists n h.retry_armed_swapped
    exact ⟨.cons (h.toRest_probe.mpr ⟨rfl, rfl⟩)
      (.cons (h.retry_toRest.mpr ⟨rfl, rfl⟩) hrest_tail), hq⟩

/-- Uniqueness of the entire `n`-round release transcript and end state from any `Armed` state. -/
theorem Armed.probeRounds_unique :
    ∀ n {s t : Field Place} {x y : Place} {ws : List (List Place)},
      Armed s x y →
      ProbeRounds fiveLaw .centre s ws t →
      ws.length = n →
      ws = altWords x y n ∧ t = altState s x y n ∧ Rest fiveLaw t
  | 0, s, t, x, y, ws, h, hpr, hlen => by
    cases ws with
    | nil =>
      cases hpr
      exact ⟨rfl, rfl, h.rest⟩
    | cons _ _ =>
      simp at hlen
  | 1, s, t, x, y, ws, h, hpr, hlen => by
    cases ws with
    | nil => simp at hlen
    | cons w rest =>
      cases rest with
      | nil =>
        cases hpr with
        | cons h1 htail =>
          cases htail
          obtain ⟨rfl, rfl⟩ := h.toRest_probe.mp h1
          exact ⟨rfl, rfl, h.afterProbe_rest⟩
      | cons _ _ => simp at hlen
  | n + 2, s, t, x, y, ws, h, hpr, hlen => by
    cases ws with
    | nil => simp at hlen
    | cons w₁ rest₁ =>
      cases rest₁ with
      | nil => simp at hlen
      | cons w₂ rest₂ =>
        cases hpr with
        | cons h1 hpr₁ =>
          cases hpr₁ with
          | cons h2 hpr₂ =>
            obtain ⟨rfl, rfl⟩ := h.toRest_probe.mp h1
            obtain ⟨rfl, rfl⟩ := h.retry_toRest.mp h2
            have hlen₂ : rest₂.length = n := by simpa using hlen
            obtain ⟨hws, ht, hq⟩ := Armed.probeRounds_unique n h.retry_armed_swapped hpr₂ hlen₂
            exact ⟨by simp [altWords, hws], ht, hq⟩

theorem Armed.probeRounds_iff {s t : Field Place} {x y : Place}
    {ws : List (List Place)} {n : Nat}
    (h : Armed s x y) (hlen : ws.length = n) :
    ProbeRounds fiveLaw .centre s ws t ↔
      ws = altWords x y n ∧ t = altState s x y n := by
  constructor
  · intro hpr
    obtain ⟨hws, ht, _⟩ := Armed.probeRounds_unique n h hpr hlen
    exact ⟨hws, ht⟩
  · rintro ⟨rfl, rfl⟩
    exact (Armed.probeRounds_exists n h).1

/-- After `2 * k` probes at `centre`, the system is again `Armed`, alternating side with the parity of `k`. -/
theorem Armed.altState_even_armed :
    ∀ k {s : Field Place} {x y : Place}, Armed s x y →
      (k % 2 = 0 → Armed (altState s x y (2 * k)) x y) ∧
      (k % 2 = 1 → Armed (altState s x y (2 * k)) y x)
  | 0, _, _, _, h => ⟨fun _ => h, fun hk => by omega⟩
  | k + 1, s, x, y, h => by
    have ih := Armed.altState_even_armed k h.retry_armed_swapped
    have hstep : altState s x y (2 * (k + 1)) =
        altState (addOne (afterProbe s x) .centre) y x (2 * k) := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this]
      rfl
    rw [hstep]
    constructor
    · intro hk
      exact ih.2 (by omega)
    · intro hk
      exact ih.1 (by omega)

/-- Four probes at `centre` (two opposite firings and two silent reloads) return pointwise to the initial `Armed` field. -/
theorem Armed.altState_period_four {s : Field Place} {x y : Place}
    (h : Armed s x y) (p : Place) :
    altState s x y 4 p = s p := by
  rcases h with ⟨hside, _, _, hC, hx, hy⟩
  rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases p <;>
    simp [altState, afterProbe, fire, addOne, add, fiveLaw, hC, hx, hy]

/-! ## Concrete five-place table and controls as corollaries -/

theorem start_rest : Rest fiveLaw start := by
  intro p
  unfold Ready fiveLaw start
  cases p <;> decide

theorem start_probe_not_ready : ¬ Ready fiveLaw (addOne start .centre) .centre := by
  rw [ready_addOne_self_iff]
  decide

/-- Without preparation, probing `centre` reaches no other site within two releases (via `probeReachesTwoIff`). -/
theorem unprepared_not_reaches {q : Place} (hq : q ≠ .centre) :
    ¬ ProbeReachesTwo fiveLaw start .centre q := by
  rw [probeReachesTwoIff start_rest hq.symm]
  exact fun h => start_probe_not_ready h.1

theorem unprepared_toRest {w : List Place} {t : Field Place} :
    ToRest fiveLaw (addOne start .centre) w t ↔ w = [] ∧ t = addOne start .centre :=
  toRest_addOne_zero_iff start_rest start_probe_not_ready

theorem unprepared_no_release {w : List Place} {t : Field Place}
    (htr : Trace (process fiveLaw) (addOne start .centre) w t) :
    w = [] ∧ t = addOne start .centre :=
  trace_addOne_zero start_rest start_probe_not_ready htr

/-- State after left preparation fires `left`. -/
def prepLeft : Field Place :=
  fire fiveLaw (addOne start .left) .left

/-- State after right preparation fires `right`. -/
def prepRight : Field Place :=
  fire fiveLaw (addOne start .right) .right

/-- Preparing `left` or `right` from `start` fires only that side site and settles immediately. -/
theorem prep_toRest {side : Place} (hs : side = .left ∨ side = .right)
    {w : List Place} {t : Field Place} :
    ToRest fiveLaw (addOne start side) w t ↔
      w = [side] ∧ t = fire fiveLaw (addOne start side) side := by
  refine toRest_addOne_one_iff start_rest ?_ (fun q hq => ?_)
  · rcases hs with rfl | rfl <;> (rw [ready_addOne_self_iff]; decide)
  · rw [probeReachesTwoIff start_rest hq.symm]
    rintro ⟨_, hd⟩
    rcases hs with rfl | rfl <;> cases q <;>
      first | exact hq rfl | simp [deficit, share, fiveLaw, start] at hd

theorem prepLeft_toRest {w : List Place} {t : Field Place} :
    ToRest fiveLaw (addOne start .left) w t ↔ w = [.left] ∧ t = prepLeft :=
  prep_toRest (Or.inl rfl)

theorem prepRight_toRest {w : List Place} {t : Field Place} :
    ToRest fiveLaw (addOne start .right) w t ↔ w = [.right] ∧ t = prepRight :=
  prep_toRest (Or.inr rfl)

theorem prepLeft_armed : Armed prepLeft .a .b := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem prepRight_armed : Armed prepRight .b .a := by
  refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- After equal one-grain preparations on `left` and `right`, `centre` holds the exact same stock. -/
theorem same_centre_after_prep :
    prepLeft .centre = prepRight .centre := by
  decide

/-- Yet the same one-grain probe at `centre` makes `a` and `b` reachability opposite. -/
theorem opposite_reachability_after_prep :
    ProbeReachesTwo fiveLaw prepLeft .centre .a ∧
    ¬ ProbeReachesTwo fiveLaw prepLeft .centre .b ∧
    ¬ ProbeReachesTwo fiveLaw prepRight .centre .a ∧
    ProbeReachesTwo fiveLaw prepRight .centre .b :=
  ⟨(prepLeft_armed.probeReachesTwo_iff (by decide)).mpr rfl,
   by rw [prepLeft_armed.probeReachesTwo_iff (by decide)]; decide,
   by rw [prepRight_armed.probeReachesTwo_iff (by decide)]; decide,
   (prepRight_armed.probeReachesTwo_iff (by decide)).mpr rfl⟩

/-!
All concrete single-probe, side-grain-removal, silent-reload, and repeated-probe corollaries for
the two prepared starting states follow directly from `prepLeft_armed` (`Armed prepLeft .a .b`)
and `prepRight_armed` (`Armed prepRight .b .a`) via the general `Armed.*` theorems above:
- `h.toRest_probe` / `h.removed_toRest` / `h.removed_no_ab` for the first probe and side-grain control;
- `h.retry_toRest`, `h.retry_armed_swapped`, and `h.retry_armed_swapped.toRest_probe` for silent reload
  and opposite-side second firing;
- `h.probeRounds_iff`, `h.altState_even_armed`, and `h.altState_period_four` for arbitrary `n`-round
  repeated probes (`altWords .a .b n` / `altWords .b .a n`) and period-4 return.
-/

end Redistribution.FivePlaces
