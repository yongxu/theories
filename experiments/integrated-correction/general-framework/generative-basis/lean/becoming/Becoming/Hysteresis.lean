import Becoming.DrawHistory
import Becoming.HistoryIdeals

/-!
# Hysteresis: two thresholds on the draw axis, a loop through the band between them

A family of steps `f x H` on whole-number levels, read under a draw `H`, that keeps the order of
levels (`mono`: `x ≤ y` gives `f x H ≤ f y H`) and falls as the draw rises (`lowers`: `H ≤ H'` gives
`f x H' ≤ f x H`). Within a bound `hi` on the draws, each level has two computable thresholds on the
draw axis, both by the law of exact thresholds (`RegimeMargin.leading_exact`), until now used on the
level axis only (`RegimeMargin.threshold_regime`):

* `lowKeptFrom f a hi`: the least draw at which one step keeps the level at or below `a`; where the
  step falls as the draw rises, every draw from it up to `hi` keeps it (`lowKeptFrom_exact`);
* `highLostAt f b hi`: the least draw at which one step takes the level below `b`
  (`highLostAt_exact`).

**The edge law** (`Viability.kept_below_iff`, over any parameter type, stated in `Viability` with its
one-step closure `Viability.below_closed`). Where the step keeps a transitive relation and every
admissible draw gives a step related to the step at an admissible edge, a level is kept in its
down-set under every admissible course exactly when it is in it and one step at the edge keeps it;
no reflexivity is assumed. The mirror, for up-sets, is the same theorem at the converse relation.
Its sufficiency is the certificate argument (`Viability.certificate_disturbed_iff`,
`Viability.Certificate.kernel`). `OpenComposition.scoped_substrate_margin_step` takes its one-step
certificate at the safe draw `H_safe` from `Viability.below_closed`, at the converse pointwise
order. `EndogenousTurning.safe_regime_step_viable` is not a case: it uses no order premise and never
compares the step at a draw with the step at the edge. Each premise does work: transitivity
(`Walls.trans_needed`), the edge's admissibility (`Walls.edge_needed`), the order
(`Walls.order_needed`) and the domination (`Walls.dominated_needed`); and the conjunct `rel a a`
cannot be dropped (`Walls.self_needed`).

**The band law.** Assume `mono`, `lowers` and `L ≤ U`. With `L ≤ hi`, every course of draws in
`[L, U]` from `a` stays at or below `a` exactly when `lowKeptFrom f a hi ≤ L` (`band_low_iff`).
With `U ≤ hi`, every such course from `b` stays at or above `b` exactly when `U < highLostAt f b hi`
(`band_high_iff`). Since `L ≤ U ≤ hi` gives both bounds, `band_iff_thresholds` joins the two halves.
The forward direction needs no order
(`band_low_forward`, `band_high_forward`); without the order the backward direction fails
(`Walls.order_needed`); without the fall in the draw the forward direction fails
(`Walls.lowering_needed`) and so does the backward one (`Walls.lowering_needed_back`); for
`DrawHistory.Loop.giving`, whose regime has neither (`LoopWall.regime_unordered`), both levels are
kept on a band whose threshold condition fails (`LoopWall.band_law_fails`).

**Necessity** (`rise_needs_draw_below`, `fall_needs_draw_at_least`). A level at or below `a` that is
later above it had, in between, a draw below `lowKeptFrom f a hi` (where some draw up to `hi` keeps
`a`); a level at or above `b` later below it had a draw at or above `highLostAt f b hi`. No premise
on rests is needed. On the witness they hold over every schedule (`Hump.leaving_needs`). In the
ordered regime, leaving the inflow is upward and needs a draw below a threshold at most the inflow
(`inflow_left_upward`), which sharpens `DrawHistory.leaving_needs_a_lower_draw`; the sharpening can
be strict (`Sharper.leaving_needs_zero_draw`: a threshold of one below an inflow of two).

**The loop.** Assume `mono`, `lowers` and `hi ≤ T`. Suppose the step at `Hc` keeps levels up to
`hi` within that bound, `b ≤ hi`, `f b Hc ≤ b`, and every rest at or below `b` is at or below `a`.
From any start at or below `b`, draws at least `Hc` for the first `T` steps bring the level to at
most `a` (`settles_low`). With `L ≤ hi` and `lowKeptFrom f a hi ≤ L`, draws at least `L` from
time `T` onward keep it there (`band_loop_low`).
For the high side, suppose the step at `Hr` keeps levels up to `hi` within that bound, `a ≤ hi`,
`a ≤ f a Hr`, and every rest in `[a, hi]` is at least `b`. From any start at or above `a`, draws
at most `Hr` for the first `T` steps bring the level to at least `b` (`settles_high`). With `U ≤ hi`
and `U < highLostAt f b hi`, draws at most `U` from time `T` onward keep it there (`band_loop_high`).
The two bounds keep the level on the side reached at time `T`. In `Hump.loop`, the later draw
is `2` in all three courses. From `8`, constant draw `2` keeps the level at least `8`, while
eight draws of `5` leave it at `1` thereafter. From `1`, eight draws of `0` leave it at `8`
thereafter.
This is not "the side from which the draw last left the band": a schedule that touches `Hc` briefly
need not collapse. `DrawHistory.history_decides` is the one-sided, unordered kin.

**The regime** (`regime_order`, `inflow_floor`, `regime_lowKeptFrom_iff`, `regime_highLostAt_iff`,
`underDraws_eq_history`). `RegimeMargin.step` is such a family where `z + g z` does not fall as `z`
rises (giving falls by at most one unit per unit), a weaker premise than `RegimeMargin.step_mono`'s;
its thresholds are read off giving, and `DrawHistory.underDraws` is its history.

**A witness** (`Hump`): giving `1, 2, 3, 4, 4, 3, 2, 1` from nothing to seven and nothing from eight,
on levels up to eight. As the draw rises from two to four, the middle rest (three, five, seven)
climbs to the held rest eight, and at five both are gone; the low level is kept from draw one on.
The middle rest separates the starts that go to one from those that go to eight (`Hump.basins`).
The band `[1, 4]` holds both levels, and the draws before decide which (`Hump.loop`). This is a
whole-number picture of a saddle meeting a node; nothing here is called the saddle-node theorem.
`DrawHistory.Loop.giving` is a wall on the draw axis, unrecognised until now: the draws up to four
that keep eight are `0, 2, 3`, so no loss threshold exists (`LoopWall.no_draw_threshold`, the
draw-axis mirror of `RegimeMargin.Notch.no_threshold`).

**Calibration** (`lost_draw_decided_iff_lpo`). Without a bound on the draws, deciding for every such
family whether a least draw loses a level or none does is exactly the limited principle of
omniscience: the principle of `HistoryIdeals.cut_decided_iff_lpo` (a decidable cut closed downward
has a least failure or holds throughout) read on the draw axis, proved through
`HistoryIdeals.least_true_or_below` and `Clear.or_first`. Within a bound the thresholds are computed.

**Passage** (`RegimeMargin.falls_at_most`, `RegimeMargin.regime_not_before`, `plateau_passage`). A
speed limit: where each step lowers a level at or above `b` by at most `d`, a start at least `b + d n`
is still at least `b` after `n` steps. In the regime under a draw `H`, where giving is at least `Y`
above `b`, it gives no fall below `b` while `b + (H - Y) n ≤ x` (`RegimeMargin.regime_not_before`);
`RegimeMargin.not_before` is proved as its case `Y = 0`, and `RegimeMargin.falls_within` is the other
side. The two laws are stated in `RegimeMargin`, below this module. On a window where giving stands
at `Y ≤ H` the passage time is exact (`plateau_passage`), inverse in `H - Y`. None of these is critical slowing
down before a fold, which is `SlowingDown`'s subject; the inverse square root of the quadratic normal
form is on the Mathlib side (`FoldBifurcation`).

Adjacent, not joined by proof term: `Reversal.two_rest_pushes` (`Becoming.Reversal`) bounds pulses
in the state between two rests at one fixed draw, with the same proof pattern (`rests_on_band`,
`leading_exact`, `orbit_mono`) at a fixed map; this module's subject is thresholds in the draw and
the path of the draw through them. `Regulation.relay` is a neighbour
reading only: a dead band whose rest is set by its entry.

These are laws of whole-number steps; nothing here is new as mathematics. Rule 2: that a measured
stock meets `mono`, `lowers` and the no-middle-rest premises is a recognition, not a theorem.
-/

namespace Becoming

namespace Hysteresis

universe u v

/-! ## The edge comparison, over any parameter type -/

section Edge

variable {V : Type u} {P : Type v}

/-- Under a constant schedule, the history is the orbit of the step at that draw. -/
theorem history_const (f : V → P → V) (v : V) (e : P) :
    ∀ k, Viability.history f v (fun _ => e) k = Law.orbit (fun x => f x e) v k
  | 0 => rfl
  | k + 1 => congrArg (fun x => f x e) (history_const f v e k)

/-- A history read from step `T` on is the history from where it is at `T`, under the draws from
`T` on. -/
theorem history_add (f : V → P → V) (s : V) (d : Nat → P) (T : Nat) :
    ∀ k, Viability.history f s d (T + k) =
      Viability.history f (Viability.history f s d T) (fun j => d (T + j)) k
  | 0 => rfl
  | k + 1 => congrArg (fun x => f x (d (T + k))) (history_add f s d T k)

/-- The schedule that follows `d` before step `T` and stands at `e` from `T` on. -/
def clip (d : Nat → P) (e : P) (T t : Nat) : P := if t < T then d t else e

/-- A clipped schedule leaves the history up to its step `T` as it was
(`obs_prefix_lockstep`). -/
theorem history_clip (f : V → P → V) (v : V) (d : Nat → P) (e : P) (T : Nat) :
    Viability.history f v (clip d e T) T = Viability.history f v d T :=
  obs_prefix_lockstep v f (clip d e T) d T (fun _ lt => if_pos lt)

/-- **Under admissible draws dominated by an edge, every history lies below the edge's orbit**: where
the step keeps a transitive relation and every admissible draw gives a step related to the step at
the edge `e`, a history from `v` under admissible draws stays, step by step, related to the orbit
of the edge's step from any `w` related to `v` (`Lasting.below_orbit`). -/
theorem history_below_orbit {rel : V → V → Prop} (trans : ∀ a b c, rel a b → rel b c → rel a c)
    {f : V → P → V} {adm : P → Prop} {e : P} (mono : ∀ p a b, rel a b → rel (f a p) (f b p))
    (dominated : ∀ p x, adm p → rel (f x p) (f x e)) {v w : V} (start : rel v w) {d : Nat → P}
    (admissible : ∀ t, adm (d t)) :
    ∀ n, rel (Viability.history f v d n) (Law.orbit (fun x => f x e) w n) :=
  Lasting.below_orbit (rel := rel) (g := fun x => f x e) (x := Viability.history f v d) trans
    (fun a b r => mono e a b r) start
    (fun k => dominated (d k) (Viability.history f v d k) (admissible k))

/-- The comparison of `history_below_orbit` at one step `T`, where the draws are admissible before
`T` only: the schedule clipped at `T` to the edge is admissible throughout and has the same history
up to `T`. -/
theorem history_below_orbit_upto {rel : V → V → Prop}
    (trans : ∀ a b c, rel a b → rel b c → rel a c) {f : V → P → V} {adm : P → Prop} {e : P}
    (edge : adm e) (mono : ∀ p a b, rel a b → rel (f a p) (f b p))
    (dominated : ∀ p x, adm p → rel (f x p) (f x e)) {v w : V} (start : rel v w) {d : Nat → P}
    {T : Nat} (admissible : ∀ t, t < T → adm (d t)) :
    rel (Viability.history f v d T) (Law.orbit (fun x => f x e) w T) :=
  Eq.subst (motive := fun z => rel z (Law.orbit (fun x => f x e) w T)) (history_clip f v d e T)
    (history_below_orbit trans mono dominated start (d := clip d e T)
      (fun t => (Nat.lt_or_ge t T).elim
        (fun lt => Eq.subst (motive := adm) (if_pos lt).symm (admissible t lt))
        (fun ge => Eq.subst (motive := adm) (if_neg (Nat.not_lt_of_le ge)).symm edge)) T)

/-- **The constant edge draw is the worst schedule, at every horizon.** Where the step keeps a
transitive relation `rel`, every admissible draw gives a step related to the step at an admissible
edge `e`, and `rel v v`: every history from `v` under admissible draws stays related to `θ` for its
first `n` steps exactly when the orbit of the edge's step from `v` does. A thin corollary, kept as a
helper: the forward direction is the constant schedule (`history_const`), the backward one
`Lasting.below_orbit` (through `history_below_orbit`) and transitivity, which is the comparison of
`Lasting.stays_below_iff` read along the parameter. The mirror is this theorem at the converse
relation. No theorem here calls it. -/
theorem history_below_iff_edge {rel : V → V → Prop}
    (trans : ∀ a b c, rel a b → rel b c → rel a c) {f : V → P → V} {adm : P → Prop} {e : P}
    (edge : adm e) (mono : ∀ p a b, rel a b → rel (f a p) (f b p))
    (dominated : ∀ p x, adm p → rel (f x p) (f x e)) {v θ : V} (home : rel v v) {n : Nat} :
    (∀ d : Nat → P, (∀ t, adm (d t)) → ∀ k, k ≤ n → rel (Viability.history f v d k) θ) ↔
      ∀ k, k ≤ n → rel (Law.orbit (fun x => f x e) v k) θ :=
  ⟨fun every k before => Eq.subst (motive := fun w => rel w θ) (history_const f v e k)
      (every (fun _ => e) (fun _ => edge) k before),
   fun bound _ admissible k before =>
    trans _ _ _ (history_below_orbit trans mono dominated home admissible k) (bound k before)⟩

end Edge

/-! ## Runs that come to rest -/

/-- A run of an order-keeping step that keeps the band up to `hi`, from a start up to `hi`, is at a
rest from step `hi` on (`BandRest.rests_on_band`). -/
theorem rest_from {g : Nat → Nat} {hi s T : Nat} (mono : ∀ a b, a ≤ b → g a ≤ g b)
    (keeps : ∀ y, y ≤ hi → g y ≤ hi) (high : s ≤ hi) (long : hi ≤ T) :
    g (Law.orbit g s T) = Law.orbit g s T :=
  match BandRest.rests_on_band (g := g) (hi := hi) (fun a b le _ => mono a b le) keeps high with
  | ⟨_, le, still⟩ =>
    match le_dest (Nat.le_trans le long) with
    | ⟨m, same⟩ =>
      Eq.subst (motive := fun j => g (Law.orbit g s j) = Law.orbit g s j) same.symm (still m)

/-- A run of an order-keeping step whose first step does not raise the start stays at or below it
(`BandRest.keeps_one_way` at the converse order). -/
theorem orbit_le_start {g : Nat → Nat} (mono : ∀ a b, a ≤ b → g a ≤ g b) {s : Nat}
    (first : g s ≤ s) : ∀ n, Law.orbit g s n ≤ s
  | 0 => Nat.le_refl s
  | n + 1 => Nat.le_trans
      (BandRest.keeps_one_way (rel := fun a b => b ≤ a) (g := g) (fun a b le => mono b a le) first n)
      (orbit_le_start mono first n)

/-- A run of an order-keeping step whose first step does not lower the start stays at or above it
(`BandRest.keeps_one_way`). -/
theorem start_le_orbit {g : Nat → Nat} (mono : ∀ a b, a ≤ b → g a ≤ g b) {s : Nat}
    (first : s ≤ g s) : ∀ n, s ≤ Law.orbit g s n
  | 0 => Nat.le_refl s
  | n + 1 => Nat.le_trans (start_le_orbit mono first n)
      (BandRest.keeps_one_way (rel := fun a b => a ≤ b) (g := g) mono first n)

/-- A step that keeps the band up to `hi` keeps every run from within it there. -/
theorem orbit_within {g : Nat → Nat} {hi s : Nat} (keeps : ∀ y, y ≤ hi → g y ≤ hi) (high : s ≤ hi) :
    ∀ n, Law.orbit g s n ≤ hi
  | 0 => high
  | n + 1 => keeps _ (orbit_within keeps high n)

/-- A family that keeps the band up to `hi` at every draw keeps every history from within it there. -/
theorem history_within {f : Nat → Nat → Nat} {hi : Nat} (keeps : ∀ H x, x ≤ hi → f x H ≤ hi)
    {x : Nat} (high : x ≤ hi) (Hs : Nat → Nat) : ∀ n, Viability.history f x Hs n ≤ hi
  | 0 => high
  | n + 1 => keeps (Hs n) _ (history_within keeps high Hs n)

/-! ## The two thresholds on the draw axis -/

/-- The least draw up to `hi + 1` at which one step keeps the level `a` at or below `a` (`hi + 1`
where no draw up to `hi` does): the end of the leading run of draws that lift `a`. Only where the step
falls as the draw rises does every draw from it up to `hi` keep `a` (`lowKeptFrom_exact`); without
that, a later draw may lift `a` again. -/
def lowKeptFrom (f : Nat → Nat → Nat) (a hi : Nat) : Nat :=
  RegimeMargin.leading (fun H => decide (a < f a H)) (hi + 1)

/-- The least draw up to `hi + 1` at which one step takes the level `b` below `b` (`hi + 1` where no
draw up to `hi` does): the end of the leading run of draws that hold `b`. -/
def highLostAt (f : Nat → Nat → Nat) (b hi : Nat) : Nat :=
  RegimeMargin.leading (fun H => decide (b ≤ f b H)) (hi + 1)

/-- **The draw that loses a level is exact.** Where the step falls as the draw rises, a draw up to
`hi` keeps `b` at or above `b` for one step exactly when it is below `highLostAt f b hi`: the law of
exact thresholds (`RegimeMargin.leading_exact`) on the draw axis. -/
theorem highLostAt_exact {f : Nat → Nat → Nat} (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H)
    {b hi : Nat} : ∀ H, H ≤ hi → (b ≤ f b H ↔ H < highLostAt f b hi) :=
  RegimeMargin.leading_exact (P := fun H => b ≤ f b H) (d := fun H => decide (b ≤ f b H))
    (fun H₁ H₂ _ held le => Nat.le_trans held (lowers H₁ H₂ b le))
    (fun _ _ => ⟨decide_eq_true, of_decide_eq_true⟩)

/-- **The draw that keeps a level is exact.** Where the step falls as the draw rises, a draw up to
`hi` keeps `a` at or below `a` for one step exactly when it is at least `lowKeptFrom f a hi`
(`RegimeMargin.leading_exact` on the draw axis, for the reading "one step lifts `a`"). -/
theorem lowKeptFrom_exact {f : Nat → Nat → Nat} (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H)
    {a hi : Nat} : ∀ H, H ≤ hi → (f a H ≤ a ↔ lowKeptFrom f a hi ≤ H) :=
  have lifted := RegimeMargin.leading_exact (P := fun H => a < f a H)
    (d := fun H => decide (a < f a H)) (hi := hi)
    (fun H₁ H₂ _ held le => Nat.lt_of_lt_of_le held (lowers H₁ H₂ a le))
    (fun _ _ => ⟨decide_eq_true, of_decide_eq_true⟩)
  fun H high =>
    ⟨fun kept => (Nat.lt_or_ge H (lowKeptFrom f a hi)).elim
        (fun lt => absurd ((lifted H high).mpr lt) (Nat.not_lt_of_le kept)) id,
     fun late => (Nat.lt_or_ge a (f a H)).elim
        (fun lt => absurd ((lifted H high).mp lt) (Nat.not_lt_of_le late)) id⟩

/-- `highLostAt` is at most `hi + 1`. -/
theorem highLostAt_le (f : Nat → Nat → Nat) (b hi : Nat) : highLostAt f b hi ≤ hi + 1 :=
  RegimeMargin.leading_le _ _

/-! ## Necessity: a rise needs a draw below the keep threshold, a fall a draw at or above the loss
threshold -/

/-- **A rise from a kept low level needs a draw below its keep threshold.** Where the family keeps
the order and falls as the draw rises, and some draw up to `hi` keeps `a`, a level at or below `a`
at step `T` that is above `a` at step `T + k` had, at some step from `T` to before `T + k`, a draw
below `lowKeptFrom f a hi`: found by going back from `T + k`, with draws compared at each step. No
premise on rests is used. With `lowKeptFrom_exact` one draw below the threshold lifts `a` in one
step, so the bound is attained. -/
theorem rise_needs_draw_below {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a hi : Nat} (reached : lowKeptFrom f a hi ≤ hi)
    {Hs : Nat → Nat} {x T : Nat} (low : Viability.history f x Hs T ≤ a) :
    ∀ k, a < Viability.history f x Hs (T + k) → ∃ j, j < k ∧ Hs (T + j) < lowKeptFrom f a hi
  | 0, up => absurd up (Nat.not_lt_of_le low)
  | k + 1, up =>
    match Nat.decLt (Hs (T + k)) (lowKeptFrom f a hi) with
    | isTrue lower => ⟨k, Nat.lt_succ_self k, lower⟩
    | isFalse notLower =>
      have kept : f a (Hs (T + k)) ≤ a :=
        Nat.le_trans (lowers _ _ a (Nat.ge_of_not_lt notLower))
          ((lowKeptFrom_exact lowers _ reached).mpr (Nat.le_refl _))
      have prev : a < Viability.history f x Hs (T + k) :=
        (Nat.lt_or_ge a (Viability.history f x Hs (T + k))).elim id fun atMost =>
          absurd (Nat.le_trans (mono _ _ _ atMost) kept : Viability.history f x Hs (T + (k + 1)) ≤ a)
            (Nat.not_le_of_gt up)
      match rise_needs_draw_below mono lowers reached low k prev with
      | ⟨j, lt, lower⟩ => ⟨j, Nat.lt_succ_of_lt lt, lower⟩

/-- **A fall from a held high level needs a draw at or above its loss threshold.** Where the family
keeps the order and falls as the draw rises, a level at or above `b` at step `T` that is below `b`
at step `T + k` had, at some step from `T` to before `T + k`, a draw at or above
`highLostAt f b hi`. No premise on rests is used. -/
theorem fall_needs_draw_at_least {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {b hi : Nat} {Hs : Nat → Nat} {x T : Nat}
    (high : b ≤ Viability.history f x Hs T) :
    ∀ k, Viability.history f x Hs (T + k) < b → ∃ j, j < k ∧ highLostAt f b hi ≤ Hs (T + j)
  | 0, down => absurd down (Nat.not_lt_of_le high)
  | k + 1, down =>
    match Nat.decLe (highLostAt f b hi) (Hs (T + k)) with
    | isTrue beyond => ⟨k, Nat.lt_succ_self k, beyond⟩
    | isFalse notBeyond =>
      have before : Hs (T + k) < highLostAt f b hi := Nat.gt_of_not_le notBeyond
      have kept : b ≤ f b (Hs (T + k)) :=
        (highLostAt_exact lowers _
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le before (highLostAt_le f b hi)))).mpr before
      have prev : Viability.history f x Hs (T + k) < b :=
        (Nat.lt_or_ge (Viability.history f x Hs (T + k)) b).elim id fun atLeast =>
          absurd (Nat.le_trans kept (mono _ _ _ atLeast) : b ≤ Viability.history f x Hs (T + (k + 1)))
            (Nat.not_le_of_gt down)
      match fall_needs_draw_at_least mono lowers high k prev with
      | ⟨j, lt, beyond⟩ => ⟨j, Nat.lt_succ_of_lt lt, beyond⟩

/-! ## The band law -/

/-- **The low half's forward direction needs no order.** Where the family falls as the draw rises,
`L ≤ U` and `L ≤ hi`: if `a` is kept at or below `a` under every draw in `[L, U]`, then
`lowKeptFrom f a hi ≤ L`. One step at the draw `L` keeps `a`, and `lowKeptFrom_exact`. -/
theorem band_low_forward {f : Nat → Nat → Nat} (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H)
    {a L U hi : Nat} (band : L ≤ U) (top : L ≤ hi) :
    Viability.Kernel (Viability.disturbed f (fun H => L ≤ H ∧ H ≤ U)) (fun x => x ≤ a) a →
      lowKeptFrom f a hi ≤ L :=
  fun kept => (lowKeptFrom_exact lowers (a := a) L top).mp
    (kept (f a L) (Reach.of_step (a := L) ⟨⟨Nat.le_refl L, band⟩, rfl⟩))

/-- **The high half's forward direction needs no order.** Where the family falls as the draw rises,
`L ≤ U ≤ hi`: if `b` is kept at or above `b` under every draw in `[L, U]`, then
`U < highLostAt f b hi`. One step at the draw `U` keeps `b`, and `highLostAt_exact`. -/
theorem band_high_forward {f : Nat → Nat → Nat} (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H)
    {b L U hi : Nat} (band : L ≤ U) (top : U ≤ hi) :
    Viability.Kernel (Viability.disturbed f (fun H => L ≤ H ∧ H ≤ U)) (fun x => b ≤ x) b →
      U < highLostAt f b hi :=
  fun kept => (highLostAt_exact lowers (b := b) U top).mp
    (kept (f b U) (Reach.of_step (a := U) ⟨⟨band, Nat.le_refl U⟩, rfl⟩))

/-- **The low half of the band law.** Where the family keeps the order and falls as the draw rises,
`L ≤ U` and `L ≤ hi`: the level `a` is in the invariance kernel of `{x | x ≤ a}` under every draw in
`[L, U]` exactly when `lowKeptFrom f a hi ≤ L`. `Viability.kept_below_iff` at the order with edge `L`, and
`lowKeptFrom_exact`; the forward direction is `band_low_forward`, which needs no order. -/
theorem band_low_iff {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a L U hi : Nat} (band : L ≤ U) (top : L ≤ hi) :
    Viability.Kernel (Viability.disturbed f (fun H => L ≤ H ∧ H ≤ U)) (fun x => x ≤ a) a ↔
      lowKeptFrom f a hi ≤ L :=
  have edge := Viability.kept_below_iff (rel := fun x y => x ≤ y) (fun _ _ _ => Nat.le_trans)
    (f := f) (adm := fun H => L ≤ H ∧ H ≤ U) (e := L) ⟨Nat.le_refl L, band⟩
    (fun p _ _ le => mono p _ _ le) (fun p x hp => lowers L p x hp.1) (a := a)
  have thr := lowKeptFrom_exact lowers (a := a) L top
  ⟨band_low_forward lowers band top, fun late => edge.mpr ⟨Nat.le_refl a, thr.mpr late⟩⟩

/-- **The high half of the band law.** Where the family keeps the order and falls as the draw
rises, `L ≤ U ≤ hi`: the level `b` is in the invariance kernel of `{x | b ≤ x}` under every draw in
`[L, U]` exactly when `U < highLostAt f b hi`. `Viability.kept_below_iff` at the converse order with edge `U`,
and `highLostAt_exact`; the forward direction is `band_high_forward`, which needs no order. -/
theorem band_high_iff {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {b L U hi : Nat} (band : L ≤ U) (top : U ≤ hi) :
    Viability.Kernel (Viability.disturbed f (fun H => L ≤ H ∧ H ≤ U)) (fun x => b ≤ x) b ↔
      U < highLostAt f b hi :=
  have edge := Viability.kept_below_iff (rel := fun x y => y ≤ x)
    (fun _ _ _ ab bc => Nat.le_trans bc ab)
    (f := f) (adm := fun H => L ≤ H ∧ H ≤ U) (e := U) ⟨band, Nat.le_refl U⟩
    (fun p _ _ le => mono p _ _ le) (fun p x hp => lowers p U x hp.2) (a := b)
  have thr := highLostAt_exact lowers (b := b) U top
  ⟨band_high_forward lowers band top, fun before => edge.mpr ⟨Nat.le_refl b, thr.mpr before⟩⟩

/-- **Both levels hold under every course of draws in a band exactly when the band lies between the
two thresholds**: where the family keeps the order and falls as the draw rises, and `L ≤ U ≤ hi`,
the conjunction of `band_low_iff` and `band_high_iff`. The two halves are independent: the low
threshold condition involves only `a` and `L`, the high one only `b` and `U`. The walls
`Walls.order_needed`, `Walls.lowering_needed`, `Walls.lowering_needed_back` and
`LoopWall.band_law_fails` are configurations where this fails without its premises. -/
theorem band_iff_thresholds {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a b L U hi : Nat} (band : L ≤ U) (top : U ≤ hi) :
    (Viability.Kernel (Viability.disturbed f (fun H => L ≤ H ∧ H ≤ U)) (fun x => x ≤ a) a ∧
      Viability.Kernel (Viability.disturbed f (fun H => L ≤ H ∧ H ≤ U)) (fun x => b ≤ x) b) ↔
      (lowKeptFrom f a hi ≤ L ∧ U < highLostAt f b hi) :=
  have low := band_low_iff mono lowers (a := a) band (Nat.le_trans band top)
  have high := band_high_iff mono lowers (b := b) band top
  ⟨fun ⟨kl, kh⟩ => ⟨low.mp kl, high.mp kh⟩, fun ⟨tl, th⟩ => ⟨low.mpr tl, high.mpr th⟩⟩

/-! ## The loop through the band -/

/-- **Long enough at or beyond a draw with no middle rest, the level settles low.** Where the family
keeps the order and falls as the draw rises, the step at `Hc` keeps the band up to `hi`, `b ≤ hi`,
`b` does not rise under `Hc`, and no rest of the step at `Hc` at or below `b` is above `a`: after at
least `hi` steps of draws at or beyond `Hc`, every level that started at or below `b` is at or below
`a`. The history lies below the run from `b` under `Hc` (`history_below_orbit_upto`), which falls
(`orbit_le_start`) and is at a rest from step `hi` on (`rest_from`). -/
theorem settles_low {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a b Hc hi T : Nat}
    (keeps : ∀ x, x ≤ hi → f x Hc ≤ hi) (bhi : b ≤ hi) (falls : f b Hc ≤ b)
    (noMiddle : ∀ r, r ≤ b → f r Hc = r → r ≤ a) (long : hi ≤ T) {Hs : Nat → Nat} {x : Nat}
    (hx : x ≤ b) (beyond : ∀ t, t < T → Hc ≤ Hs t) : Viability.history f x Hs T ≤ a :=
  have cmp : Viability.history f x Hs T ≤ Law.orbit (fun y => f y Hc) b T :=
    history_below_orbit_upto (rel := fun y z => y ≤ z) (fun _ _ _ => Nat.le_trans) (f := f)
      (adm := fun p => Hc ≤ p) (e := Hc) (Nat.le_refl Hc) (fun p _ _ le => mono p _ _ le)
      (fun p y hp => lowers Hc p y hp) hx beyond
  have rest := rest_from (g := fun y => f y Hc) (fun _ _ le => mono Hc _ _ le) keeps bhi long
  have below := orbit_le_start (g := fun y => f y Hc) (fun _ _ le => mono Hc _ _ le) falls T
  Nat.le_trans cmp (noMiddle _ below rest)

/-- **Long enough at or below a draw with no middle rest, the level settles high.** The mirror of
`settles_low`: where the step at `Hr` keeps the band up to `hi`, `a ≤ hi`, `a` does not fall under
`Hr`, and every rest of the step at `Hr` from `a` to `hi` is at least `b`: after at least `hi` steps of
draws at or below `Hr`, every level that started at or above `a` is at or above `b`. -/
theorem settles_high {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a b Hr hi T : Nat}
    (keeps : ∀ x, x ≤ hi → f x Hr ≤ hi) (ahi : a ≤ hi) (lifts : a ≤ f a Hr)
    (noMiddle : ∀ r, a ≤ r → r ≤ hi → f r Hr = r → b ≤ r) (long : hi ≤ T) {Hs : Nat → Nat}
    {x : Nat} (hx : a ≤ x) (below : ∀ t, t < T → Hs t ≤ Hr) : b ≤ Viability.history f x Hs T :=
  have cmp : Law.orbit (fun y => f y Hr) a T ≤ Viability.history f x Hs T :=
    history_below_orbit_upto (rel := fun y z => z ≤ y) (fun _ _ _ ab bc => Nat.le_trans bc ab) (f := f)
      (adm := fun p => p ≤ Hr) (e := Hr) (Nat.le_refl Hr) (fun p _ _ le => mono p _ _ le)
      (fun p y hp => lowers p Hr y hp) hx below
  have rest := rest_from (g := fun y => f y Hr) (fun _ _ le => mono Hr _ _ le) keeps ahi long
  have above := start_le_orbit (g := fun y => f y Hr) (fun _ _ le => mono Hr _ _ le) lifts T
  have within := orbit_within (g := fun y => f y Hr) keeps ahi T
  Nat.le_trans (noMiddle _ above within rest) cmp

/-- **The loop, low side: settled low, every later course of draws at least `L` keeps the level
low.** Under the premises of `settles_low`, with `L ≤ hi` and `lowKeptFrom f a hi ≤ L`: a level that
started at or below `b`, after at least `hi` steps of draws at or beyond `Hc` and then any draws at
least `L`, is at or below `a` at every later step. `settles_low`, then the certificate `{x | x ≤ a}`
(`Viability.below_closed`, `Viability.certificate_never_leaves`) through `history_add`. -/
theorem band_loop_low {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a b hi Hc L T : Nat}
    (keeps : ∀ x, x ≤ hi → f x Hc ≤ hi) (bhi : b ≤ hi) (falls : f b Hc ≤ b)
    (noMiddle : ∀ r, r ≤ b → f r Hc = r → r ≤ a) (long : hi ≤ T) (Lhi : L ≤ hi)
    (lowEdge : lowKeptFrom f a hi ≤ L) {Hs : Nat → Nat} {x : Nat} (hx : x ≤ b)
    (beyond : ∀ t, t < T → Hc ≤ Hs t) (after : ∀ t, T ≤ t → L ≤ Hs t) :
    ∀ k, Viability.history f x Hs (T + k) ≤ a :=
  have lowStep : f a L ≤ a := (lowKeptFrom_exact lowers L Lhi).mpr lowEdge
  fun k => Eq.subst (motive := fun z => z ≤ a) (history_add f x Hs T k).symm
    (Viability.certificate_never_leaves (f := f) (adm := fun H => L ≤ H)
      (guard := fun z => z ≤ a) (K := fun z => z ≤ a) (fun _ held => held)
      (Viability.below_closed (rel := fun y z => y ≤ z) (fun _ _ _ => Nat.le_trans) (f := f)
        (adm := fun H => L ≤ H) (e := L)
        (fun p _ _ le => mono p _ _ le) (fun p z hp => lowers L p z hp) lowStep)
      (settles_low mono lowers keeps bhi falls noMiddle long hx beyond)
      (fun j => Hs (T + j)) (fun j => after (T + j) (Nat.le_add_right T j)) k)

/-- **The loop, high side: settled high, every later course of draws at most `U` keeps the level
high.** Under the premises of `settles_high`, with `U ≤ hi` and `U < highLostAt f b hi`: a level that
started at or above `a`, after at least `hi` steps of draws at or below `Hr` and then any draws at
most `U`, is at or above `b` at every later step. -/
theorem band_loop_high {f : Nat → Nat → Nat} (mono : ∀ H x y, x ≤ y → f x H ≤ f y H)
    (lowers : ∀ H H' x, H ≤ H' → f x H' ≤ f x H) {a b hi Hr U T : Nat}
    (keeps : ∀ x, x ≤ hi → f x Hr ≤ hi) (ahi : a ≤ hi) (lifts : a ≤ f a Hr)
    (noMiddle : ∀ r, a ≤ r → r ≤ hi → f r Hr = r → b ≤ r) (long : hi ≤ T) (Uhi : U ≤ hi)
    (highEdge : U < highLostAt f b hi) {Hs : Nat → Nat} {x : Nat} (hx : a ≤ x)
    (below : ∀ t, t < T → Hs t ≤ Hr) (after : ∀ t, T ≤ t → Hs t ≤ U) :
    ∀ k, b ≤ Viability.history f x Hs (T + k) :=
  have highStep : b ≤ f b U := (highLostAt_exact lowers U Uhi).mpr highEdge
  fun k => Eq.subst (motive := fun z => b ≤ z) (history_add f x Hs T k).symm
    (Viability.certificate_never_leaves (f := f) (adm := fun H => H ≤ U)
      (guard := fun z => b ≤ z) (K := fun z => b ≤ z) (fun _ held => held)
      (Viability.below_closed (rel := fun y z => z ≤ y) (fun _ _ _ yz zw => Nat.le_trans zw yz)
        (f := f) (adm := fun H => H ≤ U) (e := U)
        (fun p _ _ le => mono p _ _ le) (fun p z hp => lowers p U z hp) highStep)
      (settles_high mono lowers keeps ahi lifts noMiddle long hx below)
      (fun j => Hs (T + j)) (fun j => after (T + j) (Nat.le_add_right T j)) k)

/-! ## The regime's step as such a family -/

/-- The regime's step (`RegimeMargin.step`), read as a family of steps of the level under a draw. -/
def regime (g : Nat → Nat) (x H : Nat) : Nat := RegimeMargin.step g H x

/-- **Where `z + g z` does not fall, the regime keeps the order and falls as the draw rises.** The
premise says giving falls by at most one unit per unit of what is left, which is weaker than
`RegimeMargin.step_mono`'s rising giving. The indexed analogue of the fall in the draw is
`OpenComposition.indexedStep_antitone_H`, under the stronger premise of rising giving. -/
theorem regime_order {g : Nat → Nat} (ordered : ∀ z z', z ≤ z' → z + g z ≤ z' + g z') :
    (∀ H x y, x ≤ y → regime g x H ≤ regime g y H) ∧
      ∀ H H' x, H ≤ H' → regime g x H' ≤ regime g x H :=
  ⟨fun H _ _ le => ordered _ _ (Nat.sub_le_sub_right le H),
   fun _ _ x le => ordered _ _ (Naturals.sub_antitone x le)⟩

/-- **The inflow is a floor.** Where `z + g z` does not fall, every step of the regime is at least the
inflow `g 0`: leaving the inflow is upward. -/
theorem inflow_floor {g : Nat → Nat} (ordered : ∀ z z', z ≤ z' → z + g z ≤ z' + g z') (H x : Nat) :
    g 0 ≤ RegimeMargin.step g H x :=
  Nat.le_trans (Nat.le_of_eq (Nat.zero_add (g 0)).symm) (ordered 0 (x - H) (Nat.zero_le _))

/-- After one step, every history of the ordered regime is at least the inflow. -/
theorem regime_history_floor {g : Nat → Nat} (ordered : ∀ z z', z ≤ z' → z + g z ≤ z' + g z')
    (Hs : Nat → Nat) (x : Nat) : ∀ n, 1 ≤ n → g 0 ≤ Viability.history (regime g) x Hs n
  | 0, pos => absurd pos (Nat.not_succ_le_zero 0)
  | n + 1, _ => inflow_floor ordered (Hs n) _

/-- One step keeps the inflow at or below itself exactly when the draw is at least the inflow, or
giving at what the draw leaves of the inflow is at most the draw. -/
theorem regime_inflow_kept_iff (g : Nat → Nat) (H : Nat) :
    RegimeMargin.step g H (g 0) ≤ g 0 ↔ (g 0 ≤ H ∨ g (g 0 - H) ≤ H) :=
  (Nat.lt_or_ge H (g 0)).elim
    (fun lt =>
      have back : g 0 - H + H = g 0 := Naturals.sub_add_cancel (Nat.le_of_lt lt)
      ⟨fun kept => .inr (Naturals.le_of_add_le_add_left
          (Eq.subst (motive := fun w => g 0 - H + g (g 0 - H) ≤ w) back.symm kept)),
       fun either => either.elim (fun le => absurd lt (Nat.not_lt_of_le le))
         (fun small => Eq.subst (motive := fun w => g 0 - H + g (g 0 - H) ≤ w) back
           (Nat.add_le_add_left small _))⟩)
    (fun le => ⟨fun _ => .inl le, fun _ => Nat.le_of_eq (DrawHistory.to_inflow le)⟩)

/-- A level `b` at least the draw is held for one step exactly when giving at what the draw leaves
meets the draw. -/
theorem regime_held_iff (g : Nat → Nat) {H b : Nat} (le : H ≤ b) :
    b ≤ RegimeMargin.step g H b ↔ H ≤ g (b - H) :=
  have back : b - H + H = b := Naturals.sub_add_cancel le
  ⟨fun held => Naturals.le_of_add_le_add_left
      (Eq.subst (motive := fun w => w ≤ b - H + g (b - H)) back.symm held),
   fun meets => Eq.subst (motive := fun w => w ≤ b - H + g (b - H)) back
      (Nat.add_le_add_left meets _)⟩

/-- **The keep threshold of the inflow, read off giving.** Where `z + g z` does not fall, a draw up
to `hi` is at or above the keep threshold of the inflow exactly when it is at least the inflow or
giving at what it leaves of the inflow is at most it. -/
theorem regime_lowKeptFrom_iff {g : Nat → Nat} (ordered : ∀ z z', z ≤ z' → z + g z ≤ z' + g z')
    {hi : Nat} : ∀ H, H ≤ hi → (lowKeptFrom (regime g) (g 0) hi ≤ H ↔ (g 0 ≤ H ∨ g (g 0 - H) ≤ H)) :=
  fun H high => (lowKeptFrom_exact (regime_order ordered).2 H high).symm.trans
    (regime_inflow_kept_iff g H)

/-- **The least draw that breaks a held level, read off giving.** Where `z + g z` does not fall, a
draw `H ≤ b`, `H ≤ hi`, is below the loss threshold of `b` exactly when giving at `b - H` meets it. -/
theorem regime_highLostAt_iff {g : Nat → Nat} (ordered : ∀ z z', z ≤ z' → z + g z ≤ z' + g z')
    {b hi H : Nat} (le : H ≤ b) (high : H ≤ hi) :
    H < highLostAt (regime g) b hi ↔ H ≤ g (b - H) :=
  (highLostAt_exact (regime_order ordered).2 H high).symm.trans (regime_held_iff g le)

/-- `DrawHistory`'s level under a schedule of draws is the regime's history. -/
theorem underDraws_eq_history (g Hs : Nat → Nat) (x : Nat) :
    ∀ n, DrawHistory.underDraws g Hs x n = Viability.history (regime g) x Hs n
  | 0 => rfl
  | n + 1 => congrArg (RegimeMargin.step g (Hs n)) (underDraws_eq_history g Hs x n)

/-- **Leaving the inflow is upward, and needs a draw below a threshold at most the inflow.** Where
`z + g z` does not fall and the inflow is at most `hi`: the keep threshold of the inflow is at most
the inflow, and a level at the inflow at step `T` (under `DrawHistory.underDraws`) that is elsewhere
at step `T + k` is above the inflow, with a draw below that threshold at some step from `T` to before
`T + k`. This sharpens `DrawHistory.leaving_needs_a_lower_draw` (bound: the inflow; direction not
shown) under the order premise, strictly on `Sharper.giving` (`Sharper.leaving_needs_zero_draw`). -/
theorem inflow_left_upward {g : Nat → Nat} (ordered : ∀ z z', z ≤ z' → z + g z ≤ z' + g z')
    {hi : Nat} (inflowHi : g 0 ≤ hi) {Hs : Nat → Nat} {x T : Nat}
    (atInflow : DrawHistory.underDraws g Hs x T = g 0) :
    lowKeptFrom (regime g) (g 0) hi ≤ g 0 ∧
      ∀ k, DrawHistory.underDraws g Hs x (T + k) ≠ g 0 →
        g 0 < DrawHistory.underDraws g Hs x (T + k) ∧
          ∃ j, j < k ∧ Hs (T + j) < lowKeptFrom (regime g) (g 0) hi :=
  have atMost : lowKeptFrom (regime g) (g 0) hi ≤ g 0 :=
    (regime_lowKeptFrom_iff ordered (g 0) inflowHi).mpr (.inl (Nat.le_refl _))
  have low : Viability.history (regime g) x Hs T ≤ g 0 :=
    Nat.le_of_eq ((underDraws_eq_history g Hs x T).symm.trans atInflow)
  ⟨atMost, fun k left =>
    match k, left with
    | 0, left => absurd atInflow left
    | k + 1, left =>
      have up : g 0 < DrawHistory.underDraws g Hs x (T + (k + 1)) :=
        Nat.lt_of_le_of_ne (inflow_floor ordered (Hs (T + k)) _) (fun same => left same.symm)
      ⟨up, rise_needs_draw_below (regime_order ordered).1 (regime_order ordered).2
        (Nat.le_trans atMost inflowHi) low (k + 1)
        (Eq.subst (motive := fun w => g 0 < w) (underDraws_eq_history g Hs x (T + (k + 1))) up)⟩⟩

/-! ## Without a bound on the draws: the limited principle of omniscience -/

/-- **Finding the loss threshold without a bound is the limited principle of omniscience.** For
every family on whole-number levels that keeps the order and falls as the draw rises, and every
level `b`: either some least draw `F` loses `b` (a draw keeps `b` for one step exactly when it is
below `F`), or no draw does. That this holds is equivalent to `LPO`. It is the principle of
`HistoryIdeals.cut_decided_iff_lpo` (a decidable cut closed downward has a least failure or holds
throughout) read on the draw axis: from `LPO` the least draw comes from
`HistoryIdeals.least_true_or_below`; to `LPO`, a sequence `s` is encoded as the family that keeps
the level while no `true` of `s` has come by the draw (`Clear.mono`, `Clear.or_first`,
`Clear.false_before`). Within a bound `hi` the threshold is computed (`highLostAt_exact`). -/
theorem lost_draw_decided_iff_lpo :
    (∀ f : Nat → Nat → Nat, (∀ H x y, x ≤ y → f x H ≤ f y H) →
        (∀ H H' x, H ≤ H' → f x H' ≤ f x H) →
        ∀ b, (∃ F, ∀ H, (b ≤ f b H ↔ H < F)) ∨ ∀ H, b ≤ f b H) ↔ LPO :=
  ⟨fun law s =>
    (law (fun x H => cond (clear s (H + 1)) x 0)
      (fun H x y le => (Clear.cases (clear s (H + 1))).elim
        (fun no => Eq.subst (motive := fun c => cond c x 0 ≤ cond c y 0) no.symm (Nat.le_refl 0))
        (fun yes => Eq.subst (motive := fun c => cond c x 0 ≤ cond c y 0) yes.symm le))
      (fun H H' x le => (Clear.cases (clear s (H' + 1))).elim
        (fun no => Eq.subst (motive := fun c => cond c x 0 ≤ cond (clear s (H + 1)) x 0) no.symm
          (Nat.zero_le _))
        (fun yes => Nat.le_of_eq ((congrArg (fun c => cond c x 0) yes).trans
          (congrArg (fun c => cond c x 0) (Clear.mono s (Nat.succ_le_succ le) yes)).symm)))
      1).elim
      (fun ⟨F, thr⟩ => (Clear.or_first s (F + 1)).elim
        (fun c => absurd ((thr F).mp (Eq.subst (motive := fun c => 1 ≤ cond c 1 0) c.symm
          (Nat.le_refl 1))) (Nat.lt_irrefl F))
        (fun ⟨m, _, _, yes⟩ => .inl ⟨m, yes⟩))
      (fun all => .inr fun n => Clear.false_before s
        ((Clear.cases (clear s (n + 1))).elim
          (fun no => absurd (Eq.subst (motive := fun c => 1 ≤ cond c 1 0) no (all n))
            (Nat.not_succ_le_zero 0))
          id)
        (Nat.lt_succ_self n)),
   fun lpo f _ lowers b =>
    (lpo (fun H => decide (f b H < b))).elim
      (fun ⟨n, yes⟩ => .inl (match HistoryIdeals.least_true_or_below (fun H => decide (f b H < b))
          (n + 1) with
        | .inl never => absurd yes (fun e => Bool.noConfusion ((never n (Nat.lt_succ_self n)).symm.trans e))
        | .inr ⟨k, before, atK⟩ => ⟨k, fun H =>
            ⟨fun held => (Nat.lt_or_ge H k).elim id (fun late =>
                absurd (Nat.lt_of_le_of_lt (lowers k H b late) (of_decide_eq_true atK))
                  (Nat.not_lt_of_le held)),
             fun lt => Nat.ge_of_not_lt (fun lost =>
                Bool.noConfusion ((before H lt).symm.trans (decide_eq_true lost)))⟩⟩))
      (fun never => .inr fun H => Nat.ge_of_not_lt (fun lost =>
        Bool.noConfusion ((never H).symm.trans (decide_eq_true lost))))⟩

/-! ## Passage: the exact passage across a plateau

The speed limit and its reading in the regime are `RegimeMargin.falls_at_most` and
`RegimeMargin.regime_not_before`. -/

section Plateau

variable {g : Nat → Nat} {H Y b x : Nat}

/-- On a window from `b` to `x` where giving stands at `Y ≤ H`, one step lowers a level by
`H - Y`. -/
theorem plateau_step (flat : ∀ z, b ≤ z + H → z + H ≤ x → g z = Y) (yle : Y ≤ H) (hb : H ≤ b)
    {y : Nat} (here : b ≤ y) (within : y ≤ x) : RegimeMargin.step g H y + (H - Y) = y :=
  have back : y - H + H = y := Naturals.sub_add_cancel (Nat.le_trans hb here)
  have stands : g (y - H) = Y :=
    flat (y - H) (Nat.le_trans here (Nat.le_of_eq back.symm)) (Nat.le_trans (Nat.le_of_eq back) within)
  calc RegimeMargin.step g H y + (H - Y) = y - H + Y + (H - Y) :=
        congrArg (fun w => y - H + w + (H - Y)) stands
    _ = y - H + H := (Nat.add_assoc _ _ _).trans (congrArg (y - H + ·) (Naturals.add_sub_of_le yle))
    _ = y := back

/-- While the run stays at or above `b`, it has fallen by exactly `H - Y` a step. -/
theorem plateau_orbit (flat : ∀ z, b ≤ z + H → z + H ≤ x → g z = Y) (yle : Y ≤ H) (hb : H ≤ b) :
    ∀ k, (∀ j, j < k → b ≤ Law.orbit (RegimeMargin.step g H) x j) →
      Law.orbit (RegimeMargin.step g H) x k + (H - Y) * k = x
  | 0, _ => rfl
  | k + 1, above =>
    have prev := plateau_orbit flat yle hb k (fun j lt => above j (Nat.lt_succ_of_lt lt))
    have here := above k (Nat.lt_succ_self k)
    have within : Law.orbit (RegimeMargin.step g H) x k ≤ x :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq prev)
    calc Law.orbit (RegimeMargin.step g H) x (k + 1) + (H - Y) * (k + 1)
        = RegimeMargin.step g H (Law.orbit (RegimeMargin.step g H) x k) + (H - Y) + (H - Y) * k :=
          (congrArg (RegimeMargin.step g H (Law.orbit (RegimeMargin.step g H) x k) + ·)
            (Nat.add_comm ((H - Y) * k) (H - Y))).trans (Nat.add_assoc _ _ _).symm
      _ = Law.orbit (RegimeMargin.step g H) x k + (H - Y) * k :=
          congrArg (· + (H - Y) * k) (plateau_step flat yle hb here within)
      _ = x := prev

/-- Where `b + (H - Y) n ≤ x`, the run stays at or above `b` for its first `n + 1` values. -/
theorem plateau_above (flat : ∀ z, b ≤ z + H → z + H ≤ x → g z = Y) (yle : Y ≤ H) (hb : H ≤ b)
    {n : Nat} (early : b + (H - Y) * n ≤ x) :
    ∀ k, k ≤ n + 1 → ∀ j, j < k → b ≤ Law.orbit (RegimeMargin.step g H) x j
  | 0, _, _, lt => absurd lt (Nat.not_lt_zero _)
  | k + 1, le, j, lt =>
    have prior := plateau_above flat yle hb early k (Nat.le_of_succ_le le)
    (Nat.lt_or_ge j k).elim (prior j) fun ge =>
      have jk : j = k := Nat.le_antisymm (Nat.le_of_lt_succ lt) ge
      have eq := plateau_orbit flat yle hb k prior
      have bound : b + (H - Y) * k ≤ Law.orbit (RegimeMargin.step g H) x k + (H - Y) * k :=
        Nat.le_trans
          (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_succ_le_succ le)) b) early)
          (Nat.le_of_eq eq.symm)
      Eq.subst (motive := fun i => b ≤ Law.orbit (RegimeMargin.step g H) x i) jk.symm
        (le_of_add_le_add_right _ bound)

/-- **The exact passage across a plateau.** Under a standing draw `H`, on a window of levels from `b`
to `x` where giving stands at `Y ≤ H ≤ b`, the run from `x` stays at or above `b` for its first
`n + 1` values exactly when `b + (H - Y) n ≤ x`: the time to fall below `b` is the least `n` with
`x < b + (H - Y) n`, inverse in `H - Y`. Proved directly: the plateau holds on the window only, so
neither `RegimeMargin.falls_within` (giving at most `Y` everywhere) nor
`RegimeMargin.regime_not_before` (giving at least `Y` at every level from `b`) applies. Nothing in
the statement places the window near a threshold; where it lies just past a loss threshold, this is
a whole-number reading of the passage past a fold, which is not stated here. -/
theorem plateau_passage (flat : ∀ z, b ≤ z + H → z + H ≤ x → g z = Y) (yle : Y ≤ H) (hb : H ≤ b) :
    ∀ n, (∀ k, k ≤ n → b ≤ Law.orbit (RegimeMargin.step g H) x k) ↔ b + (H - Y) * n ≤ x :=
  fun n =>
    ⟨fun all => Nat.le_trans (Nat.add_le_add_right (all n (Nat.le_refl n)) _)
        (Nat.le_of_eq (plateau_orbit flat yle hb n (fun j lt => all j (Nat.le_of_lt lt)))),
     fun early k le => plateau_above flat yle hb early (n + 1) (Nat.le_refl _) k (Nat.lt_succ_of_le le)⟩

end Plateau

/-! ## Bounded checks -/

/-- A decidable reading holds below `n` where a bounded check of its decisions passes. -/
theorem all_of_check {Pr : Nat → Prop} [DecidablePred Pr] {n : Nat}
    (check : RegimeMargin.below (fun x => decide (Pr x)) n = true) : ∀ x, x < n → Pr x :=
  fun x lt => of_decide_eq_true (RegimeMargin.below_spec check x lt)

/-- Two decidable readings agree below `n` where a bounded check of their decisions passes. -/
theorem iff_of_check {Pr Q : Nat → Prop} [DecidablePred Pr] [DecidablePred Q] {n : Nat}
    (check : RegimeMargin.below (fun x => decide (decide (Pr x) = decide (Q x))) n = true) :
    ∀ x, x < n → (Pr x ↔ Q x) :=
  fun x lt =>
    have same : decide (Pr x) = decide (Q x) := of_decide_eq_true (RegimeMargin.below_spec check x lt)
    ⟨fun p => of_decide_eq_true (Eq.subst (motive := fun c => c = true) same (decide_eq_true p)),
     fun q => of_decide_eq_true (Eq.subst (motive := fun c => c = true) same.symm (decide_eq_true q))⟩

/-! ## A witness: a held rest and a middle rest that meet and vanish -/

namespace Hump

/-- Giving `1, 2, 3, 4, 4, 3, 2, 1` from nothing to seven, and nothing from eight. -/
def giving : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 4
  | 5 => 3
  | 6 => 2
  | 7 => 1
  | _ + 8 => 0

/-- Up to eight, what is left with its giving is at most eight. -/
theorem top : ∀ z, z ≤ 8 → z + giving z ≤ 8 := fun z high =>
  all_of_check (Pr := fun z => z + giving z ≤ 8) (n := 9) rfl z (Nat.lt_succ_of_le high)

/-- From eight on, giving is nothing. -/
theorem phi_tail {z : Nat} (late : 8 ≤ z) : z + giving z = z :=
  match exists_add_of_le late with
  | ⟨_, same⟩ => Eq.subst (motive := fun w => w + giving w = w) same.symm rfl

/-- **What is left with its giving does not fall**: giving falls by at most one unit per unit. -/
theorem ordered : ∀ z z', z ≤ z' → z + giving z ≤ z' + giving z' := fun z z' le =>
  (Nat.lt_or_ge z' 9).elim
    (fun small =>
      have check : RegimeMargin.below (fun w => RegimeMargin.below
          (fun v => !decide (v ≤ w) || decide (v + giving v ≤ w + giving w)) 9) 9 = true := rfl
      have row := RegimeMargin.below_spec (RegimeMargin.below_spec check z' small) z
        (Nat.lt_of_le_of_lt le small)
      (ListTests.or_cases row).elim
        (fun notLe => absurd (decide_eq_true le)
          (fun e => Bool.noConfusion ((ListTests.false_of_not notLe).symm.trans e)))
        of_decide_eq_true)
    (fun big =>
      have big8 : 8 ≤ z' := Nat.le_of_succ_le big
      Eq.subst (motive := fun w => z + giving z ≤ w) (phi_tail big8).symm
        ((Nat.lt_or_ge z 9).elim (fun zs => Nat.le_trans (top z (Nat.le_of_lt_succ zs)) big8)
          (fun zb => Eq.subst (motive := fun w => w ≤ z') (phi_tail (Nat.le_of_succ_le zb)).symm le)))

/-- The step keeps every level up to eight within eight, at every draw. -/
theorem keeps : ∀ H x, x ≤ 8 → regime giving x H ≤ 8 := fun H x high =>
  top (x - H) (Nat.le_trans (Nat.sub_le x H) high)

/-- **The thresholds**: the low level one is kept from draw one on, and the held level eight is lost
from draw five on. -/
theorem thresholds : lowKeptFrom (regime giving) 1 8 = 1 ∧ highLostAt (regime giving) 8 8 = 5 :=
  ⟨by decide, by decide⟩

/-- **The rests up to eight, draw by draw**: under no draw, eight; under one, one and eight; under
two, three and four, one, a middle rest (three, five, seven) and eight; under five, one alone. -/
theorem rests :
    (∀ x, x ≤ 8 → (regime giving x 0 = x ↔ x = 8)) ∧
      (∀ x, x ≤ 8 → (regime giving x 1 = x ↔ x = 1 ∨ x = 8)) ∧
      (∀ x, x ≤ 8 → (regime giving x 2 = x ↔ x = 1 ∨ x = 3 ∨ x = 8)) ∧
      (∀ x, x ≤ 8 → (regime giving x 3 = x ↔ x = 1 ∨ x = 5 ∨ x = 8)) ∧
      (∀ x, x ≤ 8 → (regime giving x 4 = x ↔ x = 1 ∨ x = 7 ∨ x = 8)) ∧
      (∀ x, x ≤ 8 → (regime giving x 5 = x ↔ x = 1)) :=
  ⟨fun x high => iff_of_check (Pr := fun x => regime giving x 0 = x) (Q := fun x => x = 8) (n := 9)
      rfl x (Nat.lt_succ_of_le high),
   fun x high => iff_of_check (Pr := fun x => regime giving x 1 = x) (Q := fun x => x = 1 ∨ x = 8)
      (n := 9) rfl x (Nat.lt_succ_of_le high),
   fun x high => iff_of_check (Pr := fun x => regime giving x 2 = x)
      (Q := fun x => x = 1 ∨ x = 3 ∨ x = 8) (n := 9) rfl x (Nat.lt_succ_of_le high),
   fun x high => iff_of_check (Pr := fun x => regime giving x 3 = x)
      (Q := fun x => x = 1 ∨ x = 5 ∨ x = 8) (n := 9) rfl x (Nat.lt_succ_of_le high),
   fun x high => iff_of_check (Pr := fun x => regime giving x 4 = x)
      (Q := fun x => x = 1 ∨ x = 7 ∨ x = 8) (n := 9) rfl x (Nat.lt_succ_of_le high),
   fun x high => iff_of_check (Pr := fun x => regime giving x 5 = x) (Q := fun x => x = 1) (n := 9)
      rfl x (Nat.lt_succ_of_le high)⟩

/-- **The middle rest separates two basins.** Under draws two, three and four, whose middle rests
are three, five and seven: every start up to eight below the middle rest is at one at step eight,
and every start above it is at eight (decided start by start). One and eight are rests there
(`rests`), so these runs stay. -/
theorem basins :
    (∀ x, x ≤ 8 → (x < 3 → Law.orbit (fun y => regime giving y 2) x 8 = 1) ∧
        (3 < x → Law.orbit (fun y => regime giving y 2) x 8 = 8)) ∧
      (∀ x, x ≤ 8 → (x < 5 → Law.orbit (fun y => regime giving y 3) x 8 = 1) ∧
        (5 < x → Law.orbit (fun y => regime giving y 3) x 8 = 8)) ∧
      ∀ x, x ≤ 8 → (x < 7 → Law.orbit (fun y => regime giving y 4) x 8 = 1) ∧
        (7 < x → Law.orbit (fun y => regime giving y 4) x 8 = 8) :=
  ⟨fun x high => all_of_check
      (Pr := fun x => (x < 3 → Law.orbit (fun y => regime giving y 2) x 8 = 1) ∧
        (3 < x → Law.orbit (fun y => regime giving y 2) x 8 = 8)) (n := 9) rfl x (Nat.lt_succ_of_le high),
   fun x high => all_of_check
      (Pr := fun x => (x < 5 → Law.orbit (fun y => regime giving y 3) x 8 = 1) ∧
        (5 < x → Law.orbit (fun y => regime giving y 3) x 8 = 8)) (n := 9) rfl x (Nat.lt_succ_of_le high),
   fun x high => all_of_check
      (Pr := fun x => (x < 7 → Law.orbit (fun y => regime giving y 4) x 8 = 1) ∧
        (7 < x → Law.orbit (fun y => regime giving y 4) x 8 = 8)) (n := 9) rfl x (Nat.lt_succ_of_le high)⟩

/-- **The runs at the far draws**: from eight under draw five, `8, 7, 5, 1, 1`; from one under no
draw, `1, 3, 7, 8, 8`. -/
theorem runs :
    (Law.orbit (fun x => regime giving x 5) 8 1 = 7 ∧ Law.orbit (fun x => regime giving x 5) 8 2 = 5 ∧
        Law.orbit (fun x => regime giving x 5) 8 3 = 1 ∧ Law.orbit (fun x => regime giving x 5) 8 4 = 1) ∧
      (Law.orbit (fun x => regime giving x 0) 1 1 = 3 ∧ Law.orbit (fun x => regime giving x 0) 1 2 = 7 ∧
        Law.orbit (fun x => regime giving x 0) 1 3 = 8 ∧ Law.orbit (fun x => regime giving x 0) 1 4 = 8) := by
  decide

/-- Draw five for eight steps, then two. -/
def up (t : Nat) : Nat := if t < 8 then 5 else 2

/-- No draw for eight steps, then two. -/
def down (t : Nat) : Nat := if t < 8 then 0 else 2

/-- **One draw, two levels, decided by the draws before.** Under draw two all along, the level from
eight never falls below eight; after eight steps at draw five and back at two, the level from eight
is one at every step from eight on; after eight steps at no draw and back at two, the level from one
is eight at every step from eight on. The first is the band law's high half (`band_high_iff`), the
other two the loop's halves (`band_loop_low`, `band_loop_high`) with `hi = 8`, `a = 1`, `b = 8`, band
`[1, 4]`, `Hc = 5`, `Hr = 0`, `T = 8`; the equalities take the inflow floor
(`regime_history_floor`) and the band up to eight (`history_within`). -/
theorem loop :
    (∀ k, 8 ≤ DrawHistory.underDraws giving (fun _ => 2) 8 k) ∧
      (∀ k, DrawHistory.underDraws giving up 8 (8 + k) = 1) ∧
      ∀ k, DrawHistory.underDraws giving down 1 (8 + k) = 8 :=
  have ord := regime_order ordered
  have lowEdge : lowKeptFrom (regime giving) 1 8 ≤ 1 := Nat.le_of_eq thresholds.1
  have highEdge : 4 < highLostAt (regime giving) 8 8 :=
    Eq.subst (motive := fun w => 4 < w) thresholds.2.symm (by decide)
  have kept := (band_high_iff (f := regime giving) ord.1 ord.2 (b := 8) (L := 1) (U := 4) (hi := 8)
    (by decide) (by decide)).mpr highEdge
  have late : ∀ t, 8 ≤ t → up t = 2 ∧ down t = 2 := fun t late =>
    have back : ¬ t < 8 := Nat.not_lt_of_le late
    ⟨(if_neg back : up t = 2), (if_neg back : down t = 2)⟩
  ⟨fun k => Eq.subst (motive := fun w => 8 ≤ w) (underDraws_eq_history giving (fun _ => 2) 8 k).symm
      ((Viability.never_leaves_iff_kernel (f := regime giving) (adm := fun H => 1 ≤ H ∧ H ≤ 4)
        (guard := fun x => 8 ≤ x) (s := 8) (a₀ := 2) (⟨by decide, by decide⟩ : 1 ≤ 2 ∧ 2 ≤ 4)).mpr kept
        (fun _ => 2) (fun _ => (⟨by decide, by decide⟩ : 1 ≤ 2 ∧ 2 ≤ 4)) k),
   fun k => (underDraws_eq_history giving up 8 (8 + k)).trans
      (Nat.le_antisymm
        (band_loop_low (f := regime giving) ord.1 ord.2 (a := 1) (b := 8) (hi := 8) (Hc := 5)
          (L := 1) (T := 8) (keeps 5) (Nat.le_refl 8) (by decide)
          (fun r high same => Nat.le_of_eq ((rests.2.2.2.2.2 r high).mp same))
          (Nat.le_refl 8) (by decide) lowEdge (Hs := up) (x := 8) (Nat.le_refl 8)
          (fun t lt => Nat.le_of_eq (if_pos lt : up t = 5).symm)
          (fun t lt => Eq.subst (motive := fun w => 1 ≤ w) (late t lt).1.symm (by decide)) k)
        (regime_history_floor ordered up 8 (8 + k) (Nat.le_trans (by decide) (Nat.le_add_right 8 k)))),
   fun k => (underDraws_eq_history giving down 1 (8 + k)).trans
      (Nat.le_antisymm (history_within keeps (by decide) down (8 + k))
        (band_loop_high (f := regime giving) ord.1 ord.2 (a := 1) (b := 8) (hi := 8) (Hr := 0)
          (U := 4) (T := 8) (keeps 0) (by decide) (by decide)
          (fun r _ high same => Nat.le_of_eq ((rests.1 r high).mp same).symm)
          (Nat.le_refl 8) (by decide) highEdge (Hs := down) (x := 1) (Nat.le_refl 1)
          (fun t lt => Nat.le_of_eq (if_pos lt : down t = 0))
          (fun t lt => Eq.subst (motive := fun w => w ≤ 4) (late t lt).2.symm (by decide)) k))⟩

/-- **On the witness, every rise from one needs a draw of nothing, and every fall from eight a draw of
five or more**, under every schedule of draws: `rise_needs_draw_below` and `fall_needs_draw_at_least`
at the thresholds one and five (`thresholds`). -/
theorem leaving_needs :
    (∀ Hs k, 1 < DrawHistory.underDraws giving Hs 1 k → ∃ j, j < k ∧ Hs j = 0) ∧
      ∀ Hs k, DrawHistory.underDraws giving Hs 8 k < 8 → ∃ j, j < k ∧ 5 ≤ Hs j :=
  have ord := regime_order ordered
  ⟨fun Hs k rose =>
    match rise_needs_draw_below ord.1 ord.2 (a := 1) (hi := 8)
        (Nat.le_trans (Nat.le_of_eq thresholds.1) (by decide)) (Hs := Hs) (x := 1) (T := 0)
        (Nat.le_refl 1) k
        (Eq.subst (motive := fun w => 1 < w)
          ((underDraws_eq_history giving Hs 1 k).trans
            (congrArg (Viability.history (regime giving) 1 Hs) (Nat.zero_add k).symm)) rose) with
    | ⟨j, lt, below⟩ =>
      ⟨j, lt, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (Eq.subst (motive := fun w => Hs w < 1) (Nat.zero_add j)
          (Eq.subst (motive := fun w => Hs (0 + j) < w) thresholds.1 below)))⟩,
   fun Hs k fell =>
    match fall_needs_draw_at_least ord.1 ord.2 (b := 8) (hi := 8) (Hs := Hs) (x := 8) (T := 0)
        (Nat.le_refl 8) k
        (Eq.subst (motive := fun w => w < 8)
          ((underDraws_eq_history giving Hs 8 k).trans
            (congrArg (Viability.history (regime giving) 8 Hs) (Nat.zero_add k).symm)) fell) with
    | ⟨j, lt, beyond⟩ =>
      ⟨j, lt, Eq.subst (motive := fun w => 5 ≤ Hs w) (Nat.zero_add j)
        (Eq.subst (motive := fun w => w ≤ Hs (0 + j)) thresholds.2 beyond)⟩⟩

/-- Draw one for three steps, then none. -/
def firstRise (t : Nat) : Nat := if t < 3 then 1 else 0

/-- **The draw that `leaving_needs` asks for is the one that lifts.** From one under draws one, one,
one and then none, the level is one up to step three and three at step four; the only draw of
nothing before step four is the one at step three. -/
theorem first_rise :
    (Viability.history (regime giving) 1 firstRise 1 = 1 ∧ Viability.history (regime giving) 1 firstRise 2 = 1 ∧
        Viability.history (regime giving) 1 firstRise 3 = 1 ∧
        Viability.history (regime giving) 1 firstRise 4 = 3) ∧
      ∀ j, j < 4 → firstRise j = 0 → j = 3 :=
  ⟨by decide,
   fun j lt isZero => match j, lt, isZero with
     | 0, _, b => absurd b (by decide)
     | 1, _, b => absurd b (by decide)
     | 2, _, b => absurd b (by decide)
     | 3, _, _ => rfl
     | j + 4, lt, _ => absurd lt (Nat.not_lt_of_le (Nat.le_add_left 4 j))⟩

end Hump

/-! ## A strict sharpening of `DrawHistory.leaving_needs_a_lower_draw` -/

namespace Sharper

/-- Giving two from nothing, one from one and from two, nothing from three. -/
def giving : Nat → Nat
  | 0 => 2
  | 1 => 1
  | 2 => 1
  | _ + 3 => 0

/-- Below three, what is left with its giving is at most three. -/
theorem top : ∀ z, z < 3 → z + giving z ≤ 3 := fun z lt =>
  all_of_check (Pr := fun z => z + giving z ≤ 3) (n := 3) rfl z lt

/-- From three on, giving is nothing. -/
theorem phi_tail {z : Nat} (late : 3 ≤ z) : z + giving z = z :=
  match exists_add_of_le late with
  | ⟨_, same⟩ => Eq.subst (motive := fun w => w + giving w = w) same.symm rfl

/-- What is left with its giving does not fall. -/
theorem ordered : ∀ z z', z ≤ z' → z + giving z ≤ z' + giving z' := fun z z' le =>
  (Nat.lt_or_ge z' 3).elim
    (fun small =>
      have check : RegimeMargin.below (fun w => RegimeMargin.below
          (fun v => !decide (v ≤ w) || decide (v + giving v ≤ w + giving w)) 3) 3 = true := rfl
      have row := RegimeMargin.below_spec (RegimeMargin.below_spec check z' small) z
        (Nat.lt_of_le_of_lt le small)
      (ListTests.or_cases row).elim
        (fun notLe => absurd (decide_eq_true le)
          (fun e => Bool.noConfusion ((ListTests.false_of_not notLe).symm.trans e)))
        of_decide_eq_true)
    (fun big =>
      Eq.subst (motive := fun w => z + giving z ≤ w) (phi_tail big).symm
        ((Nat.lt_or_ge z 3).elim (fun zs => Nat.le_trans (top z zs) big)
          (fun zb => Eq.subst (motive := fun w => w ≤ z') (phi_tail zb).symm le)))

/-- **Leaving the inflow two needs a draw of nothing.** For this ordered giving, draw one keeps the
inflow two and draw nothing lifts it to three, so its keep threshold is one, below the inflow. By
`inflow_left_upward`, under every schedule, a level from the inflow that is ever elsewhere had a
draw of nothing before, where `DrawHistory.leaving_needs_a_lower_draw` gives only a draw below two. -/
theorem leaving_needs_zero_draw :
    lowKeptFrom (regime giving) 2 2 = 1 ∧ regime giving 2 1 = 2 ∧ regime giving 2 0 = 3 ∧
      ∀ Hs k, DrawHistory.underDraws giving Hs 2 k ≠ 2 → ∃ j, j < k ∧ Hs j = 0 :=
  have one : lowKeptFrom (regime giving) (giving 0) 2 = 1 := by decide
  ⟨one, by decide, by decide, fun Hs k left =>
    match ((inflow_left_upward (g := giving) ordered (hi := 2) (Nat.le_refl 2) (Hs := Hs) (x := 2)
        (T := 0) rfl).2 k
        (fun same => left (Eq.subst (motive := fun w => DrawHistory.underDraws giving Hs 2 w = 2)
          (Nat.zero_add k) same))).2 with
    | ⟨j, lt, below⟩ => ⟨j, lt, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
        (Eq.subst (motive := fun w => Hs w < 1) (Nat.zero_add j)
          (Eq.subst (motive := fun w => Hs (0 + j) < w) one below)))⟩⟩

end Sharper

/-! ## Walls -/

namespace LoopWall

/-- **`DrawHistory.Loop.giving` has no loss threshold on the draw axis.** The draws up to four that
keep eight for one step are none, two and three, so no least draw separates the draws that keep
eight from those that lose it: the draw-axis mirror of `RegimeMargin.Notch.no_threshold`. What is
left with its giving falls, from eight at six to seven at seven, so `regime_order`'s premise fails;
that the regime keeps neither `mono` nor `lowers` is `regime_unordered`. -/
theorem no_draw_threshold :
    (∀ H, H ≤ 4 → (8 ≤ RegimeMargin.step DrawHistory.Loop.giving H 8 ↔ H = 0 ∨ H = 2 ∨ H = 3)) ∧
      (∀ F, ¬ ∀ H, H ≤ 4 → (8 ≤ RegimeMargin.step DrawHistory.Loop.giving H 8 ↔ H < F)) ∧
      ¬ ∀ z z', z ≤ z' → z + DrawHistory.Loop.giving z ≤ z' + DrawHistory.Loop.giving z' :=
  ⟨fun H high => iff_of_check (Pr := fun H => 8 ≤ RegimeMargin.step DrawHistory.Loop.giving H 8)
      (Q := fun H => H = 0 ∨ H = 2 ∨ H = 3) (n := 5) rfl H (Nat.lt_succ_of_le high),
   fun F law =>
    have two : 2 < F := (law 2 (by decide)).mp (by decide)
    absurd ((law 1 (by decide)).mpr (Nat.lt_trans (by decide : 1 < 2) two))
      (by decide : ¬ 8 ≤ RegimeMargin.step DrawHistory.Loop.giving 1 8),
   fun ord => absurd (ord 6 7 (by decide)) (by decide)⟩

/-- **`DrawHistory.Loop.giving`'s regime keeps neither premise of the band law.** Under no draw it
does not keep the order (six goes to eight, seven to seven), and it does not fall as the draw rises
(eight goes to seven under draw one and stays at eight under draw two). -/
theorem regime_unordered :
    ¬ (∀ H x y, x ≤ y → regime DrawHistory.Loop.giving x H ≤ regime DrawHistory.Loop.giving y H) ∧
      ¬ (∀ H H' x, H ≤ H' → regime DrawHistory.Loop.giving x H' ≤ regime DrawHistory.Loop.giving x H) :=
  ⟨fun mono => absurd (mono 0 6 7 (by decide)) (by decide),
   fun lowers => absurd (lowers 1 2 8 (by decide)) (by decide)⟩

/-- **Without the regime's order, the band law fails.** For `DrawHistory.Loop.giving`, under every
draw in `[2, 3]` the level one is kept at or below one (each such draw takes it whole, to the inflow
one) and eight at or above eight (draws two and three leave eight where it is), yet the loss
threshold of eight is one. At `(a, b, L, U, hi) = (1, 8, 2, 3, 8)` both kernels of
`band_iff_thresholds` hold while `3 < highLostAt` fails. -/
theorem band_law_fails :
    Viability.Kernel (Viability.disturbed (regime DrawHistory.Loop.giving) (fun H => 2 ≤ H ∧ H ≤ 3))
        (fun x => x ≤ 1) 1 ∧
      Viability.Kernel (Viability.disturbed (regime DrawHistory.Loop.giving) (fun H => 2 ≤ H ∧ H ≤ 3))
        (fun x => 8 ≤ x) 8 ∧
      lowKeptFrom (regime DrawHistory.Loop.giving) 1 8 = 1 ∧
      highLostAt (regime DrawHistory.Loop.giving) 8 8 = 1 :=
  ⟨Viability.Certificate.kernel (K := fun x => x ≤ 1) (Viability.certificate_disturbed_iff.mpr
      ⟨fun _ held => held, fun x _ hp low =>
        Nat.le_trans
          (Nat.le_of_eq (DrawHistory.to_inflow (Nat.le_trans low (Nat.le_trans (by decide : 1 ≤ 2) hp.1))))
          (by decide : DrawHistory.Loop.giving 0 ≤ 1)⟩)
      (Nat.le_refl 1),
   Viability.Certificate.kernel (K := fun x => x = 8) (Viability.certificate_disturbed_iff.mpr
      ⟨fun _ same => Nat.le_of_eq same.symm, fun x p hp same =>
        Eq.subst (motive := fun w => regime DrawHistory.Loop.giving w p = 8) same.symm
          (all_of_check (Pr := fun p => 2 ≤ p → regime DrawHistory.Loop.giving 8 p = 8) (n := 4) rfl p
            (Nat.lt_succ_of_le hp.2) hp.1)⟩) rfl,
   by decide, by decide⟩

/-- **The one-step edge check passes and the band breaks.** For `DrawHistory.Loop.giving`, one step
at the low edge keeps one under draw one and seven under no draw, and one step at the high edge keeps
eight under draws two and three; so the one-step check at the band's two edges passes at the bands
`(a, b, L, U)` = `(1, 8, 1, 2)`, `(1, 8, 1, 3)`, `(7, 8, 0, 2)`, `(7, 8, 0, 3)`. Yet in every band
holding draw one, eight is not kept: draw one takes it to seven. This is a wall of the one-step check
alone; `band_iff_thresholds` is right on these bands, both sides false, since the loss threshold of
eight is one (`band_law_fails`). -/
theorem edge_check_passes_yet_breaks :
    (RegimeMargin.step DrawHistory.Loop.giving 1 1 ≤ 1 ∧ RegimeMargin.step DrawHistory.Loop.giving 0 7 ≤ 7 ∧
        8 ≤ RegimeMargin.step DrawHistory.Loop.giving 2 8 ∧ 8 ≤ RegimeMargin.step DrawHistory.Loop.giving 3 8) ∧
      ∀ L U, L ≤ 1 → 1 ≤ U →
        ¬ Viability.Kernel (Viability.disturbed (regime DrawHistory.Loop.giving) (fun H => L ≤ H ∧ H ≤ U))
          (fun x => 8 ≤ x) 8 :=
  ⟨by decide, fun _ _ lo hiU kept =>
    absurd (kept 7 (Reach.of_step (a := 1) ⟨⟨lo, hiU⟩, (by decide : 7 = regime DrawHistory.Loop.giving 8 1)⟩) :
      8 ≤ 7) (by decide)⟩

end LoopWall

namespace Walls

/-- Two goes to three, three to nothing, every other level stays. -/
def jumpLevel : Nat → Nat
  | 2 => 3
  | 3 => 0
  | x => x

/-- The jump, at every draw. -/
def jump (x _H : Nat) : Nat := jumpLevel x

/-- **The order is needed, in the band law's backward direction and in the edge law.** The jump
ignores the draw, so it falls (weakly) as the draw rises; it does not keep the order (two is below
three, and the jump of two is above the jump of three). At `(a, b, L, U, hi) = (0, 2, 0, 1, 1)` both
threshold conditions of `band_iff_thresholds` hold, and one step at the band's edge keeps two at or
above two; yet two draws of nothing take two to three and then to nothing, so two is not kept. -/
theorem order_needed :
    (∀ H H' x, H ≤ H' → jump x H' ≤ jump x H) ∧ ¬ (∀ H x y, x ≤ y → jump x H ≤ jump y H) ∧
      lowKeptFrom jump 0 1 = 0 ∧ highLostAt jump 2 1 = 2 ∧ 2 ≤ jump 2 1 ∧
      Viability.history jump 2 (fun _ => 0) 2 = 0 ∧
      ¬ Viability.Kernel (Viability.disturbed jump (fun H => 0 ≤ H ∧ H ≤ 1)) (fun x => 2 ≤ x) 2 :=
  ⟨fun _ _ _ _ => Nat.le_refl _, fun mono => absurd (mono 0 2 3 (by decide)) (by decide),
   by decide, by decide, by decide, by decide,
   fun kept => absurd (kept 0 (Reach.trans
      (Reach.of_step (a := 0) ⟨(⟨Nat.le_refl 0, Nat.zero_le 1⟩ : 0 ≤ 0 ∧ 0 ≤ 1), rfl⟩)
      (Reach.of_step (a := 0) ⟨(⟨Nat.le_refl 0, Nat.zero_le 1⟩ : 0 ≤ 0 ∧ 0 ≤ 1), rfl⟩)) : 2 ≤ 0)
    (by decide)⟩

/-- Under draw one every level goes to nothing; under every other draw it stays. -/
def dip : Nat → Nat → Nat
  | _, 1 => 0
  | x, _ => x

/-- The dip keeps the order at every draw. -/
theorem dip_mono : ∀ H x y, x ≤ y → dip x H ≤ dip y H
  | 0, _, _, le => le
  | 1, _, _, _ => Nat.le_refl 0
  | _ + 2, _, _, le => le

/-- **The edge law needs the edge to dominate.** On the band `[0, 2]` the dip keeps the order and one
step at either end keeps two at or above two, yet draw one, within the band, takes two to nothing:
the step at the edge two does not lie below the step at draw one, which is the domination premise of
`Viability.kept_below_iff`. On this band `band_iff_thresholds` is right, both sides false, since the loss
threshold of two is one (`lowering_needed`). -/
theorem dominated_needed :
    2 ≤ dip 2 0 ∧ 2 ≤ dip 2 2 ∧ dip 2 1 < 2 ∧
      ¬ Viability.Kernel (Viability.disturbed dip (fun H => 0 ≤ H ∧ H ≤ 2)) (fun x => 2 ≤ x) 2 :=
  ⟨by decide, by decide, by decide,
   fun kept => absurd (kept 0 (Reach.of_step (a := 1)
      ⟨(⟨Nat.zero_le 1, Nat.le_succ 1⟩ : 0 ≤ 1 ∧ 1 ≤ 2), rfl⟩) : 2 ≤ 0) (by decide)⟩

/-- **The fall in the draw is needed in the band law's forward direction.** The dip keeps the order,
and draw one sends two to nothing while draws nothing and two keep it, so it does not fall as the
draw rises. On the one-draw band `[2, 2]` both kernels hold (`Viability.kept_below_iff`, whose premises hold
there), yet the loss threshold of two, read off the draw one below the band, is one: at
`(a, b, L, U, hi) = (0, 2, 2, 2, 2)` the forward direction of `band_iff_thresholds` fails. -/
theorem lowering_needed :
    (∀ H x y, x ≤ y → dip x H ≤ dip y H) ∧ 2 ≤ dip 2 0 ∧ 2 ≤ dip 2 2 ∧ dip 2 1 < 2 ∧
      Viability.Kernel (Viability.disturbed dip (fun H => 2 ≤ H ∧ H ≤ 2)) (fun x => x ≤ 0) 0 ∧
      Viability.Kernel (Viability.disturbed dip (fun H => 2 ≤ H ∧ H ≤ 2)) (fun x => 2 ≤ x) 2 ∧
      highLostAt dip 2 2 = 1 :=
  have onlyTwo : ∀ p, 2 ≤ p ∧ p ≤ 2 → p = 2 := fun p hp => Nat.le_antisymm hp.2 hp.1
  ⟨dip_mono, by decide, by decide, by decide,
   (Viability.kept_below_iff (rel := fun x y => x ≤ y) (fun _ _ _ => Nat.le_trans) (f := dip)
      (adm := fun H => 2 ≤ H ∧ H ≤ 2) (e := 2) ⟨Nat.le_refl 2, Nat.le_refl 2⟩
      (fun p _ _ le => dip_mono p _ _ le)
      (fun p x hp => Eq.subst (motive := fun q => dip x q ≤ dip x 2) (onlyTwo p hp).symm (Nat.le_refl _))
      (a := 0)).mpr ⟨Nat.le_refl 0, (by decide : dip 0 2 ≤ 0)⟩,
   (Viability.kept_below_iff (rel := fun x y => y ≤ x) (fun _ _ _ ab bc => Nat.le_trans bc ab) (f := dip)
      (adm := fun H => 2 ≤ H ∧ H ≤ 2) (e := 2) ⟨Nat.le_refl 2, Nat.le_refl 2⟩
      (fun p _ _ le => dip_mono p _ _ le)
      (fun p x hp => Eq.subst (motive := fun q => dip x 2 ≤ dip x q) (onlyTwo p hp).symm (Nat.le_refl _))
      (a := 2)).mpr ⟨Nat.le_refl 2, (by decide : 2 ≤ dip 2 2)⟩,
   by decide⟩

/-- Under no draw every level stays; under every other draw it rises by one. -/
def rise : Nat → Nat → Nat
  | x, 0 => x
  | x, _ + 1 => x + 1

/-- `rise` keeps the order at every draw. -/
theorem rise_mono : ∀ H x y, x ≤ y → rise x H ≤ rise y H
  | 0, _, _, le => le
  | _ + 1, _, _, le => Nat.succ_le_succ le

/-- **The fall in the draw is needed in the band law's backward direction too.** `rise` keeps the
order and rises with the draw. At `(a, b, L, U, hi) = (0, 0, 1, 1, 1)` both threshold conditions of
`band_iff_thresholds` hold (the keep threshold of nothing, read off the draw nothing below the band,
is nothing), yet draw one takes nothing to one, so nothing is not kept. -/
theorem lowering_needed_back :
    (∀ H x y, x ≤ y → rise x H ≤ rise y H) ∧ rise 0 0 < rise 0 1 ∧
      lowKeptFrom rise 0 1 = 0 ∧ highLostAt rise 0 1 = 2 ∧
      ¬ Viability.Kernel (Viability.disturbed rise (fun H => 1 ≤ H ∧ H ≤ 1)) (fun x => x ≤ 0) 0 :=
  ⟨rise_mono, by decide, by decide, by decide,
   fun kept => absurd (kept 1 (Reach.of_step (a := 1)
      ⟨(⟨Nat.le_refl 1, Nat.le_refl 1⟩ : 1 ≤ 1 ∧ 1 ≤ 1), rfl⟩) : 1 ≤ 0) (by decide)⟩

/-- The relation "the first is `false`". -/
def falseRel (x _y : Bool) : Prop := x = false

/-- Every state goes to `false`. -/
def toFalse (_x : Bool) (_p : Unit) : Bool := false

/-- **The edge law cannot drop "the level is in its down-set".** The relation "the first is
`false`" is transitive, the step to `false` keeps it and is dominated by its edge, and one step at
the edge relates `true`'s successor to `true`; yet `true` is not related to itself, and it is not in
the kernel, since the guard fails at `true` itself. So `Viability.kept_below_iff` stated as
`Kernel ↔ rel (f a e) a`, without the conjunct `rel a a` and without reflexivity, is false. -/
theorem self_needed :
    (∀ a b c, falseRel a b → falseRel b c → falseRel a c) ∧
      (∀ p a b, falseRel a b → falseRel (toFalse a p) (toFalse b p)) ∧
      (∀ p x, True → falseRel (toFalse x p) (toFalse x ())) ∧
      falseRel (toFalse true ()) true ∧ ¬ falseRel true true ∧
      ¬ Viability.Kernel (Viability.disturbed toFalse (fun _ => True)) (fun x => falseRel x true) true :=
  ⟨fun _ _ _ ab _ => ab, fun _ _ _ _ => rfl, fun _ _ _ => rfl, rfl, fun same => Bool.noConfusion same,
   fun kept => Bool.noConfusion (kept true (Reach.refl _ true) : true = false)⟩

/-- Three states for the transitivity wall. -/
inductive Three
  | zero
  | one
  | two

/-- Nothing goes to one, everything else to two, at the one draw. -/
def Three.next (x : Three) (_p : Unit) : Three :=
  match x with
  | .zero => .one
  | .one => .two
  | .two => .two

/-- A relation that holds of `(0,0)`, `(1,0)`, `(1,1)`, `(2,1)` and `(2,2)` alone; it is not
transitive (two is related to one and one to nothing, but two is not related to nothing). -/
def Three.rel : Three → Three → Prop
  | .zero, .zero => True
  | .one, .zero => True
  | .one, .one => True
  | .two, .one => True
  | .two, .two => True
  | .zero, .one => False
  | .zero, .two => False
  | .one, .two => False
  | .two, .zero => False

/-- **The edge law needs transitivity.** At the one draw, the step keeps `Three.rel` and the edge
dominates itself, nothing is related to itself and one step takes it to one, related to nothing; yet
two steps take nothing to two, which is not related to nothing. -/
theorem trans_needed :
    ¬ (∀ a b c, Three.rel a b → Three.rel b c → Three.rel a c) ∧
      (∀ p a b, Three.rel a b → Three.rel (Three.next a p) (Three.next b p)) ∧
      (∀ p x, True → Three.rel (Three.next x p) (Three.next x ())) ∧
      Three.rel .zero .zero ∧ Three.rel (Three.next .zero ()) .zero ∧
      ¬ Viability.Kernel (Viability.disturbed Three.next (fun _ => True)) (fun x => Three.rel x .zero) .zero :=
  ⟨fun t => (t .two .one .zero trivial trivial : False),
   fun _ a b r => match a, b, r with
     | .zero, .zero, _ => trivial
     | .one, .zero, _ => trivial
     | .one, .one, _ => trivial
     | .two, .one, _ => trivial
     | .two, .two, _ => trivial
     | .zero, .one, r => (r : False).elim
     | .zero, .two, r => (r : False).elim
     | .one, .two, r => (r : False).elim
     | .two, .zero, r => (r : False).elim,
   fun _ x _ => match x with
     | .zero => trivial
     | .one => trivial
     | .two => trivial,
   trivial, trivial,
   fun kept => (kept .two (Reach.trans (Reach.of_step (a := ()) ⟨trivial, rfl⟩)
      (Reach.of_step (a := ()) ⟨trivial, rfl⟩)) : False)⟩

/-- One up, at the one draw. -/
def up1 (x : Nat) (_p : Unit) : Nat := x + 1

/-- **The edge law needs the edge to be admissible.** With no admissible draw nothing moves, so
nothing is kept at or below nothing; yet the step at the inadmissible edge takes it to one. Every
other premise of `Viability.kept_below_iff` holds (transitivity of `≤`, the order, and domination vacuously),
so its forward direction fails without `edge`. -/
theorem edge_needed :
    (∀ p a b, a ≤ b → up1 a p ≤ up1 b p) ∧ (∀ p x, False → up1 x p ≤ up1 x ()) ∧
      ¬ up1 0 () ≤ 0 ∧
      Viability.Kernel (Viability.disturbed up1 (fun _ => False)) (fun x => x ≤ 0) 0 :=
  ⟨fun _ _ _ le => Nat.succ_le_succ le, fun _ _ no => no.elim, Nat.not_succ_le_zero 0,
   Viability.Certificate.kernel (K := fun x => x = 0) (Viability.certificate_disturbed_iff.mpr
      ⟨fun _ same => Nat.le_of_eq same, fun _ _ no _ => no.elim⟩) rfl⟩

end Walls

end Hysteresis

end Becoming
