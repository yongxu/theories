import Becoming.RuleShaping
import Becoming.ReadInTime
import Becoming.GroupEnding
import Becoming.SelectionShift
import Becoming.UnifiedDrawdown
import Becoming.Exclusion
import Becoming.OrderNormal
import Becoming.Kernel.FiniteCounting

/-!
# Selection horizon: what a selection favours depends on the horizon and the system one is in

Selection read on offspring over one generation, within one group, gives a verdict on a kind. This
module states two ways that verdict is not the kind's alone. On counts, a rule read from the share it
selects decides, by the direction of its reading and the timing of its readings, whether one kind
outgrows the other by every factor or both keep a share. On the World, a kind selected within its group can bring about, by
its own draw, the end of the condition its group lives on: the verdict for it within its group at
every step before that horizon is followed by the whole's verdict against it at the horizon where
the holders' condition is their own, and every group ends where the condition is shared. Ren, 29 November 2026, of the standard theory's reading
of evolution: "it depends on the horizon, and bigger systems one is in."

* **One law: a strict rule held moves the ratio geometrically.** Along `Pace.paced` on
  `RuleCapture.CarrierCounts`, a rule strictly favouring one kind at every step of a stretch of `G`
  steps, the losing kind's offspring per parent at most `K`, multiplies the favoured-to-losing ratio
  by at least `((K + 1) / K) ^ G` (`carriers_gain`, `others_gain`; across a stretch without a reading,
  `carriers_gain_in_gap`, `others_gain_in_gap`, by `Pace.paced_stretch`). The bound on the losing
  kind is used; without it the product of the ratios can converge (an example, not proved here).
* **Read with the share, one kind outgrows the other by every factor.** A strict advantage held from some step on, the losing
  kind's offspring bounded, leaves the carrier count above every fixed multiple of the other from
  some step on (`persistent_advantage_exceeds`). On `RuleCapture`'s threshold reading from a locked
  start, the rule read at or above the half strictly favouring the carriers, carriers present and one
  reading step, this holds exactly when the rule read at the start favours strictly
  (`locked_threshold_exceeds_iff`), and on every schedule where the rule in force at the start
  favours strictly (`locked_strict_start_exceeds`); the lock keeps the share
  (`RuleCapture.locked_not_below`, `RuleCapture.share_kept_along`). Otherwise the course does not
  pass every factor (the converse in `locked_threshold_exceeds_iff`).
* **Read against the share, both kinds keep a share when the readings come in time.** The threshold
  reading `threshold down up`, `down` favouring the others at or above the half and `up` the carriers
  below it, reads against the share in `RuleCapture`'s sense (`threshold_reads_against`,
  `strict_threshold_reads_against`). With offspring numbers between one and `K`, a reading in every
  stretch of `r` steps and carriers present at the start, each count stays within the starting
  total times `K ^ (r + 1)` times the other at every step, the rules only weakly against the share (`bounded_gaps_band`); the `+ 1` is the selection at
  the reading step itself, still by the old rule. With the rules strict, a stretch without a reading,
  long enough for the factor, puts one of its ends outside the band (`long_gap_leaves_band`), so a
  band kept at every step forces bounded gaps (`band_forces_gaps`, `bounded_gaps_of_threshold_band`):
  both kinds keep a share bounded away from zero exactly when the gaps between readings are bounded
  (`band_iff_bounded_gaps`). A reading later than the factor allows lets the ratio leave that band.
* **What locating the loss needs.** Where quiet stretches of every length are exhibited, some step
  leaves each band (`witnessed_threshold_gaps_leave_band`). Where every gap bound is only refuted, no
  band holds at every step (`refuted_gap_bounds_refute_band`), and locating a step outside it, for
  every schedule, is Markov's principle (`refuted_gap_bounds_leave_band`,
  `markov_of_locating_band_failure`, `threshold_locating_band_failure_iff_markov`).
* **The draw that ends its condition (World).** With balance, active givers, supported activity
  and renewal gated at `m`, a positive deficit `given + loss ≤ taken` at each step meeting the
  gate in the first `drawDeadline` steps puts the level below `m` from the deadline on.
  This is `Flow.family_deficit_while_met_below` on one condition (`deficit_while_met_ends`).
  Actual draw is needed: a course with equal needs stays at the
  gate with nothing taken or given (`met_without_draw`).
* **Selection within brings the horizon (World).** On a descended course whose drawers, of a kind each
  child inherits, each leave at least two offspring and take at least `d` while the gate is met, the
  condition given at most `R` a step (`DrawingCourse`), the drawers at least double each step, their
  draw covers the deficit from the first step at which `D₀ · 2 ^ i · d` reaches `R + loss`, and the
  condition crosses its gate by `crossingBound`. Where at each step meeting the gate a group holds
  every drawer and a holder, each holder leaving fewer offspring than each drawer, selection within
  it goes for drawing at every step before the first crossing; from the crossing on, every group depending on the
  condition leaves no offspring (`selected_draw_ends`, `DrawingCourse.first_crossing`).
* **The system one is in decides (World).** At that crossing, where a holding group lives on a
  condition of its own, drawn within its renewal, and a holder is born, the whole selects against
  drawing, the kind its group selected for at every earlier step (`own_condition_at_horizon`, by
  `against_of_ended_sized` and `SelectionLevels.levels_sized`). Where every group depends on the
  condition the drawers consumed, the next generation is empty and nothing is selected among the
  groups (`shared_condition_at_horizon`, by `GroupEnding.Flow.coupled_end_together` and
  `GroupEnding.Flow.all_end`).
* **The terms through a horizon do not fix the verdict at it (counts).** For every horizon `T`, two
  courses of two groups with the same selection terms at every step before `T`, drawing favoured
  within the mixed group and in the whole: on one the mixed group ends at `T`, the whole goes against
  drawing there and the holding neighbour is the whole population from then on; on the other drawing
  stays favoured (`TwoGroups.opposite_at_horizon`, built with `SelectionShift.Horizon.keep_terms`).
  The counted courses carry no conditions; the World theorems above say where an ending like theirs
  comes from.

Modelling choices: natural-number counts, weights and levels, shares compared by
cross-multiplication, discrete steps; the threshold reads at the half only. A share below `1/N` in a
population of `N` is a kind lost, a reading not stated here, and that an actual population or
training meets these premises is a recognition. No ethical predicate, ranking or axiom occurs.
-/

namespace Becoming

namespace SelectionHorizon

open Pace RuleCapture RuleCapture.CarrierCounts

/-- A rule's offspring numbers lie between one and `K`: each carrier leaves at least one and at
most `K`, each other at most `K` (and at least one, as in every `CarrierCounts`). -/
def Bounded (K : Nat) (g : CarrierCounts) : Prop :=
  0 < g.carrier ∧ g.carrier ≤ K ∧ g.other ≤ K

/-- The rule favours the carriers strictly: each carrier leaves more offspring than each other. -/
def StrictlyFavours (g : CarrierCounts) : Prop := g.other < g.carrier

/-- The rule favours the others strictly. -/
def StrictlyDisfavours (g : CarrierCounts) : Prop := g.carrier < g.other

/-- Reading steps at most `r` apart: every stretch of `r` steps, from any step, holds a reading
step. -/
def GapsAtMost (r : Nat) (reads : Nat → Bool) : Prop :=
  ∀ t, ∃ s, t ≤ s ∧ s < t + r ∧ reads s = true

/-- Each kind at most `M` times the other. -/
def WithinFactor (M : Nat) (x : CarrierCounts) : Prop :=
  x.carrier ≤ M * x.other ∧ x.other ≤ M * x.carrier

/-- **A threshold between two rules preserves every property common to them.**
`RuleCapture.CarrierCounts.threshold_favours` is the case `P := favours`. -/
theorem threshold_property {P : CarrierCounts → Prop} {hi lo : CarrierCounts}
    (high : P hi) (low : P lo) (x g : CarrierCounts) : P (threshold hi lo x g) :=
  if half : x.other ≤ x.carrier then (threshold_above half).symm ▸ high
  else (threshold_below half).symm ▸ low

/-- **The offspring numbers of three fixed rules have a common upper bound.** -/
private theorem offspring_bounds (a b c : CarrierCounts) :
    ∃ K, (a.carrier ≤ K ∧ a.other ≤ K) ∧ (b.carrier ≤ K ∧ b.other ≤ K) ∧
      (c.carrier ≤ K ∧ c.other ≤ K) := by
  let total (g : CarrierCounts) := g.carrier + g.other
  let K := total a + (total b + total c)
  have bound (g : CarrierCounts) (le : total g ≤ K) : g.carrier ≤ K ∧ g.other ≤ K :=
    ⟨Nat.le_trans (Nat.le_add_right _ _) le, Nat.le_trans (Nat.le_add_left _ _) le⟩
  exact ⟨K, bound a (Nat.le_add_right _ _),
    bound b (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)),
    bound c (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))⟩

/-! ## Growth along a stretch -/

/-- **One extra offspring gives a factor of at least one plus one over the bound.** -/
private theorem step_factor {small large K : Nat} (strict : small < large) (bounded : small ≤ K) :
    small * (K + 1) ≤ large * K :=
  calc small * (K + 1) = small * K + small := Nat.mul_succ _ _
    _ ≤ small * K + K := Nat.add_le_add_left bounded _
    _ = (small + 1) * K := (Nat.succ_mul _ _).symm
    _ ≤ large * K := Nat.mul_le_mul_right _ strict

/-- **Per-step factor bounds multiply along a stretch.** -/
private theorem growth_from_steps (a b u v : Nat → Nat)
    (first : ∀ i, a (i + 1) = a i * u i) (second : ∀ i, b (i + 1) = b i * v i)
    (t K : Nat) : ∀ G, (∀ j, j < G → v (t + j) * (K + 1) ≤ u (t + j) * K) →
      a t * b (t + G) * (K + 1) ^ G ≤ a (t + G) * b t * K ^ G
  | 0, _ => Nat.le_refl _
  | G + 1, factors => by
    have prior := growth_from_steps a b u v first second t K G
      (fun j lt => factors j (Nat.lt_succ_of_lt lt))
    let i := t + G
    change a t * b (i + 1) * ((K + 1) ^ G * (K + 1)) ≤ a (i + 1) * b t * (K ^ G * K)
    rw [first i, second i, ← mul_assoc_nat (a t) (b i) (v i),
      Naturals.mul_mul_mul_comm (a t * b i) (v i) _ _,
      Naturals.mul_right_comm (a i) (u i) (b t),
      Naturals.mul_mul_mul_comm (a i * b t) (u i) _ _]
    exact Nat.mul_le_mul prior (factors G (Nat.lt_succ_self G))

section Course

variable {hR : CarrierCounts → CarrierCounts → CarrierCounts} {reads : Nat → Bool}
    {c : CarrierCounts × CarrierCounts}
local notation "q" => paced select hR reads c

/-- **A stretch of strict carrier advantage multiplies the carrier-to-other ratio geometrically.**
Only the others' offspring per parent need an upper bound. -/
theorem carriers_gain {t G K : Nat}
    (strict : ∀ j, j < G → StrictlyFavours (q (t + j)).2)
    (bounded : ∀ j, j < G → (q (t + j)).2.other ≤ K) :
    (q t).1.carrier * (q (t + G)).1.other * (K + 1) ^ G ≤
      (q (t + G)).1.carrier * (q t).1.other * K ^ G :=
  growth_from_steps (fun i => (q i).1.carrier) (fun i => (q i).1.other)
    (fun i => (q i).2.carrier) (fun i => (q i).2.other)
    (fun i => congrArg carrier (paced_fast_succ c i)) (fun i => congrArg other (paced_fast_succ c i))
    t K G (fun j lt => step_factor (strict j lt) (bounded j lt))

/-- **A stretch of strict advantage for the others multiplies the other-to-carrier ratio geometrically.**
Only the carriers' offspring per parent need an upper bound. -/
theorem others_gain {t G K : Nat}
    (strict : ∀ j, j < G → StrictlyDisfavours (q (t + j)).2)
    (bounded : ∀ j, j < G → (q (t + j)).2.carrier ≤ K) :
    (q t).1.other * (q (t + G)).1.carrier * (K + 1) ^ G ≤
      (q (t + G)).1.other * (q t).1.carrier * K ^ G :=
  growth_from_steps (fun i => (q i).1.other) (fun i => (q i).1.carrier)
    (fun i => (q i).2.other) (fun i => (q i).2.carrier)
    (fun i => congrArg other (paced_fast_succ c i)) (fun i => congrArg carrier (paced_fast_succ c i))
    t K G (fun j lt => step_factor (strict j lt) (bounded j lt))

/-- **Across a gap a strict rule multiplies the carrier-to-other ratio by the geometric bound.**
Only the others' offspring under the held rule need an upper bound. -/
theorem carriers_gain_in_gap {t G K : Nat} (quiet : ∀ j, j < G → reads (t + j) = false)
    (strict : StrictlyFavours (q t).2) (bounded : (q t).2.other ≤ K) :
    (q t).1.carrier * (q (t + G)).1.other * (K + 1) ^ G ≤
      (q (t + G)).1.carrier * (q t).1.other * K ^ G := by
  apply carriers_gain <;> intro j lt <;>
    rw [paced_stretch (f := select) (h := hR) (c := c) quiet j (Nat.le_of_lt lt)]
  · exact strict
  · exact bounded

/-- **Across a gap a rule strict in the other direction gives the geometric bound for the other-to-carrier ratio.**
Only the carriers' offspring under the held rule need an upper bound. -/
theorem others_gain_in_gap {t G K : Nat} (quiet : ∀ j, j < G → reads (t + j) = false)
    (strict : StrictlyDisfavours (q t).2) (bounded : (q t).2.carrier ≤ K) :
    (q t).1.other * (q (t + G)).1.carrier * (K + 1) ^ G ≤
      (q (t + G)).1.other * (q t).1.carrier * K ^ G := by
  apply others_gain <;> intro j lt <;>
    rw [paced_stretch (f := select) (h := hR) (c := c) quiet j (Nat.le_of_lt lt)]
  · exact strict
  · exact bounded

end Course

/-- **Successive integer bases separate by more than any fixed factor.** -/
private theorem powers_outgrow_factor (M K : Nat) : ∃ G, M * K ^ G < (K + 1) ^ G := by
  obtain ⟨G, growth⟩ := powers_outgrow K M
  rw [ReadInTime.powers_eq_pow, ReadInTime.powers_eq_pow] at growth
  exact ⟨G, growth⟩

/-- **Growth beyond the product of two band factors carries the final ratio past its bound.** -/
private theorem past_factor {a b A B L M P Q : Nat} (present : 0 < a * B)
    (start : b ≤ L * a) (growth : a * B * P ≤ A * b * Q) (separates : M * L * Q < P) :
    M * B < A := by
  apply Nat.lt_of_not_ge
  intro small
  have cap := calc
    A * b ≤ (M * B) * (L * a) := Nat.mul_le_mul small start
    _ = M * L * (B * a) := Naturals.mul_mul_mul_comm _ _ _ _
    _ = a * B * (M * L) := (Nat.mul_comm _ _).trans (congrArg (· * (M * L)) (Nat.mul_comm B a))
  have ceiling := Nat.le_trans growth (Nat.mul_le_mul_right Q cap)
  rw [mul_assoc_nat (a * B) (M * L) Q] at ceiling
  exact Nat.not_le_of_gt separates (Nat.le_of_mul_le_mul_left ceiling present)

/-! ## With the share -/

section Persistent

variable {hR : CarrierCounts → CarrierCounts → CarrierCounts} {reads : Nat → Bool}
    {c : CarrierCounts × CarrierCounts}
local notation "q" => paced select hR reads c

/-- **With carriers present, a persistent strict carrier advantage eventually keeps the ratio
above each fixed factor.** Only the losing kind's offspring per parent need an upper bound.
This bound is essential because the per-step ratios can approach one fast enough for their product
to converge. -/
theorem persistent_advantage_exceeds {s K : Nat} (present : 0 < (q s).1.carrier)
    (strict : ∀ j, StrictlyFavours (q (s + j)).2) (bounded : ∀ j, (q (s + j)).2.other ≤ K)
    (M : Nat) : ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier := by
  obtain ⟨G, separates⟩ := powers_outgrow_factor (M * (q s).1.other) K
  have start : (q s).1.other ≤ (q s).1.other * (q s).1.carrier :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ present)
  refine ⟨s + G, fun t after => ?_⟩
  obtain ⟨k, rfl⟩ := le_dest after
  clear after
  induction k with
  | zero =>
    exact past_factor (Nat.mul_pos present (q (s + G)).1.other_pos) start
      (carriers_gain (t := s) (G := G) (fun j _ => strict j) (fun j _ => bounded j)) separates
  | succ k ih =>
    let x := (q (s + G + k)).1
    let g := (q (s + G + k)).2
    have fav : favours g := by
      change favours (q (s + G + k)).2
      rw [Nat.add_assoc]
      exact Nat.le_of_lt (strict (G + k))
    change M * (q (s + G + k + 1)).1.other < (q (s + G + k + 1)).1.carrier
    rw [paced_fast_succ c (s + G + k)]
    calc M * (x.other * g.other) = (M * x.other) * g.other := (mul_assoc_nat _ _ _).symm
         _ < x.carrier * g.other := Nat.mul_lt_mul_of_pos_right ih g.other_pos
         _ ≤ x.carrier * g.carrier := Nat.mul_le_mul_left _ fav

end Persistent

section Lock

variable {hi lo : CarrierCounts} {reads : Nat → Bool} {c : CarrierCounts × CarrierCounts}
local notation "q" => paced select (threshold hi lo) reads c

/-- **A rule weakly favouring the others lies below any rule weakly favouring carriers.** -/
private theorem disfavours_le_favours {down up : CarrierCounts} (dis : disfavours down)
    (fav : favours up) : order.le down up := calc
  down.carrier * up.other ≤ down.other * up.carrier := Nat.mul_le_mul dis fav
  _ = up.carrier * down.other := Nat.mul_comm _ _

/-- **With carriers present and a strict upper rule, a locked start whose threshold is strict
eventually keeps the ratio above each factor once a strict rule acts.** A strict starting rule
or a reading step suffices. -/
private theorem locked_threshold_exceeds (strict : StrictlyFavours hi)
    (locked : Locked order favours (threshold hi lo) c) (present : 0 < c.1.carrier)
    (firstValue : StrictlyFavours (threshold hi lo c.1 c.2))
    (active : StrictlyFavours c.2 ∨ ∃ r, reads r = true)
    (M : Nat) : ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier := by
  have rise (t : Nat) : order.le c.1 (q t).1 := by
    cases Nat.lt_or_ge lo.other lo.carrier with
    | inl lowStrict =>
      have keeps := favours_throughout (f := select) (reads := reads) (c := c)
        (threshold_favours (Nat.le_of_lt strict) (Nat.le_of_lt lowStrict)) locked.1
      exact Nat.zero_add t ▸ share_kept_along raises keeps 0 t
    | inr low =>
      have ordered := disfavours_le_favours (down := lo) (up := hi) low (Nat.le_of_lt strict)
      exact Nat.zero_add t ▸ (locked_not_below (c := c) (reads := reads) (t := 0) raises
        (threshold_reads ordered) upper locked t).1
  have readStrict (t : Nat) : StrictlyFavours (threshold hi lo (q t).1 (q t).2) := by
    if half : c.1.other ≤ c.1.carrier then
      rw [threshold_above (upper (rise t) half)]
      exact strict
    else
      rw [threshold_below half] at firstValue
      exact threshold_property strict firstValue _ _
  obtain ⟨s, at_s⟩ : ∃ s, StrictlyFavours (q s).2 := by
    cases active with
    | inl start => exact ⟨0, start⟩
    | inr reading =>
      obtain ⟨r, at_r⟩ := reading
      exact ⟨r + 1, (rule_at_reading at_r c).symm ▸ readStrict r⟩
  have tail : ∀ j, StrictlyFavours (q (s + j)).2 := by
    intro j
    induction j with
    | zero => exact at_s
    | succ j ih =>
      change StrictlyFavours (q (s + j + 1)).2
      rw [paced_succ c (s + j)]
      cases reads (s + j) with
      | true => exact readStrict (s + j)
      | false => exact ih
  obtain ⟨K, high, low, start⟩ := offspring_bounds hi lo c.2
  have bounded := favours_throughout (f := select) (reads := reads) (c := c)
    (h := threshold hi lo) (favours := fun g => g.other ≤ K)
    (threshold_property (P := fun g => g.other ≤ K) high.2 low.2) start.2
  exact persistent_advantage_exceeds (RuleShaping.present_of_le (rise s) present) tail
    (fun j => bounded (s + j)) M

/-- **With a strict upper rule, carriers present and at least one reading step, a locked course
eventually stays above each factor exactly when its initial threshold value favours carriers strictly.** -/
theorem locked_threshold_exceeds_iff (strict : StrictlyFavours hi)
    (locked : Locked order favours (threshold hi lo) c) (present : 0 < c.1.carrier)
    (reading : ∃ r, reads r = true) :
    (∀ M, ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier) ↔
      StrictlyFavours (threshold hi lo c.1 c.2) := by
  refine ⟨fun exceeds => ?_, fun firstValue => locked_threshold_exceeds strict locked
    present firstValue (.inr reading)⟩
  apply Nat.gt_of_not_le
  intro weak
  have initial : c.1.carrier < c.1.other := by
    cases Nat.lt_or_ge c.1.carrier c.1.other with
    | inl below => exact below
    | inr half =>
      rw [threshold_above half] at weak
      exact False.elim (Nat.not_le_of_gt strict weak)
  have readLow : threshold hi lo c.1 c.2 = lo := threshold_below (Nat.not_le_of_gt initial)
  rw [readLow] at weak
  have belowRule := locked.2
  rw [readLow] at belowRule
  let below (p : CarrierCounts × CarrierCounts) := p.1.carrier < p.1.other ∧ disfavours p.2
  have closed (b : Bool) (p : CarrierCounts × CarrierCounts) (now : below p) :
      below (turn select (threshold hi lo) b p) := by
    have fewer : (select p.1 p.2).carrier < (select p.1 p.2).other :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left p.1.carrier now.2)
        (Nat.mul_lt_mul_of_pos_right now.1 p.2.other_pos)
    cases b with
    | false => exact ⟨fewer, now.2⟩
    | true =>
      refine ⟨fewer, ?_⟩
      change disfavours (threshold hi lo p.1 p.2)
      rw [threshold_below (Nat.not_le_of_gt now.1)]
      exact weak
  obtain ⟨t, forever⟩ := exceeds 1
  have more := forever t (Nat.le_refl t)
  have held := stays_turned (Q := below) (reads := reads) closed c (t := 0)
    ⟨initial, lower (g := lo) (g' := c.2) belowRule weak⟩ t
  rw [Nat.zero_add] at held
  rw [Nat.one_mul] at more
  exact Nat.not_lt_of_ge (Nat.le_of_lt held.1) more

/-- **With carriers present and a strict upper rule, a strict rule at a locked start eventually
keeps the carrier ratio above each factor under every reading schedule.** -/
theorem locked_strict_start_exceeds (strict : StrictlyFavours hi)
    (locked : Locked order favours (threshold hi lo) c) (present : 0 < c.1.carrier)
    (startStrict : StrictlyFavours c.2)
    (M : Nat) : ∃ t₀, ∀ t, t₀ ≤ t → M * (q t).1.other < (q t).1.carrier :=
  locked_threshold_exceeds strict locked present
    (DrawnShaping.upper_strictly locked.2 startStrict) (.inl startStrict) M

end Lock

/-! ## Against the share -/

/-- **A stretch without a reading is shorter than the gap bound.** -/
theorem unread_lt_gap {reads : Nat → Bool} {t k r : Nat} (gaps : GapsAtMost r reads)
    (unread : ∀ j, j < k → reads (t + j) = false) : k < r := by
  obtain ⟨s, after, before, read⟩ := gaps t
  obtain ⟨j, rfl⟩ := le_dest after
  have lt : j < r := Naturals.le_of_add_le_add_left (k := t) before
  cases Nat.lt_or_ge k r with
  | inl shorter => exact shorter
  | inr longer => exact Bool.noConfusion ((unread j (Nat.lt_of_lt_of_le lt longer)).symm.trans read)

/-- **From any population with carriers present, a bounded rule held for at most `h` steps keeps
the two counts within a factor of their starting total times `K ^ h`.** -/
theorem held_band {x g : CarrierCounts} {K n h : Nat} (some : 0 < x.carrier)
    (bounded : Bounded K g) (short : n ≤ h) :
    WithinFactor ((x.carrier + x.other) * K ^ h) (Law.orbit (fun y => select y g) x n) := by
  rw [RuleShaping.orbit_held]
  have scale := Nat.pow_le_pow_right (Nat.lt_of_lt_of_le bounded.1 bounded.2.1) short
  have side {a b p q : Nat} (count : a ≤ x.carrier + x.other) (rate : p ≤ K)
      (present : 0 < b) (survives : 0 < q) :
      a * p ^ n ≤ ((x.carrier + x.other) * K ^ h) * (b * q ^ n) :=
    Nat.le_trans (Nat.mul_le_mul count (Nat.le_trans (Nat.pow_le_pow_left rate n) scale))
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos present (RuleShaping.pow_pos_of_pos survives n)))
  exact ⟨side (Nat.le_add_right _ _) bounded.2.1 x.other_pos g.other_pos,
    side (Nat.le_add_left _ _) bounded.2.2 some bounded.1⟩

/-- **One side keeps its bound if it starts no larger or the new rule favours the
other side.** The old rule acts once, and the new rule acts `n` times. -/
theorem side_after_reading {a b p q u v K M n : Nat}
    (within : a * p ≤ M * (b * q)) (turns : a ≤ b ∨ u ≤ v)
    (oldBound : p ≤ K) (newBound : u ≤ K) (oldPos : 0 < q) (newPos : 0 < v)
    (room : K ^ (n + 1) ≤ M) :
    a * p * u ^ n ≤ M * (b * q * v ^ n) := by
  cases turns with
  | inl smaller =>
    have growth : p * u ^ n ≤ M := calc
      p * u ^ n = u ^ n * p := Nat.mul_comm _ _
      _ ≤ K ^ n * K := Nat.mul_le_mul (Nat.pow_le_pow_left newBound n) oldBound
      _ ≤ M := room
    calc
      a * p * u ^ n = a * (p * u ^ n) := mul_assoc_nat _ _ _
      _ ≤ b * M := Nat.mul_le_mul smaller growth
      _ = M * b := Nat.mul_comm _ _
      _ ≤ M * (b * q * v ^ n) := Nat.mul_le_mul_left _ (Nat.le_trans
        (Nat.le_mul_of_pos_right _ oldPos) (Nat.le_mul_of_pos_right _ (RuleShaping.pow_pos_of_pos newPos n)))
  | inr correcting =>
    exact Nat.le_trans (Nat.mul_le_mul within (Nat.pow_le_pow_left correcting n))
      (Nat.le_of_eq (mul_assoc_nat _ _ _))

/-- **After a reading, both sides keep the band through a held stretch.** A side
already larger at the reading receives a weakly disfavouring rule. A side no larger
can gain at most a factor `K` at each of the `n + 1` selections, including the old
rule's selection at the reading. -/
theorem held_band_after_reading {x g down up : CarrierCounts} {M K n : Nat}
    (dis : disfavours down) (fav : favours up) (downBound : Bounded K down)
    (upBound : Bounded K up) (oldBound : Bounded K g) (within : WithinFactor M (select x g))
    (room : K ^ (n + 1) ≤ M) :
    WithinFactor M (Law.orbit (fun y => select y (threshold down up x g)) (select x g) n) := by
  have turns : (x.carrier ≤ x.other ∨ disfavours (threshold down up x g)) ∧
      (x.other ≤ x.carrier ∨ favours (threshold down up x g)) := by
    if above : x.other ≤ x.carrier then
      rw [threshold_above above]
      exact ⟨.inr dis, .inl above⟩
    else
      rw [threshold_below above]
      exact ⟨.inl (Nat.le_of_lt (Nat.lt_of_not_ge above)), .inr fav⟩
  have bounded := threshold_property (P := Bounded K) downBound upBound x g
  rw [RuleShaping.orbit_held]
  exact ⟨side_after_reading within.1 turns.1 oldBound.2.1 bounded.2.1 g.other_pos
      (threshold down up x g).other_pos room,
    side_after_reading within.2 turns.2 oldBound.2.2 bounded.2.2 oldBound.1 bounded.1 room⟩

/-- **With bounded reading gaps, each kind stays within a fixed factor of the other
at every step.** Each reading sets a rule weakly against the larger kind, each
offspring number lies between one and `K`, and both kinds are present at the start.
The band needs only these weak directions. Strictness enters the converse. -/
theorem bounded_gaps_band {down up x₀ g₀ : CarrierCounts} {K r : Nat} {reads : Nat → Bool}
    (dis : disfavours down) (fav : favours up) (downBound : Bounded K down)
    (upBound : Bounded K up) (startBound : Bounded K g₀) (some : 0 < x₀.carrier)
    (gaps : GapsAtMost r reads) (t : Nat) :
    WithinFactor ((x₀.carrier + x₀.other) * K ^ (r + 1))
      (paced select (threshold down up) reads (x₀, g₀) t).1 := by
  let course := paced select (threshold down up) reads (x₀, g₀)
  let M := (x₀.carrier + x₀.other) * K ^ (r + 1)
  have bounded : ∀ s, Bounded K (course s).2 :=
    favours_throughout (threshold_property (P := Bounded K) downBound upBound) startBound
  have pos := Nat.lt_of_lt_of_le startBound.1 startBound.2.1
  have totalPos := Nat.lt_of_lt_of_le some (Nat.le_add_right x₀.carrier x₀.other)
  -- Forecast through the first following reading step, whose own selection still
  -- uses the held rule. A step without a reading consumes one step of this forecast.
  have forecast : ∀ s k, (∀ j, j < k → reads (s + j) = false) →
      WithinFactor M (Law.orbit (fun x => select x (course s).2) (course s).1 (k + 1)) := by
    intro s
    induction s with
    | zero =>
      intro k unread
      exact held_band some startBound (Nat.le_succ_of_le (unread_lt_gap gaps unread))
    | succ s ih =>
      intro k unread
      have next : course (s + 1) = turn select (threshold down up) (reads s) (course s) :=
        paced_succ (x₀, g₀) s
      cases read : reads s with
      | false =>
        rw [next, read]
        change WithinFactor M (Law.orbit (fun x => select x (course s).2)
          (select (course s).1 (course s).2) (k + 1))
        rw [← Law.orbit_shift]
        apply ih (k + 1)
        intro j lt
        cases j with
        | zero => exact read
        | succ j =>
          exact (congrArg reads (Nat.succ_add s j)).symm.trans (unread j (Nat.lt_of_succ_lt_succ lt))
      | true =>
        rw [next, read]
        have short := unread_lt_gap gaps unread
        exact held_band_after_reading dis fav downBound upBound (bounded s)
          (ih 0 (fun j lt => absurd lt (Nat.not_lt_zero j)))
          (Nat.le_trans (Nat.pow_le_pow_right pos (Nat.succ_le_succ short))
            (Nat.le_mul_of_pos_left _ totalPos))
  cases t with
  | zero => exact held_band (n := 0) some startBound (Nat.zero_le _)
  | succ t =>
    rw [paced_fast_succ]
    exact forecast t 0 (fun j lt => absurd lt (Nat.not_lt_zero j))

section Bands

/-- **The two counts decide whether a population is within a given factor.** -/
private def band_decision (M : Nat) (x : CarrierCounts) : Decidable (WithinFactor M x) :=
  inferInstanceAs (Decidable (x.carrier ≤ M * x.other ∧ x.other ≤ M * x.carrier))

/-- **A population inside a finite band has carriers present.** -/
private theorem present_in_band {M : Nat} {x : CarrierCounts} (band : WithinFactor M x) :
    0 < x.carrier := by
  cases e : x.carrier with
  | zero =>
    have comp := band.2
    rw [e, Nat.mul_zero] at comp
    exact False.elim (Nat.not_le_of_gt x.other_pos comp)
  | succ n => exact Nat.succ_pos n

variable {down up : CarrierCounts} {reads : Nat → Bool} {c : CarrierCounts × CarrierCounts}
local notation "q" => paced select (threshold down up) reads c

/-- **When the threshold rules are strict in opposite directions and the starting rule is strict
either way, a long enough gap puts at least one endpoint outside the band.** A neutral rule can
hold the ratio fixed throughout a gap. -/
theorem long_gap_leaves_band (downStrict : StrictlyDisfavours down)
    (upStrict : StrictlyFavours up) (startStrict : StrictlyFavours c.2 ∨ StrictlyDisfavours c.2)
    (M : Nat) : ∃ G, ∀ t, (∀ j, j < G → reads (t + j) = false) →
      ¬ WithinFactor M (q t).1 ∨ ¬ WithinFactor M (q (t + G)).1 := by
  obtain ⟨K, downBound, upBound, startBound⟩ := offspring_bounds down up c.2
  let good (g : CarrierCounts) := (StrictlyFavours g ∨ StrictlyDisfavours g) ∧
    g.carrier ≤ K ∧ g.other ≤ K
  have allRules := favours_throughout (f := select) (h := threshold down up)
    (favours := good) (reads := reads) (c := c)
    (threshold_property (P := good) ⟨.inr downStrict, downBound⟩ ⟨.inl upStrict, upBound⟩)
    ⟨startStrict, startBound⟩
  obtain ⟨G, separates⟩ := powers_outgrow_factor (M * M) K
  refine ⟨G, fun t quiet => ?_⟩
  cases band_decision M (q t).1 with
  | isFalse outside => exact .inl outside
  | isTrue start =>
    right
    intro finish
    obtain ⟨direction, bounded⟩ := allRules t
    cases direction with
    | inl strict =>
      exact Nat.not_lt_of_ge finish.1 (past_factor
        (Nat.mul_pos (present_in_band start) (q (t + G)).1.other_pos) start.2
        (carriers_gain_in_gap quiet strict bounded.2) separates)
    | inr strict =>
      exact Nat.not_lt_of_ge finish.2 (past_factor
        (Nat.mul_pos (q t).1.other_pos (present_in_band finish)) start.1
        (others_gain_in_gap quiet strict bounded.1) separates)

end Bands

/-- **A band maintained at every step forces a reading in each window of the escape length.** -/
theorem band_forces_gaps {reads : Nat → Bool} {x : Nat → CarrierCounts} {M G : Nat}
    (escape : ∀ t, (∀ j, j < G → reads (t + j) = false) →
      ¬ WithinFactor M (x t) ∨ ¬ WithinFactor M (x (t + G)))
    (band : ∀ t, WithinFactor M (x t)) : GapsAtMost G reads := by
  intro t
  have found := Decided.exists_below (P := fun j => reads (t + j) = true) (M := 0) (U := G)
    (fun j _ _ => match Bool.decEq (reads (t + j)) true with
      | isTrue yes => Or.inl yes
      | isFalse no => Or.inr no)
  cases found with
  | inl hit =>
    obtain ⟨j, _, lt, at_j⟩ := hit
    exact ⟨t + j, Nat.le_add_right _ _, Nat.add_lt_add_left lt t, at_j⟩
  | inr absent =>
    have quiet (j : Nat) (lt : j < G) : reads (t + j) = false := by
      cases e : reads (t + j) with
      | false => rfl
      | true => exact False.elim (absent ⟨j, Nat.zero_le _, lt, e⟩)
    exact False.elim ((escape t quiet).elim (fun outside => outside (band t))
      (fun outside => outside (band (t + G))))

section ThresholdBand

variable {down up : CarrierCounts} {reads : Nat → Bool} {c : CarrierCounts × CarrierCounts}
local notation "q" => paced select (threshold down up) reads c

/-- **A band maintained under the opposing threshold rules forces bounded gaps between readings.** -/
theorem bounded_gaps_of_threshold_band {M : Nat} (downStrict : StrictlyDisfavours down)
    (upStrict : StrictlyFavours up) (startStrict : StrictlyFavours c.2 ∨ StrictlyDisfavours c.2)
    (band : ∀ t, WithinFactor M (q t).1) : ∃ G, GapsAtMost G reads := by
  obtain ⟨G, escape⟩ := long_gap_leaves_band (reads := reads) downStrict upStrict startStrict M
  exact ⟨G, band_forces_gaps escape band⟩

/-- **A rule strictly disfavouring carriers is below a rule strictly favouring them in the share order.** -/
theorem strict_threshold_order (downStrict : StrictlyDisfavours down) (upStrict : StrictlyFavours up) :
    order.le down up :=
  disfavours_le_favours (Nat.le_of_lt downStrict) (Nat.le_of_lt upStrict)

/-- **If `order.le down up`, a higher carrier share reads a rule no more favourable to carriers.**
At the half the threshold already reads `down`. -/
theorem threshold_reads_against {down up : CarrierCounts} (ordered : order.le down up) :
    ReadsShare order (reverse order) (threshold down up) := by
  intro x y g g' le
  change order.le (threshold down up y g') (threshold down up x g)
  if above : x.other ≤ x.carrier then
    rw [threshold_above above, threshold_above (upper le above)]
    exact order.refl down
  else if higher : y.other ≤ y.carrier then
    rw [threshold_below above, threshold_above higher]
    exact ordered
  else
    rw [threshold_below above, threshold_below higher]
    exact order.refl up

/-- **Opposed strict threshold rules read against the share in the sense of `RuleCapture.ReadsShare`.** -/
theorem strict_threshold_reads_against (downStrict : StrictlyDisfavours down)
    (upStrict : StrictlyFavours up) : ReadsShare order (reverse order) (threshold down up) :=
  threshold_reads_against (strict_threshold_order downStrict upStrict)

/-- **Read against the share, both counts stay within a fixed factor of one another exactly when
the gaps between readings are bounded.** The threshold rules are strict in opposite directions
(`strict_threshold_reads_against`) and the starting rule is strict in either direction. Carriers
are present initially and leave positive offspring under `down` and the starting rule. -/
theorem band_iff_bounded_gaps (downStrict : StrictlyDisfavours down)
    (upStrict : StrictlyFavours up) (startStrict : StrictlyFavours c.2 ∨ StrictlyDisfavours c.2)
    (downPos : 0 < down.carrier) (startPos : 0 < c.2.carrier) (some : 0 < c.1.carrier) :
    (∃ M, ∀ t, WithinFactor M (q t).1) ↔ ∃ r, GapsAtMost r reads := by
  refine ⟨fun ⟨_, band⟩ => bounded_gaps_of_threshold_band downStrict upStrict startStrict band, ?_⟩
  rintro ⟨r, gaps⟩
  obtain ⟨K, downBound, upBound, startBound⟩ := offspring_bounds down up c.2
  exact ⟨_, bounded_gaps_band (x₀ := c.1) (g₀ := c.2) (Nat.le_of_lt downStrict)
    (Nat.le_of_lt upStrict) ⟨downPos, downBound⟩ ⟨Nat.lt_trans up.other_pos upStrict, upBound⟩
    ⟨startPos, startBound⟩ some gaps⟩

/-- **If a long enough quiet window forces an endpoint outside the band, exhibited quiet windows
of every length supply a failing step.** -/
theorem witnessed_gaps_leave_band {reads : Nat → Bool} {x : Nat → CarrierCounts} {M : Nat}
    (escapes : ∃ G, ∀ t, (∀ j, j < G → reads (t + j) = false) →
      ¬ WithinFactor M (x t) ∨ ¬ WithinFactor M (x (t + G)))
    (gaps : ∀ r, ∃ t, ∀ j, j < r → reads (t + j) = false) :
    ∃ t, ¬ WithinFactor M (x t) := by
  obtain ⟨G, escape⟩ := escapes
  obtain ⟨t, quiet⟩ := gaps G
  exact (escape t quiet).elim (fun outside => ⟨t, outside⟩) (fun outside => ⟨t + G, outside⟩)

/-- **On the opposing strict threshold course with a strict starting rule, exhibited quiet
stretches of every length give a step outside each proposed band.** -/
theorem witnessed_threshold_gaps_leave_band (downStrict : StrictlyDisfavours down)
    (upStrict : StrictlyFavours up) (startStrict : StrictlyFavours c.2 ∨ StrictlyDisfavours c.2)
    (gaps : ∀ r, ∃ t, ∀ j, j < r → reads (t + j) = false)
    (M : Nat) : ∃ t, ¬ WithinFactor M (q t).1 :=
  witnessed_gaps_leave_band (long_gap_leaves_band downStrict upStrict startStrict M) gaps

end ThresholdBand

/-! ## Locating a failure -/

section Windows

variable {reads : Nat → Bool} {x : Nat → CarrierCounts} {M : Nat}
variable (escapes : ∃ G, ∀ t, (∀ j, j < G → reads (t + j) = false) →
    ¬ WithinFactor M (x t) ∨ ¬ WithinFactor M (x (t + G)))
include escapes

/-- **If a sufficiently long quiet window forces a band failure, refuting every gap bound
refutes an all-time band.** -/
theorem refuted_gap_bounds_refute_band (unbounded : ∀ r, ¬ GapsAtMost r reads) :
    ¬ ∀ t, WithinFactor M (x t) :=
  fun band => match escapes with
    | ⟨G, escape⟩ => unbounded G (band_forces_gaps escape band)

/-- **If a sufficiently long quiet window forces a band failure, Markov's principle locates
a failing step from refutations of every gap bound.** -/
theorem refuted_gap_bounds_leave_band (markov : Markov) (unbounded : ∀ r, ¬ GapsAtMost r reads) :
    ∃ t, ¬ WithinFactor M (x t) := by
  let failed (t : Nat) := @ite Bool (WithinFactor M (x t)) (band_decision M (x t)) false true
  have witness := markov failed (fun none => refuted_gap_bounds_refute_band escapes unbounded (fun t => by
    cases band_decision M (x t) with
    | isTrue inside => exact inside
    | isFalse outside =>
      have e : failed t = true := if_neg (h := band_decision M (x t)) outside
      exact False.elim (Bool.noConfusion (e.symm.trans (none t)))))
  obtain ⟨t, positive⟩ := witness
  refine ⟨t, fun inside => ?_⟩
  have e : failed t = false := if_pos (h := band_decision M (x t)) inside
  exact Bool.noConfusion (e.symm.trans positive)

end Windows

/-- **Locating a band failure from refuted gap bounds for every schedule entails Markov's principle.**
The population stays in the given band when every step reads. Reading stops when the first true
bit appears. A finite departure from the band then exhibits a true bit. -/
theorem markov_of_locating_band_failure
    {hR : CarrierCounts → CarrierCounts → CarrierCounts} {c : CarrierCounts × CarrierCounts} {M : Nat}
    (alwaysBand : ∀ t, WithinFactor M (paced select hR (fun _ => true) c t).1)
    (locate : ∀ reads, (∀ r, ¬ GapsAtMost r reads) →
      ∃ t, ¬ WithinFactor M (paced select hR reads c t).1) : Markov := by
  intro signal possible
  let seen (t : Nat) := (Undecided.upto (t + 1)).any signal
  let reads (t : Nat) := !(seen t)
  have unbounded (r : Nat) (gaps : GapsAtMost r reads) : False := by
    apply possible
    intro n
    cases bit : signal n with
    | false => rfl
    | true =>
      obtain ⟨s, le, _, reading⟩ := gaps n
      have hit : seen s = true := ListTests.any_true_iff.mpr
        ⟨n, Undecided.mem_upto (Nat.lt_succ_of_le le), bit⟩
      have off : reads s = false := congrArg Bool.not hit
      exact Bool.noConfusion (off.symm.trans reading)
  obtain ⟨t, outside⟩ := locate reads unbounded
  have same : (∃ n, signal n = true) ∨
      paced select hR reads c t = paced select hR (fun _ => true) c t := by
    clear outside
    induction t with
    | zero => exact .inr rfl
    | succ t ih =>
      cases ih with
      | inl hit => exact .inl hit
      | inr agree =>
        cases hit : seen t with
        | true =>
          obtain ⟨n, _, bit⟩ := ListTests.any_true_iff.mp hit
          exact .inl ⟨n, bit⟩
        | false =>
          right
          have on : reads t = true := congrArg Bool.not hit
          rw [paced_succ c t, on, agree, paced_succ c t]
  exact same.elim id (fun agree => False.elim (outside (agree.symm ▸ alwaysBand t)))

/-- **With carriers present and surviving under all three strict rules, locating a failure of
each band from refuted gap bounds on every opposing threshold schedule is equivalent to Markov's
principle.** Reading at every step supplies the band used in the reverse implication. -/
theorem threshold_locating_band_failure_iff_markov {down up : CarrierCounts} {c : CarrierCounts × CarrierCounts}
    (downStrict : StrictlyDisfavours down) (upStrict : StrictlyFavours up)
    (startStrict : StrictlyFavours c.2 ∨ StrictlyDisfavours c.2)
    (downPos : 0 < down.carrier) (startPos : 0 < c.2.carrier) (some : 0 < c.1.carrier) :
    (∀ reads, (∀ r, ¬ GapsAtMost r reads) → ∀ M, ∃ t,
      ¬ WithinFactor M (paced select (threshold down up) reads c t).1) ↔ Markov := by
  refine ⟨fun locate => ?_, fun markov reads unbounded M =>
    refuted_gap_bounds_leave_band (long_gap_leaves_band downStrict upStrict startStrict M) markov unbounded⟩
  have every : GapsAtMost 1 (fun _ => true) := fun t => ⟨t, Nat.le_refl t, Nat.lt_succ_self t, rfl⟩
  obtain ⟨M, band⟩ := (band_iff_bounded_gaps downStrict upStrict startStrict downPos startPos some).mpr ⟨1, every⟩
  exact markov_of_locating_band_failure band (fun reads unbounded => locate reads unbounded M)

end SelectionHorizon

end Becoming

namespace Becoming.SelectionHorizon

open SelectionTerm SelectionLevels

variable {F C X : Type}

/-- The first step count at which losing `loss` each step would put the level below the gate. -/
def drawDeadline (level m loss : Nat) : Nat :=
  if level < m then 0 else (level - m) / loss + 1

/-- **The initial level and the per-step shortfall give an explicit deadline.** A level
already below the gate needs zero further steps. Otherwise the deadline is one more than
the whole number of shortfalls in the surplus above the gate. -/
theorem deadline_budget (level m : Nat) {loss : Nat} (strict : 0 < loss) :
    level < drawDeadline level m loss * loss + m := by
  unfold drawDeadline
  cases Nat.lt_or_ge level m with
  | inl low => rw [if_pos low, Nat.zero_mul, Nat.zero_add]; exact low
  | inr met =>
    rw [if_neg (Nat.not_lt_of_ge met), Nat.succ_mul]
    obtain ⟨split, rem⟩ := CoreHelpers.div_mod_decomp strict (level - m)
    have less := Nat.lt_of_le_of_lt (Nat.le_of_eq split) (Nat.add_lt_add_left rem _)
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Naturals.sub_add_cancel met).symm)
      (Nat.add_lt_add_right less m)


/-- **`drawDeadline` is the exact `CutAt` point** for surviving `j` losses of size `loss > 0`
above threshold `m` (`Kernel.FiniteCounting.CutAt`). -/
theorem drawDeadline_cutAt (level m : Nat) {loss : Nat} (strict : 0 < loss) :
    Kernel.FiniteCounting.CutAt (fun j => m + j * loss ≤ level) (drawDeadline level m loss) :=
  ⟨Nat.not_le_of_gt ((Nat.add_comm _ m) ▸ deadline_budget level m strict), fun j hj => by
    unfold drawDeadline at hj
    match Nat.lt_or_ge level m with
    | .inl low =>
      rw [if_pos low] at hj
      exact absurd hj (Nat.not_lt_zero j)
    | .inr met =>
      rw [if_neg (Nat.not_lt_of_ge met)] at hj
      have hle : j ≤ (level - m) / loss := Nat.le_of_lt_succ hj
      obtain ⟨split, _⟩ := CoreHelpers.div_mod_decomp strict (level - m)
      have hmul : j * loss ≤ level - m :=
        Nat.le_trans (Nat.mul_le_mul_right loss hle)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split.symm))
      exact Naturals.add_le_of_le_sub met hmul⟩

/-- **The deadline is at most `w` exactly where `w` losses would take the level below the gate**:
wired directly through `drawDeadline_cutAt` and `Kernel.FiniteCounting.CutAt.iff_lt`. -/
theorem drawDeadline_le_iff (level m : Nat) {loss w : Nat} (strict : 0 < loss) :
    drawDeadline level m loss ≤ w ↔ level < m + w * loss :=
  have hAnti : Kernel.FiniteCounting.AntitoneNat (fun j => m + j * loss ≤ level) :=
    fun _ _ hle h => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right loss hle) m) h
  have hCut := drawDeadline_cutAt level m strict
  ⟨fun hle => Nat.lt_of_not_ge fun hge =>
      Nat.not_lt_of_ge hle ((hCut.iff_lt hAnti).mp hge),
   fun hlt => Nat.le_of_not_lt fun hlt' =>
      Nat.not_lt_of_ge ((hCut.iff_lt hAnti).mpr hlt') hlt⟩

variable {L : Flow F C} {W : Web F C} {c : C} {S m loss : Nat}

/-- **If the gated level meets the threshold now, it met it at every earlier step.** -/
theorem met_before (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    {s t : Nat} (earlier : s ≤ t) (met : m ≤ W.level t c) : m ≤ W.level s c := by
  obtain ⟨k, rfl⟩ := le_dest earlier
  exact (Nat.lt_or_ge (W.level s c) m).elim
    (fun low => absurd (Flow.stays_below balances acting dependent gated low k) (Nat.not_lt_of_ge met)) id

/-- **The level stays below `m` from `S + drawDeadline (W.level S c) m loss` on.** The
flow balances, only active formations give, activity requires support, and each present giver
to `c` requires it at a need of at least `m`. On each step from `S` before the deadline
where the level meets `m`, uptake covers what is given plus the positive shortfall `loss`. -/
theorem deficit_while_met_ends (balances : L.Balances W) (acting : L.Acting W)
    (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss)
    (deficit : ∀ j, j < drawDeadline (W.level S c) m loss → m ≤ W.level (S + j) c →
      L.given (S + j) c + loss ≤ L.taken (S + j) c) :
    ∀ k, W.level (S + drawDeadline (W.level S c) m loss + k) c < m :=
  fun k => Flow.family_deficit_while_met_below (ds := [c]) (T := S) (k := k)
    (fun j _ => balances.on [c] (S + j))
    (fun j f _ present => Flow.gate_single (gated (S + j) f present))
    (fun j _ d _ => acting.giversSupported dependent (S + j) d) deficit (deadline_budget _ _ strict)

/-- **Deficit cut (`CutAt`) before the draw deadline:** whenever the gated level meets `m` under a
shortfall `loss > 0` up to `drawDeadline (W.level S c) m loss`, a `CutAt` point `D ≤
drawDeadline (W.level S c) m loss` marks the exact turnaround horizon before `m` fails
(`Kernel.FiniteCounting.cutAt_of_past`, `CutAt.turn_in_time_iff`, `CutAt.late_turn_fails`). -/
theorem deficit_cutAt_of_ends (balances : L.Balances W) (acting : L.Acting W)
    (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss)
    (deficit : ∀ j, j < drawDeadline (W.level S c) m loss → m ≤ W.level (S + j) c →
      L.given (S + j) c + loss ≤ L.taken (S + j) c) :
    ∃ D, D ≤ drawDeadline (W.level S c) m loss ∧
      Kernel.FiniteCounting.CutAt (fun j => m ≤ W.level (S + j) c) D ∧
      (∀ t δ, t + δ < D → m ≤ W.level (S + (t + δ)) c) ∧
      (∀ t δ, D ≤ t + δ → ¬ m ≤ W.level (S + (t + δ)) c) := by
  have hPast : ¬ m ≤ W.level (S + drawDeadline (W.level S c) m loss) c :=
    Nat.not_le_of_gt (deficit_while_met_ends balances acting dependent gated strict deficit 0)
  obtain ⟨D, hDle, hCut⟩ := Kernel.FiniteCounting.cutAt_of_past
    (Rec := fun j => m ≤ W.level (S + j) c)
    (fun j => match Nat.decLe m (W.level (S + j) c) with
      | isTrue h => .inl h
      | isFalse h => .inr h)
    hPast
  have hAnti : Kernel.FiniteCounting.AntitoneNat (fun j => m ≤ W.level (S + j) c) :=
    fun _ _ hle hmet => met_before balances acting dependent gated
      (Nat.add_le_add_left hle S) hmet
  exact ⟨D, hDle, hCut, fun t δ hlt => (hCut.turn_in_time_iff hAnti t δ).mpr hlt,
    fun t δ hlate => hCut.late_turn_fails hAnti hlate⟩

/-- The actual draw of the named part of the present list. -/
def memberDraw (L : Flow F C) (kind : F → Bool) (t : Nat) (c : C) : Nat :=
  total (L.present t) fun p => bif kind p then L.take t p c else 0

/-- At the kind of every formation, the draw is what is taken. -/
theorem memberDraw_all (L : Flow F C) (t : Nat) (c : C) :
    memberDraw L (fun _ => true) t c = L.taken t c :=
  rfl

/-- **A shortfall covered by the named members alone is a shortfall on the whole flow.** -/
theorem deficit_of_memberDraw {kind : F → Bool} {t : Nat}
    (draw : L.given t c + loss ≤ memberDraw L kind t c) : L.given t c + loss ≤ L.taken t c :=
  Nat.le_trans draw (Nat.le_trans (Nat.le_add_left _ (L.restTaken kind t c))
    (Nat.le_of_eq (total_split kind (fun p => L.take t p c) (L.present t)).symm))

/-- **A supported member can have need one forever while both uptake and renewal are zero.**
The condition meets the gate at every step of this balanced course. -/
theorem met_without_draw :
    let W : Web Unit Unit := ⟨fun _ _ => 1, fun _ _ => True, fun _ _ _ => True,
      fun _ _ _ => 1, fun _ _ _ => False⟩
    let L : Flow Unit Unit := Witnesses.giving () 0
    L.Balances W ∧ L.Acting W ∧ W.Dependent ∧
      (∀ t f, f ∈ L.present t → 0 < L.give t f () → W.requires t f () ∧ 1 ≤ W.need t f ()) ∧
      ∀ t, W.active t () ∧ W.requires t () () ∧ W.need t () () = 1 ∧ W.level t () = 1 ∧
        L.taken t () = 0 ∧ L.given t () = 0 :=
  ⟨fun _ _ => rfl, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => Nat.le_refl 1,
    fun _ _ _ _ => ⟨trivial, Nat.le_refl 1⟩, fun _ => ⟨trivial, trivial, rfl, rfl, rfl, rfl⟩⟩

/-- **When the group containing the drawers ends and the holding group reproduces, the
whole selects against drawing, whatever the two group sizes.** In the sized levels division,
concordance vanishes within both groups and among their means. There is a strictly discordant
pair of group means. -/
theorem against_of_ended_sized {g h : List X} {w a : X → Nat}
    (ended : total g w = 0) (holders : ∀ p, p ∈ h → a p = 0)
    (someDraw : 0 < total g a) (leaves : 0 < total h w) :
    concord (whole [g, h]) w a < discord (whole [g, h]) w a := by
  obtain ⟨p, mp, _⟩ := total_pos g someDraw
  obtain ⟨q, mq, _⟩ := total_pos h leaves
  have dead : ∀ x, x ∈ g → w x = 0 := fun _ mem =>
    Nat.eq_zero_of_le_zero (ended ▸ le_total_of_mem (q := w) mem)
  have none := total_eq_zero holders
  let factor := fun l => if 0 < total l a then h.length else g.length
  have fg : factor g = h.length := if_pos someDraw
  have fh : factor h = g.length := if_neg (none ▸ Nat.lt_irrefl 0)
  have common : ∀ l, l ∈ [g, h] → l.length * factor l = g.length * h.length
    | _, .head _ => congrArg (g.length * ·) fg
    | _, .tail _ (.head _) => (congrArg (h.length * ·) fh).trans (Nat.mul_comm _ _)
  let weight := fun l => factor l * total l w
  let mark := fun l => factor l * total l a
  have weightZero : weight g = 0 := (congrArg (factor g * ·) ended).trans (Nat.mul_zero _)
  have markZero : mark h = 0 := (congrArg (factor h * ·) none).trans (Nat.mul_zero _)
  have inContext {l : List X} {x : X} (ml : l ∈ [g, h]) (mx : x ∈ l) : l ∈ context [g, h] :=
    ListTests.mem_flatMap_iff.mpr ⟨l, ml, ListTests.mem_map_of (f := fun _ => l) mx⟩
  have against : 0 < discordMeans [g, h] factor w a :=
    GroupEnding.pairs_pos (F := fun u v => excess (weight u) (weight v) * excess (mark v) (mark u))
      (inContext (.tail _ (.head _)) mq) (inContext (.head _) mp)
      (Nat.mul_pos (GroupEnding.excess_pos_of_lt (weightZero ▸ Nat.mul_pos
        (fh ▸ length_pos_of_mem mp) leaves))
        (GroupEnding.excess_pos_of_lt (markZero ▸ Nat.mul_pos (fg ▸ length_pos_of_mem mq) someDraw)))
  have among : concordMeans [g, h] factor w a = 0 := by
    apply pairs_zero
    intro l z ml _
    change excess (weight l) (weight z) * excess (mark l) (mark z) = 0
    cases mem_of_mem_context ml with
    | head => rw [weightZero]; exact Nat.zero_mul _
    | tail _ mem => cases mem with
      | head => rw [markZero]; exact Nat.mul_zero _
      | tail _ no => nomatch no
  have within : concordWithinBy [g, h] factor w a = 0 := by
    change factor g * concord g w a + (factor h * concord h w a + 0) = 0
    rw [concord_uniform dead, concord_alike holders, Nat.mul_zero, Nat.mul_zero]
  have division := levels_sized [g, h] w a factor common
  rw [within, among, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at division
  exact Naturals.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right
    (Nat.lt_of_lt_of_le against (Nat.le_add_left _ _))) (Nat.le_of_eq division))

namespace TwoGroups

/-- The mixed group has a drawer and a holder. The second group consists of the neighbour.
This counts model lists occurrences of roles and has no conditions. -/
inductive Member where
  | drawer | holder | neighbour

open Member

def drawing : Member → Nat
  | drawer => 1
  | holder => 0
  | neighbour => 0

def grow : Member → List Member
  | drawer => [drawer, drawer]
  | holder => [holder]
  | neighbour => [neighbour]

def afterEnd : Member → List Member
  | drawer => []
  | holder => []
  | neighbour => [neighbour]

/-- Before the ending the mixed group is precisely the offspring of its previous members. -/
def mixed : Nat → List Member
  | 0 => [drawer, holder]
  | t + 1 => (mixed t).flatMap grow

def groups (t : Nat) := [mixed t, [neighbour]]

def continuing : Generations Member := ⟨whole (groups 0), fun _ => grow, fun _ => drawing⟩

/-- Across step `T` and thereafter the first group leaves nothing, and each member of the
second leaves one of its own kind. At horizon zero this rule applies from the first step. -/
def ending : Nat → Generations Member
  | 0 => ⟨continuing.first, fun _ => afterEnd, continuing.amount⟩
  | H + 1 => SelectionShift.Horizon.keep continuing H afterEnd

/-- **A growing parent's children each have its own role.** -/
theorem grow_like : ∀ p q, q ∈ grow p → q = p
  | drawer, _, .head _ | drawer, _, .tail _ (.head _) => rfl
  | holder, _, .head _ | neighbour, _, .head _ => rfl

/-- **The mixed group contains exactly the same two roles at each generation.** -/
theorem mixed_members (p : Member) : ∀ t, p ∈ mixed t ↔ p ∈ [drawer, holder]
  | 0 => Iff.rfl
  | t + 1 =>
    have own : p ∈ grow p := by cases p <;> exact .head _
    ⟨fun mem => match ListTests.mem_flatMap_iff.mp mem with
      | ⟨q, mq, kid⟩ => (grow_like q p kid) ▸ (mixed_members q t).mp mq,
     fun mem => ListTests.mem_flatMap_iff.mpr ⟨p, (mixed_members p t).mpr mem, own⟩⟩

/-- **Both groups of the continuing course are listed at every step.** -/
theorem continuing_family : ∀ t, continuing.family t = whole (groups t)
  | 0 => rfl
  | t + 1 => by
    change (continuing.family t).flatMap grow = _
    rw [continuing_family t, whole, flatMap_flatMap]
    rfl

/-- **Growth favours drawing in any list containing the first group's two kinds of parent.** -/
theorem growing_favours {ps : List Member} (draws : drawer ∈ ps)
    (holds : holder ∈ ps) :
    discord ps (fun p => (grow p).length) drawing < concord ps (fun p => (grow p).length) drawing := by
  have number : ∀ p, (grow p).length = drawing p + 1 := by intro p; cases p <;> rfl
  have none : discord ps (fun p => (grow p).length) drawing = 0 :=
    discord_zero_of_below fun p q _ _ less => by
      change (grow p).length ≤ (grow q).length
      rw [number p, number q]
      exact Nat.succ_le_succ (Nat.le_of_lt less)
  rw [none]
  exact GroupEnding.pairs_pos
    (F := fun p q => excess (grow p).length (grow q).length * excess (drawing p) (drawing q))
    draws holds (by decide)

/-- **Before the cutoff the course has the same offspring rule as the continuing course.** -/
theorem kids_before : ∀ {T t}, t < T → (ending T).kids t = grow
  | _ + 1, _, early => SelectionShift.Horizon.keep_kids (Nat.le_of_lt_succ early)

/-- **At and after the cutoff only the second group leaves offspring.** -/
theorem kids_after : ∀ {T t}, T ≤ t → (ending T).kids t = afterEnd
  | 0, _, _ => rfl
  | _ + 1, _, late => SelectionShift.Horizon.keep_kids_after (Nat.not_le_of_gt late)

/-- **Through the cutoff both courses have the same two groups.** -/
theorem ending_family : ∀ {T t}, t ≤ T → (ending T).family t = whole (groups t)
  | 0, 0, _ => rfl
  | _ + 1, t, early => (SelectionShift.Horizon.keep_family t early).trans (continuing_family t)

/-- **Before the cutoff both selection terms agree between the two courses.** -/
theorem terms_before : ∀ {T t}, t < T → (ending T).concordAt t = continuing.concordAt t ∧
    (ending T).discordAt t = continuing.discordAt t
  | _ + 1, _, early => SelectionShift.Horizon.keep_terms (Nat.le_of_lt_succ early)

/-- **Both courses measure drawing by the same mark at every horizon.** -/
theorem ending_amount (T t : Nat) : (ending T).amount t = drawing := by cases T <;> rfl

/-- The drawing parent and a holding parent occur in the first group. The former has more
offspring and the selection term inside that group is positive for drawing. -/
def WithinFavours (G : Generations Member) (t : Nat) : Prop :=
  drawer ∈ mixed t ∧ holder ∈ mixed t ∧
    G.offspringNumber t holder < G.offspringNumber t drawer ∧
    discord (mixed t) (G.offspringNumber t) (G.amount t) <
      concord (mixed t) (G.offspringNumber t) (G.amount t)

/-- **When the course grows, drawing is favoured inside the first group and in the whole.** -/
theorem growth_step {G : Generations Member} {t : Nat} (listed : G.family t = whole (groups t))
    (kids : G.kids t = grow) (amount : G.amount t = drawing) :
    WithinFavours G t ∧ G.discordAt t < G.concordAt t := by
  have draws := (mixed_members drawer t).mpr (.head _)
  have holds := (mixed_members holder t).mpr (.tail _ (.head _))
  unfold WithinFavours Generations.concordAt Generations.discordAt Generations.offspringNumber
  rw [listed, kids, amount]
  exact ⟨⟨draws, holds, by decide, growing_favours draws holds⟩,
    growing_favours (GroupEnding.mem_whole (gs := groups t) (.head _) draws)
      (GroupEnding.mem_whole (gs := groups t) (.head _) holds)⟩

/-- **At the switch the total offspring of the mixed group is zero.** -/
theorem mixed_childless (t : Nat) : total (mixed t) (fun p => (afterEnd p).length) = 0 :=
  total_eq_zero fun p mp => match p, (mixed_members p t).mp mp with
    | _, .head _ | _, .tail _ (.head _) => rfl

/-- **The ending step favours holding across the two groups.** The first group's offspring
total is zero, the second group's is positive, and the levels division gives the sign. -/
theorem ending_step (T : Nat) :
    total (mixed T) ((ending T).offspringNumber T) = 0 ∧
    0 < total [neighbour] ((ending T).offspringNumber T) ∧
    (ending T).concordAt T < (ending T).discordAt T := by
  have holders : ∀ p, p ∈ [neighbour] → drawing p = 0
    | _, .head _ => rfl
  have someDraw : 0 < total (mixed T) drawing :=
    total_pos_of_mem ((mixed_members drawer T).mpr (.head _)) (by decide)
  have leaves : 0 < total [neighbour] (fun p => (afterEnd p).length) := by decide
  unfold Generations.concordAt Generations.discordAt Generations.offspringNumber
  rw [ending_family (Nat.le_refl T), kids_after (Nat.le_refl T), ending_amount]
  exact ⟨mixed_childless T, leaves, against_of_ended_sized (mixed_childless T) holders someDraw leaves⟩

/-- **Every later generation consists exactly of the surviving holding group.** -/
theorem survivors (T : Nat) : ∀ k, (ending T).family (T + 1 + k) = [neighbour]
  | 0 => by
    change ((ending T).family T).flatMap ((ending T).kids T) = _
    rw [ending_family (Nat.le_refl T), kids_after (Nat.le_refl T), whole, flatMap_flatMap]
    change (mixed T).flatMap afterEnd ++ [neighbour] = [neighbour]
    have empty := nil_of_length_zero ((Reproduction.born_flatMap (mixed T) afterEnd).symm.trans
      (mixed_childless T))
    rw [empty]
    rfl
  | k + 1 => by
    change ((ending T).family (T + 1 + k)).flatMap ((ending T).kids (T + 1 + k)) = _
    rw [survivors T k, kids_after (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))]
    rfl

/-- **Every child on either course has the parent's mark.** -/
theorem exact_kinds (T t : Nat) :
    Exact ((ending T).family t) ((ending T).kids t) ((ending T).amount t) ((ending T).amount (t + 1)) ∧
    Exact (continuing.family t) (continuing.kids t) (continuing.amount t) (continuing.amount (t + 1)) := by
  have grows : ∀ p q, q ∈ grow p → drawing q = drawing p := fun p q kid =>
    congrArg drawing (grow_like p q kid)
  have ends : ∀ p q, q ∈ afterEnd p → drawing q = drawing p
    | neighbour, _, .head _ => rfl
  refine ⟨?_, fun p _ q => grows p q⟩
  rw [ending_amount, ending_amount]
  intro p _ q mem
  cases Nat.lt_or_ge t T with
  | inl early => rw [kids_before early] at mem; exact grows p q mem
  | inr late => rw [kids_after late] at mem; exact ends p q mem

/-- **Earlier selection terms do not fix the verdict on drawing at the horizon.**
The drawing parent out-reproduces its holding groupmate at every earlier step. Both the mixed
group and the whole then favour drawing. At the cutoff the mixed group leaves nothing on one
course and the holding group goes on. On the other course selection continues to favour drawing. -/
theorem opposite_at_horizon (T : Nat) :
    (∀ t, t ≤ T → (ending T).family t = whole (groups t)) ∧
    (∀ t, t < T → WithinFavours (ending T) t ∧ (ending T).discordAt t < (ending T).concordAt t ∧
      (ending T).concordAt t = continuing.concordAt t ∧
      (ending T).discordAt t = continuing.discordAt t) ∧
    (total (mixed T) ((ending T).offspringNumber T) = 0 ∧
      0 < total [neighbour] ((ending T).offspringNumber T) ∧
      (ending T).concordAt T < (ending T).discordAt T) ∧
    (∀ k, (ending T).family (T + 1 + k) = [neighbour]) ∧
    ∀ t, continuing.family t = whole (groups t) ∧ WithinFavours continuing t ∧
      continuing.discordAt t < continuing.concordAt t := by
  refine ⟨fun _ le => ending_family le, ?_, ending_step T, survivors T, fun t =>
    ⟨continuing_family t, growth_step (continuing_family t) rfl rfl⟩⟩
  intro t early
  have favours := growth_step (ending_family (Nat.le_of_lt early)) (kids_before early) (ending_amount T t)
  exact ⟨favours.1, favours.2, terms_before early⟩

end TwoGroups

/-- The drawing members of the generation, with the multiplicity used in the offspring count. -/
def drawersAt (G : Generations X) (kind : X → Bool) (t : Nat) := (G.family t).filter kind

/-- **The number passing a Boolean reading is the total of its zero-one mark.** -/
theorem length_filter_mark (kind : X → Bool) : ∀ ps : List X,
    (ps.filter kind).length = total ps (fun p => (kind p).toNat)
  | [] => rfl
  | p :: ps => by
    change (bif kind p then p :: ps.filter kind else ps.filter kind).length =
      (kind p).toNat + total ps _
    cases kind p with
    | false => exact (length_filter_mark kind ps).trans (Nat.zero_add _).symm
    | true => exact (congrArg Nat.succ (length_filter_mark kind ps)).trans (Nat.one_add _).symm

/-- A descended course with a time-independent, faithfully inherited kind. While the condition
meets the gate, each drawing parent takes at least `d` and leaves at least two children.
Distinctness is needed only for the identified drawers, whose uptake is counted once per
formation. The level alone can be met with zero actual uptake. -/
structure DrawingCourse (L : Flow X X) (W : Web X X) (G : Generations X) (kind : X → Bool)
    (c : X) (S m d R : Nat) : Prop where
  descended : SelectionTerm.Flow.Descended L W G
  seed : 0 < (drawersAt G kind S).length
  positive : 0 < d
  inherited : ∀ i p, p ∈ G.family (S + i) → ∀ q, q ∈ G.kids (S + i) p → kind q = kind p
  distinct : ∀ i, m ≤ W.level (S + i) c → Distinct (drawersAt G kind (S + i))
  parents : ∀ i, m ≤ W.level (S + i) c → ∀ p, p ∈ drawersAt G kind (S + i) →
    2 ≤ G.offspringNumber (S + i) p ∧ d ≤ L.take (S + i) p c
  renewed : ∀ i, m ≤ W.level (S + i) c → L.given (S + i) c ≤ R

section Selected

variable {L : Flow X X} {W : Web X X} {G : Generations X} {kind : X → Bool} {c : X}
    {S m d R loss : Nat}

/-- **On a step meeting the gate, the number of drawing offspring is at least twice the
number of drawing parents.** Each counted child has its parent's kind. -/
theorem DrawingCourse.doubles (course : DrawingCourse L W G kind c S m d R) {i : Nat}
    (met : m ≤ W.level (S + i) c) :
    (drawersAt G kind (S + i)).length * 2 ≤ (drawersAt G kind (S + i + 1)).length := by
  let t := S + i
  let mark := fun p => (kind p).toNat
  have each : ∀ p, p ∈ G.family t → 2 * mark p ≤ total (G.kids t p) mark := by
    intro p mp
    cases k : kind p with
    | false => change 2 * (kind p).toNat ≤ _; rw [k]; exact Nat.zero_le _
    | true =>
      have one : total (G.kids t p) mark = (G.kids t p).length :=
        (total_congr_on fun q mq => congrArg Bool.toNat ((course.inherited i p mp q mq).trans k)).trans
          (total_ones _)
      change 2 * (kind p).toNat ≤ _
      rw [k, one]
      exact (course.parents i met p (ListTests.mem_filter_iff.mpr ⟨mp, k⟩)).1
  change ((G.family t).filter kind).length * 2 ≤ (((G.family t).flatMap (G.kids t)).filter kind).length
  rw [length_filter_mark, length_filter_mark, Nat.mul_comm, ← total_mul, Generations.total_flatMap]
  exact total_le _ each

/-- **The initial drawer count times two to the number of met steps bounds the new count
from below, including the first generation at which the gate fails.** -/
theorem DrawingCourse.count_through (course : DrawingCourse L W G kind c S m d R) :
    ∀ i, (∀ j, j < i → m ≤ W.level (S + j) c) →
      (drawersAt G kind S).length * 2 ^ i ≤ (drawersAt G kind (S + i)).length
  | 0, _ => Nat.le_of_eq (Nat.mul_one _)
  | i + 1, before =>
    Nat.le_trans (Nat.le_of_eq (mul_assoc_nat _ (2 ^ i) 2).symm)
      (Nat.le_trans (Nat.mul_le_mul_right 2
        (course.count_through i (fun j lt => before j (Nat.lt_succ_of_lt lt))))
        (course.doubles (before i (Nat.lt_succ_self i))))

/-- **Each drawing parent is present in the flow, and its counted draw contributes to actual
uptake.** Presence follows from its child and descent. Distinctness keeps the family listing
from charging a single formation twice. -/
theorem DrawingCourse.present_and_draw (course : DrawingCourse L W G kind c S m d R) {i : Nat}
    (met : m ≤ W.level (S + i) c) :
    (∀ p, p ∈ drawersAt G kind (S + i) → p ∈ L.present (S + i)) ∧
    (drawersAt G kind (S + i)).length * d ≤ memberDraw L kind (S + i) c := by
  let ps := drawersAt G kind (S + i)
  have present : ∀ p, p ∈ ps → p ∈ L.present (S + i) := fun p mp =>
    match Reproduction.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2)
        (course.parents i met p mp).1) with
    | ⟨q, mq⟩ => (course.descended (S + i) p q (ListTests.mem_filter_iff.mp mp).1 mq).1
  let take := fun p => bif kind p then L.take (S + i) p c else 0
  have each : ∀ p, p ∈ ps → d ≤ take p := fun p mp => by
    change d ≤ (bif kind p then _ else _)
    rw [(ListTests.mem_filter_iff.mp mp).2]
    exact (course.parents i met p mp).2
  exact ⟨present, Nat.le_trans (Nat.le_of_eq (total_const d ps).symm)
    (Nat.le_trans (total_le ps each) (total_le_of_support (q := take) (course.distinct i met)
      (fun p mp _ => present p mp)))⟩

/-- The first offset at which the geometric lower bound on drawer demand covers the target.
The search includes `target`, which suffices for positive initial count and per-parent draw. -/
def firstDrawStep (D d target : Nat) : Nat :=
  firstWhere (fun i => decide (target ≤ D * 2 ^ i * d)) 0 (target + 1)

/-- **The demand threshold is reached and every earlier geometric lower bound misses it.** -/
theorem firstDrawStep_spec {D d : Nat} (seed : 0 < D) (positive : 0 < d) (target : Nat) :
    target ≤ D * 2 ^ firstDrawStep D d target * d ∧
    ∀ i, i < firstDrawStep D d target → D * 2 ^ i * d < target := by
  let test := fun i => decide (target ≤ D * 2 ^ i * d)
  have enough : target ≤ D * 2 ^ target * d :=
    Nat.le_trans (Nat.le_of_lt (Naturals.lt_two_pow target))
      (Nat.le_trans (Nat.le_mul_of_pos_left _ seed) (Nat.le_mul_of_pos_right _ positive))
  have found := firstWhere_found test 0 (target + 1) target (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact Nat.lt_succ_self _) (decide_eq_true enough)
  exact ⟨of_decide_eq_true found.2, fun i earlier => Nat.lt_of_not_ge
    (of_decide_eq_false (firstWhere_before test 0 (target + 1) i (Nat.zero_le _) earlier))⟩

/-- The computed upper bound relative to `S`. Renewal may change the stock before the first
demand threshold, so the second term reads the level at that step. -/
def crossingBound (W : Web X X) (G : Generations X) (kind : X → Bool) (c : X)
    (S m d R loss : Nat) : Nat :=
  let i₀ := firstDrawStep (drawersAt G kind S).length d (R + loss)
  i₀ + drawDeadline (W.level (S + i₀) c) m loss

/-- **Once the geometric demand covers renewal plus the shortfall, the drawing kind alone
provides the shortfall on every step still meeting the gate.** -/
theorem DrawingCourse.deficit_from_threshold (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    {i : Nat} (late : firstDrawStep (drawersAt G kind S).length d (R + loss) ≤ i)
    (met : m ≤ W.level (S + i) c) :
    L.given (S + i) c + loss ≤ memberDraw L kind (S + i) c := by
  have count := course.count_through i fun j lt => met_before balances acting dependent gated
    (Nat.add_le_add_left (Nat.le_of_lt lt) S) met
  exact Nat.le_trans (Nat.add_le_add_right (course.renewed i met) loss)
    (Nat.le_trans (firstDrawStep_spec course.seed course.positive (R + loss)).1
      (Nat.le_trans (Nat.mul_le_mul_right d (Nat.le_trans
        (Nat.mul_le_mul_left _ (ReadingSchedule.two_pow_le late)) count)) (course.present_and_draw met).2))

/-- **The drawers' counted offspring and their per-parent draw put the condition below its
gate by the computed bound and keep it below thereafter.** An earlier crossing is allowed,
including one before demand reaches the renewal ceiling. -/
theorem DrawingCourse.below_by_bound (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) :
    ∀ k, W.level (S + crossingBound W G kind c S m d R loss + k) c < m := by
  let i₀ := firstDrawStep (drawersAt G kind S).length d (R + loss)
  unfold crossingBound
  rw [← Nat.add_assoc]
  apply deficit_while_met_ends balances acting dependent gated strict
  intro j _ met
  rw [Nat.add_assoc] at met ⊢
  exact deficit_of_memberDraw (course.deficit_from_threshold balances acting dependent gated
    (Nat.le_add_right i₀ j) met)

/-- The first observed gate failure in the selection-derived finite window, as an offset
from `S`. Under the course premises the search succeeds, even if it succeeds at zero. -/
def crossingStep (W : Web X X) (G : Generations X) (kind : X → Bool) (c : X)
    (S m d R loss : Nat) : Nat :=
  firstWhere (fun i => decide (W.level (S + i) c < m)) 0
    (crossingBound W G kind c S m d R loss + 1)

/-- **There is a first gate failure within the computed bound, after gains on every met step.**
The count bound includes the crossing generation. All later levels stay below the gate. -/
theorem DrawingCourse.first_crossing (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) :
    let n := crossingStep W G kind c S m d R loss
    n ≤ crossingBound W G kind c S m d R loss ∧
      (∀ i, i < n → m ≤ W.level (S + i) c) ∧
      (∀ i, i ≤ n → (drawersAt G kind S).length * 2 ^ i ≤ (drawersAt G kind (S + i)).length) ∧
      ∀ k, W.level (S + n + k) c < m := by
  let B := crossingBound W G kind c S m d R loss
  let test := fun i => decide (W.level (S + i) c < m)
  have low : W.level (S + B) c < m := course.below_by_bound balances acting dependent gated strict 0
  have found := firstWhere_found test 0 (B + 1) B (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact Nat.lt_succ_self _) (decide_eq_true low)
  have before : ∀ i, i < firstWhere test 0 (B + 1) → m ≤ W.level (S + i) c := fun i lt =>
    Nat.le_of_not_gt (of_decide_eq_false (firstWhere_before test 0 (B + 1) i (Nat.zero_le _) lt))
  exact ⟨found.1, before, fun i le => course.count_through i
    (fun j lt => before j (Nat.lt_of_lt_of_le lt le)),
    Flow.stays_below balances acting dependent gated (of_decide_eq_true found.2)⟩

/-- A comparison group in the generation contains every counted drawer and at least one
holder. Each of its holders leaves fewer offspring than each of its drawers. -/
structure ComparedGroup (G : Generations X) (kind : X → Bool) (t : Nat) (g : List X) : Prop where
  within : ∀ p, p ∈ g → p ∈ G.family t
  contains : ∀ p, p ∈ drawersAt G kind t → p ∈ g
  holder : ∃ q, q ∈ g ∧ kind q = false
  fewer : ∀ q, q ∈ g → kind q = false → ∀ p, p ∈ g → kind p = true →
    G.offspringNumber t q < G.offspringNumber t p

/-- The offspring selection term on the specified group, for the fixed drawing kind. -/
def FavoursDrawing (G : Generations X) (kind : X → Bool) (t : Nat) (g : List X) : Prop :=
  discord g (G.offspringNumber t) (fun p => (kind p).toNat) <
    concord g (G.offspringNumber t) (fun p => (kind p).toNat)

/-- **A strict reproductive advantage in a group containing both kinds gives a positive
within-group term for drawing.** The difference in offspring numbers is read on the stable kind. -/
theorem ComparedGroup.favours {t : Nat} {g : List X} (group : ComparedGroup G kind t g)
    (present : 0 < (drawersAt G kind t).length) : FavoursDrawing G kind t g := by
  obtain ⟨p, mp⟩ := Reproduction.exists_mem_of_length_pos present
  obtain ⟨q, mq, holds⟩ := group.holder
  have draws := (ListTests.mem_filter_iff.mp mp).2
  let mark := fun x => (kind x).toNat
  have ordered : ∀ b e : Bool, b.toNat < e.toNat → b = false ∧ e = true
    | false, true, _ => ⟨rfl, rfl⟩
    | false, false, lt | true, true, lt => absurd lt (Nat.lt_irrefl _)
    | true, false, lt => absurd lt (Nat.not_lt_zero _)
  have none : discord g (G.offspringNumber t) mark = 0 :=
    discord_zero_of_below fun x y mx my less =>
      let ⟨hx, hy⟩ := ordered (kind x) (kind y) less
      Nat.le_of_lt (group.fewer x mx hx y my hy)
  have more : mark q < mark p := by change (kind q).toNat < (kind p).toNat; rw [holds, draws]; decide
  change discord g _ mark < concord g _ mark
  rw [none]
  exact GroupEnding.pairs_pos (F := fun x y =>
    excess (G.offspringNumber t x) (G.offspringNumber t y) * excess (mark x) (mark y))
    (group.contains p mp) mq (Nat.mul_pos
      (GroupEnding.excess_pos_of_lt (group.fewer q mq holds p (group.contains p mp) draws))
      (GroupEnding.excess_pos_of_lt more))

/-- **Drawing is selected for within the mixed group until the first gate failure, which
occurs by the bound from its offspring and their draw.** The geometric count
holds through the crossing itself. From that step on, every group requiring the condition at
the gate leaves no offspring. The upper bound allows the condition to fail earlier. -/
theorem selected_draw_ends (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) (mixed : Nat → List X)
    (compared : ∀ i, m ≤ W.level (S + i) c → ComparedGroup G kind (S + i) (mixed (S + i))) :
    let n := crossingStep W G kind c S m d R loss
    n ≤ crossingBound W G kind c S m d R loss ∧
      (∀ i, i < n → FavoursDrawing G kind (S + i) (mixed (S + i))) ∧
      (∀ i, i ≤ n → (drawersAt G kind S).length * 2 ^ i ≤ (drawersAt G kind (S + i)).length) ∧
      ∀ k, W.level (S + n + k) c < m ∧
        ∀ g : List X, (∀ p, p ∈ g → p ∈ G.family (S + n + k)) →
          (∀ p, p ∈ g → W.requires (S + n + k) p c ∧ m ≤ W.need (S + n + k) p c) →
          total g (G.offspringNumber (S + n + k)) = 0 := by
  obtain ⟨bound, before, growth, below⟩ := course.first_crossing balances acting dependent gated strict
  refine ⟨bound, fun i lt => (compared i (before i lt)).favours (Nat.lt_of_lt_of_le
    (Nat.mul_pos course.seed (Naturals.two_pow_pos i)) (growth i (Nat.le_of_lt lt))), growth, ?_⟩
  intro k
  exact ⟨below k, fun g within needs => GroupEnding.Flow.group_childless acting course.descended within
    (fun p mp => Flow.ends_below_at (dependent _ p) (below k) (needs p mp).1 (needs p mp).2)⟩

/-- **Joint uptake within renewal preserves a lower bound through the specified finite
stretch.** `Flow.level_kept` starts at zero and assumes renewal at every step. This version
uses its one-step result only from `S` up to the crossing. -/
theorem level_kept_through {e : X} (balances : L.Balances W) (initial : m ≤ W.level S e) :
    ∀ n, (∀ j, j < n → L.WithinJoint (S + j) e) → m ≤ W.level (S + n) e
  | 0, _ => initial
  | n + 1, renewed => Nat.le_trans (level_kept_through balances initial n
      (fun j lt => renewed j (Nat.lt_succ_of_lt lt)))
    (Flow.joint_keeps balances (renewed n (Nat.lt_succ_self n)))

/-- **Within-group selection for drawing up to the first crossing gives way to selection
against that same kind across the whole at the crossing when a holding group reproduces.**
`renewed` bounds the joint uptake of its condition by its joint renewal. Only the reproducing
witness must require exclusively that condition. Its maintained level also proves the two
conditions distinct. The final implication covers any recorded amount positive somewhere in
the ended group and zero on the survivors. -/
theorem own_condition_at_horizon (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) (mixed : Nat → List X)
    (compared : ∀ i, m ≤ W.level (S + i) c → ComparedGroup G kind (S + i) (mixed (S + i)))
    {n : Nat} (horizon : n = crossingStep W G kind c S m d R loss) {h : List X} {e : X}
    (listed : whole [mixed (S + n), h] = G.family (S + n))
    (needs : ∀ p, p ∈ mixed (S + n) → W.requires (S + n) p c ∧ m ≤ W.need (S + n) p c)
    (holders : ∀ p, p ∈ h → kind p = false)
    (initial : m ≤ W.level S e) (renewed : ∀ j, j < n → L.WithinJoint (S + j) e)
    (birth : ∃ q, q ∈ h ∧ (∀ v, W.requires (S + n) q v → v = e) ∧
      W.need (S + n) q e ≤ m ∧ (W.Supported (S + n) q → ∃ y, y ∈ G.kids (S + n) q)) :
    (∀ i, i < n → FavoursDrawing G kind (S + i) (mixed (S + i))) ∧
      c ≠ e ∧ total (mixed (S + n)) (G.offspringNumber (S + n)) = 0 ∧
      0 < total h (G.offspringNumber (S + n)) ∧
      concord (G.family (S + n)) (G.offspringNumber (S + n)) (fun p => (kind p).toNat) <
        discord (G.family (S + n)) (G.offspringNumber (S + n)) (fun p => (kind p).toNat) ∧
      ((∃ p, p ∈ mixed (S + n) ∧ 0 < G.amount (S + n) p) →
        (∀ p, p ∈ h → G.amount (S + n) p = 0) → G.concordAt (S + n) < G.discordAt (S + n)) := by
  obtain ⟨_, before, count, after⟩ := selected_draw_ends course balances acting dependent gated
    strict mixed compared
  rw [← horizon] at before count after
  let t := S + n
  have low : W.level t c < m := (after 0).1
  have enough := level_kept_through balances initial n renewed
  have apart : c ≠ e := fun eq => Nat.not_lt_of_ge enough (eq ▸ low)
  have noKids := (after 0).2 (mixed t)
    (fun _ mp => listed ▸ GroupEnding.mem_whole (.head _) mp) needs
  obtain ⟨q, mq, own, need, produces⟩ := birth
  obtain ⟨y, my⟩ := produces fun v req => by rw [own v req]; exact Nat.le_trans need enough
  have leaves : 0 < total h (G.offspringNumber t) := total_pos_of_mem mq (length_pos_of_mem my)
  have falls (a : X → Nat) (someMark : ∃ p, p ∈ mixed t ∧ 0 < a p) (none : ∀ p, p ∈ h → a p = 0) :
      concord (G.family t) (G.offspringNumber t) a < discord (G.family t) (G.offspringNumber t) a := by
    obtain ⟨p, mp, pos⟩ := someMark
    rw [← listed]
    exact against_of_ended_sized noKids none (total_pos_of_mem mp pos) leaves
  have alive : 0 < (drawersAt G kind t).length := Nat.lt_of_lt_of_le
    (Nat.mul_pos course.seed (Naturals.two_pow_pos n)) (count n (Nat.le_refl n))
  obtain ⟨p, mp⟩ := Reproduction.exists_mem_of_length_pos alive
  obtain ⟨member, draws⟩ := ListTests.mem_filter_iff.mp mp
  have inside : p ∈ mixed t := by
    have family : p ∈ whole [mixed t, h] := listed ▸ member
    obtain ⟨l, ml, inList⟩ := ListTests.mem_flatMap_iff.mp family
    cases ml with
    | head => exact inList
    | tail _ last => cases last with
      | head => exact absurd ((holders p inList).symm.trans draws) Bool.noConfusion
      | tail _ no => nomatch no
  exact ⟨before, apart, noKids, leaves, falls (fun x => (kind x).toNat)
      ⟨p, inside, by change 0 < (kind p).toNat; rw [draws]; exact Nat.zero_lt_one⟩
      (fun x mx => congrArg Bool.toNat (holders x mx)), falls (G.amount t)⟩

/-- **At the first crossing within the drawing lineage's bound, all groups sharing the condition
end and nothing is selected among them.** The coupled-family ending theorem applies on the
singleton condition with a deficit prefix of length zero, starting from the level already
proved below the gate. -/
theorem shared_condition_at_horizon (course : DrawingCourse L W G kind c S m d R)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (strict : 0 < loss) {n : Nat} (horizon : n = crossingStep W G kind c S m d R loss)
    {gs : List (List X)} (listed : whole gs = G.family (S + n))
    (shared : ∀ p, p ∈ G.family (S + n) → W.requires (S + n) p c ∧ m ≤ W.need (S + n) p c) :
    G.size (S + n + 1) = 0 ∧
      ∀ a : X → Nat, (∀ g, g ∈ gs → total g (G.offspringNumber (S + n)) = 0) ∧
        concordAmong gs (G.offspringNumber (S + n)) a = 0 ∧
        discordAmong gs (G.offspringNumber (S + n)) a = 0 := by
  have below := (course.first_crossing balances acting dependent gated strict).2.2.2 0
  rw [← horizon] at below
  have low : W.level (S + n) c < m := below
  have inside {g : List X} {p : X} (mg : g ∈ gs) (mp : p ∈ g) : p ∈ G.family (S + n) :=
    listed ▸ GroupEnding.mem_whole mg mp
  refine ⟨GroupEnding.Flow.all_end acting course.descended (fun p mp =>
    Flow.ends_below_at (dependent _ p) low (shared p mp).1 (shared p mp).2), fun a => ?_⟩
  exact GroupEnding.Flow.coupled_end_together (ds := [c]) (T := S + n) (n := 0)
    balances acting dependent (fun t f mem => Flow.gate_single (gated t f mem))
    (fun j lt => absurd lt (Nat.not_lt_zero j))
    (by change W.level (S + n) c < 0 + m; rw [Nat.zero_add]; exact low)
    0 course.descended (fun _ _ mg mp => inside mg mp)
    (fun _ p mg mp => ⟨c, .head _, shared p (inside mg mp)⟩) a

end Selected

end Becoming.SelectionHorizon

