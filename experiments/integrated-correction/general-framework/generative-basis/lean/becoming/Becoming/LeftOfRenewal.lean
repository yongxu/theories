import Becoming.RunTurns
import Becoming.ReflexivePrediction

/-!
# What demand leaves of renewal: collapse, or an alternation that never rests

**The model.** At each step the next level is what the present level's demand `d x` leaves of the
renewal `R x` at that level, `R x - d x` in natural subtraction (`left`). Nothing else is carried:
there is no reserve. Demand rises with the level (`DemandRises`, weakly; `DemandRisesStrictly`);
renewal does not (`RenewalNotRising`).

* **`RunTurns`' two premises are met by this form of step.** A non-decreasing demand subtracted from a
  non-increasing renewal reverses the order (`reverses`, `reverses_band`), and every next level is
  within `R 0` (`within`). This is elementary. So `RunTurns.reversing_period_two`, which applies
  `RunTurns.orbit_twice`, gives: from a start up to `R 0`, from step `R 0 + R 0` on, the run is had
  again two steps later (`period_two`); from any start, one step later (`period_two_any`).
* **Any step that reverses the order on a band**, stated once for every such `g`: it has at most one
  fixed level (`fixed_unique_of_reverses`); two levels it carries each to the other lie one below and
  one above any fixed level (`straddles_of_reverses`); where it also keeps the band, from step
  `hi + hi` the run either stands at a fixed level for ever or moves at every step between the same
  two levels for ever (`rests_or_alternates_of_reverses`, with `swaps`). For `left`: `rest_unique`,
  `straddles`, `rests_or_alternates`, each a one-line case with `hi = R 0`.
* **Where it rests.** A rest is a level that with its own demand makes up its renewal,
  `d p + p = R p`, or zero where demand takes the whole renewal, the collapse rest (`rest_iff`).
* **The law: with demand rising strictly, an alternation that never comes to rest.** Where demand
  rises strictly and renewal does not rise, two levels carried to the same positive level are one
  (`left_injective_pos`), so a run that is ever at a positive rest started there
  (`reached_only_from`). Hence exactly one of two (`collapses_or_never_settles`): demand at nothing
  takes the whole renewal (`R 0 ≤ d 0`) and every run is at zero after one step; or every start that
  is not a rest moves at every step for ever, and from a start up to `R 0` it is between the same two
  levels from step `R 0 + R 0` on. No premise that a rest exists: renewal one against demand equal to
  the level has none, and swaps nothing and one (`NoRest`). Where demand and renewal are both flat
  between a level and the rest, a run can turn and then rest (`TurnsThenRests`); under a strictly
  rising demand, unless demand at nothing takes the whole renewal (when every run is at zero from
  step one), no run that is not at a rest ever comes to one (`collapses_or_never_settles`).
* **The stock's alternations.** `ReflexivePrediction.Reflecting.reflect` (two less the level) is
  `left` with renewal two and demand the level, a case of the law: its rest is one and every other run
  moves at every step for ever (`reflect_is_left`, `reflect_never_settles`). `RegimeMargin.Alternation`'s
  step under a draw of one agrees with `left` for renewal two and demand `x - 1` on its band up to two,
  which both keep, so its runs from the band are runs of `left` (`alternation_on_band`); that demand is
  flat at nothing and one, so the strict law does not apply to it. As a reading, with no theorem here:
  `RenewalBound.period_two` and `ReflexivePrediction.Negating` are Boolean negation, the same in kind
  as `NoRest` on the levels nothing and one.

**Walls.**

* **The level read as what it gains.** Where the level adds what it takes, the lesser of demand and
  renewal (`accrue`), with demand `succ` and renewal `3 - x`, both premises hold, the run from nothing
  goes to one and then three, where renewal gives nothing, and stays there; it never falls and its step
  does not reverse the order. Under `left` the same demand and renewal have no rest and every run
  alternates, from nothing between nothing and two (`ClimbsToExhaustion`). The difference is only how
  the next level is read: what the level gains, against what demand leaves.
* **A two-stock model, conserving, with the level the take.** A level and a reserve; the take is the
  lesser of the level's demand and the reserve with its renewal; what is left is the next reserve; the
  take is the next level (`conserve`, which balances exactly: `conserve_balances`). In the conserving
  model, where the level is the take, a run has period three under both premises
  (`ConservedPeriodThree`, demand `x + x`, renewal `4 - x`): the rest-or-period-two law does not carry
  over. This witness uses its reserve, but reading the level as the take already fails it without one
  (`min (d x) (R x)` with `d = succ` and `R = 4, 2, 0` has period three; not built). A one-step memory
  of what is left, added to the next step's renewal, also gives period three (searched, not built).

**What is not shown.** The accumulating two-stock law the row hoped for: the conserving model's level
is the take, not `Reversal`'s accumulated success, and the accumulating two-stock model is not tested;
in the conserving model there is no rest-or-period-two law (`ConservedPeriodThree`), no law of it is
proved beyond its balance and that witness, and the witness does not separate the reserve from reading
the level as the take. No join with `Reversal.funded_turn`: this module does not use `Reversal`. That a
rest exists. How the amplitude changes before step `2·R 0` (it can grow: `R = 6 - x`, `d = x`, from
one: 4, 0, 6, 0, …). Periods beyond the witnesses', and Polybius's six phases; Plato's five ordered
regimes and Ibn Khaldūn's group feeling as a reserve are outside this model. `ClimbsToExhaustion` stays
only because renewal at the top is nothing: with positive demand and renewal at the top, an
`accrue` run keeps rising.
That reaching a positive rest from another level needs demand and renewal both flat between the two
is proved only in the witness (`TurnsThenRests.flat`) and, by the strict case, in one direction. That
any formation's level is read by this step: that is a recognition. Any ranking of rest above
alternation. No ethical premise or axiom occurs.
-/

namespace Becoming

namespace LeftOfRenewal

/-! ## Any step that reverses the order on a band -/

/-- The step `g` reverses the order of the levels up to `hi`. -/
def Reverses (g : Nat → Nat) (hi : Nat) : Prop := ∀ a b, a ≤ b → b ≤ hi → g b ≤ g a

section Reversing

variable {g : Nat → Nat} {hi : Nat}

/-- **At most one fixed level.** A step reversing the order on the band up to `hi` fixes at most one
level of the band. -/
theorem fixed_unique_of_reverses (anti : Reverses g hi) {p q : Nat} (hp : p ≤ hi) (hq : q ≤ hi)
    (fp : g p = p) (fq : g q = q) : p = q :=
  (Nat.le_total p q).elim
    (fun le => Nat.le_antisymm le
      (Nat.le_trans (Nat.le_of_eq fq.symm) (Nat.le_trans (anti p q le hq) (Nat.le_of_eq fp))))
    (fun le => Nat.le_antisymm
      (Nat.le_trans (Nat.le_of_eq fp.symm) (Nat.le_trans (anti q p le hp) (Nat.le_of_eq fq))) le)

/-- **An alternation straddles every fixed level.** For a step reversing the order on the band up to
`hi`, two levels `a < b ≤ hi` that it carries each to the other lie one below and one above any fixed
level `p ≤ hi`: `a < p < b`. -/
theorem straddles_of_reverses (anti : Reverses g hi) {a b p : Nat} (hb : b ≤ hi) (hp : p ≤ hi)
    (fp : g p = p) (ab : g a = b) (ba : g b = a) (lt : a < b) : a < p ∧ p < b :=
  ⟨Nat.lt_of_not_le fun pa : p ≤ a =>
    Nat.lt_irrefl a (Nat.lt_of_lt_of_le lt
      (Nat.le_trans (Nat.le_of_eq ab.symm)
        (Nat.le_trans (anti p a pa (Nat.le_trans (Nat.le_of_lt lt) hb))
          (Nat.le_trans (Nat.le_of_eq fp) pa)))),
   Nat.lt_of_not_le fun bp : b ≤ p =>
    Nat.lt_irrefl p (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq fp.symm) (Nat.le_trans (anti b p bp hp) (Nat.le_of_eq ba)))
      (Nat.lt_of_lt_of_le lt bp))⟩

/-- A run had again two steps later from step `N` on is, at every step `N + k` and the next, at its
levels at `N` and `N + 1`, in this order or swapped. -/
theorem swaps {x N : Nat} (per : ∀ n, N ≤ n → Law.orbit g x (n + 1 + 1) = Law.orbit g x n) :
    ∀ k, (Law.orbit g x (N + k) = Law.orbit g x N ∧
        Law.orbit g x (N + k + 1) = Law.orbit g x (N + 1)) ∨
      (Law.orbit g x (N + k) = Law.orbit g x (N + 1) ∧
        Law.orbit g x (N + k + 1) = Law.orbit g x N)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | k + 1 =>
    have two : Law.orbit g x (N + k + 1 + 1) = Law.orbit g x (N + k) :=
      per (N + k) (Nat.le_add_right N k)
    (swaps per k).elim (fun ⟨even, odd⟩ => Or.inr ⟨odd, two.trans even⟩)
      (fun ⟨even, odd⟩ => Or.inl ⟨odd, two.trans even⟩)

/-- **Rest or alternation without end.** For a step reversing the order on the band up to `hi` and
keeping the band, from a start within it: either the level at step `hi + hi` is fixed and the run
stands there at every later step, or at every later step the run moves and is had again two steps
later. -/
theorem rests_or_alternates_of_reverses (anti : Reverses g hi) (keeps : ∀ y, y ≤ hi → g y ≤ hi)
    {x : Nat} (high : x ≤ hi) :
    (g (Law.orbit g x (hi + hi)) = Law.orbit g x (hi + hi) ∧
      ∀ k, Law.orbit g x (hi + hi + k) = Law.orbit g x (hi + hi)) ∨
    (∀ k, Law.orbit g x (hi + hi + k + 1) ≠ Law.orbit g x (hi + hi + k) ∧
      Law.orbit g x (hi + hi + k + 1 + 1) = Law.orbit g x (hi + hi + k)) :=
  have per := RunTurns.reversing_period_two anti keeps high
  match Nat.decEq (Law.orbit g x (hi + hi + 1)) (Law.orbit g x (hi + hi)) with
  | .isTrue still => Or.inl ⟨still, fun k => (swaps per k).elim (fun ⟨even, _⟩ => even)
      (fun ⟨odd, _⟩ => odd.trans still)⟩
  | .isFalse moves => Or.inr fun k =>
    ⟨fun same => (swaps per k).elim
        (fun ⟨even, odd⟩ => moves (odd.symm.trans (same.trans even)))
        (fun ⟨odd, even⟩ => moves (odd.symm.trans (same.symm.trans even))),
     per (hi + hi + k) (Nat.le_add_right _ k)⟩

end Reversing

/-! ## The model -/

/-- Demand rises with the level: a higher level demands no less. -/
def DemandRises (d : Nat → Nat) : Prop := ∀ a b, a ≤ b → d a ≤ d b

/-- Demand rises strictly with the level. -/
def DemandRisesStrictly (d : Nat → Nat) : Prop := ∀ a b, a < b → d a < d b

/-- Renewal does not rise with the level: a higher level is renewed no more. -/
def RenewalNotRising (R : Nat → Nat) : Prop := ∀ a b, a ≤ b → R b ≤ R a

/-- One step: the next level is what the demand `d x` leaves of the renewal `R x` at level `x`, in
natural subtraction. -/
def left (R d : Nat → Nat) (x : Nat) : Nat := R x - d x

/-- A rest: a level the step keeps. -/
def Rest (R d : Nat → Nat) (p : Nat) : Prop := left R d p = p

variable {R d : Nat → Nat}

/-- A strictly rising demand rises. -/
theorem DemandRisesStrictly.rises (rising : DemandRisesStrictly d) : DemandRises d :=
  fun a b le => match Nat.eq_or_lt_of_le le with
    | .inl eq => Nat.le_of_eq (congrArg d eq)
    | .inr lt => Nat.le_of_lt (rising a b lt)

/-- **A higher level is followed by a level no higher.** Where demand rises and renewal does not,
`a ≤ b` gives `R b - d b ≤ R a - d a`. -/
theorem reverses (rises : DemandRises d) (renewal : RenewalNotRising R) :
    ∀ a b, a ≤ b → left R d b ≤ left R d a := fun a b le =>
  Nat.le_trans (Nat.sub_le_sub_right (renewal a b le) (d b))
    (Naturals.sub_antitone (R a) (rises a b le))

/-- Where renewal does not rise, every next level is at most the renewal at nothing, `R 0`. -/
theorem within (renewal : RenewalNotRising R) (y : Nat) : left R d y ≤ R 0 :=
  Nat.le_trans (Nat.sub_le (R y) (d y)) (renewal 0 y (Nat.zero_le y))

/-- The step reverses the order on the band up to `R 0`. -/
theorem reverses_band (rises : DemandRises d) (renewal : RenewalNotRising R) :
    Reverses (left R d) (R 0) := fun a b le _ => reverses rises renewal a b le

/-- **Rest or period two**, by `RunTurns.reversing_period_two`: where demand rises and renewal does
not, from a start up to `R 0`, from step `R 0 + R 0` on the run is had again two steps later. -/
theorem period_two (rises : DemandRises d) (renewal : RenewalNotRising R) {x : Nat} (high : x ≤ R 0) :
    ∀ n, R 0 + R 0 ≤ n → Law.orbit (left R d) x (n + 1 + 1) = Law.orbit (left R d) x n :=
  RunTurns.reversing_period_two (reverses_band rises renewal) (fun y _ => within renewal y) high

/-- From any start, under the same premises, from step `R 0 + R 0 + 1` on the run is had again two
steps later. -/
theorem period_two_any (rises : DemandRises d) (renewal : RenewalNotRising R) (x : Nat) :
    ∀ m, R 0 + R 0 ≤ m →
      Law.orbit (left R d) x (m + 1 + 1 + 1) = Law.orbit (left R d) x (m + 1) := fun m late =>
  (Law.orbit_shift (left R d) x (m + 1 + 1)).trans
    ((period_two rises renewal (within renewal x) m late).trans
      (Law.orbit_shift (left R d) x m).symm)

/-! ## Where it rests -/

/-- **A rest is a level that with its own demand makes up its renewal**, `d p + p = R p`, or zero where
demand takes the whole renewal (the collapse rest). -/
theorem rest_iff (p : Nat) : Rest R d p ↔ d p + p = R p ∨ (p = 0 ∧ R p ≤ d p) :=
  ⟨fun rest =>
    have e : R p - d p = p := rest
    match Nat.decLe (d p) (R p) with
    | .isTrue le => Or.inl ((Nat.add_comm (d p) p).trans
        (Eq.subst (motive := fun v => v + d p = R p) e (Naturals.sub_add_cancel le)))
    | .isFalse more =>
      have over : R p ≤ d p := Nat.le_of_lt (Nat.lt_of_not_le more)
      Or.inr ⟨e.symm.trans (sub_eq_zero_of_le over), over⟩,
   fun either => either.elim
     (fun sum => (congrArg (· - d p) sum.symm).trans (Naturals.add_sub_cancel_left (d p) p))
     (fun collapse => (sub_eq_zero_of_le collapse.2).trans collapse.1.symm)⟩

/-- Where renewal does not rise, every rest is at most `R 0`. -/
theorem rest_within (renewal : RenewalNotRising R) {p : Nat} (rest : Rest R d p) : p ≤ R 0 :=
  Nat.le_trans (Nat.le_of_eq (rest : left R d p = p).symm) (within renewal p)

/-- There is at most one rest (`fixed_unique_of_reverses`). -/
theorem rest_unique (rises : DemandRises d) (renewal : RenewalNotRising R) {p q : Nat}
    (restP : Rest R d p) (restQ : Rest R d q) : p = q :=
  fixed_unique_of_reverses (reverses_band rises renewal) (rest_within renewal restP)
    (rest_within renewal restQ) restP restQ

/-- Two levels `a < b` carried each to the other lie one below and one above any rest
(`straddles_of_reverses`). -/
theorem straddles (rises : DemandRises d) (renewal : RenewalNotRising R) {a b p : Nat}
    (rest : Rest R d p) (ab : left R d a = b) (ba : left R d b = a) (lt : a < b) : a < p ∧ p < b :=
  straddles_of_reverses (reverses_band rises renewal)
    (Nat.le_trans (Nat.le_of_eq ab.symm) (within renewal a)) (rest_within renewal rest) rest ab ba lt

/-- **Rest or alternation without end** (`rests_or_alternates_of_reverses`): where demand rises and
renewal does not, from a start up to `R 0`, either the level at step `R 0 + R 0` is a rest (a level
that with its demand makes up its renewal, or the collapse rest zero) and the run stands there for
ever, or at every later step the run moves and is had again two steps later. -/
theorem rests_or_alternates (rises : DemandRises d) (renewal : RenewalNotRising R) {x : Nat}
    (high : x ≤ R 0) :
    (Rest R d (Law.orbit (left R d) x (R 0 + R 0)) ∧
      ∀ k, Law.orbit (left R d) x (R 0 + R 0 + k) = Law.orbit (left R d) x (R 0 + R 0)) ∨
    (∀ k, Law.orbit (left R d) x (R 0 + R 0 + k + 1) ≠ Law.orbit (left R d) x (R 0 + R 0 + k) ∧
      Law.orbit (left R d) x (R 0 + R 0 + k + 1 + 1) = Law.orbit (left R d) x (R 0 + R 0 + k)) :=
  rests_or_alternates_of_reverses (reverses_band rises renewal) (fun y _ => within renewal y) high

/-! ## With demand rising strictly, an alternation that never comes to rest -/

/-- Where demand rises strictly and renewal does not, a lower level leaves more than a higher one
whose leaving is positive. -/
theorem left_drops (rising : DemandRisesStrictly d) (renewal : RenewalNotRising R) {y z : Nat}
    (lt : y < z) (pos : 0 < left R d z) : left R d z < left R d y :=
  have under : d z ≤ R z := Nat.ge_of_not_lt fun over => Nat.lt_irrefl 0
    (Eq.subst (motive := fun v => 0 < v) (sub_eq_zero_of_le (Nat.le_of_lt over)) pos)
  Nat.lt_of_lt_of_le (CoreHelpers.sub_lt_sub_of_lt (rising y z lt) under)
    (Nat.sub_le_sub_right (renewal y z (Nat.le_of_lt lt)) (d y))

/-- **Two levels carried to the same positive level are one.** Where demand rises strictly and
renewal does not. -/
theorem left_injective_pos (rising : DemandRisesStrictly d) (renewal : RenewalNotRising R)
    {y z : Nat} (same : left R d y = left R d z) (pos : 0 < left R d z) : y = z :=
  match Nat.lt_or_ge y z with
  | .inl lt => absurd same (Nat.ne_of_gt (left_drops rising renewal lt pos))
  | .inr ge => match Nat.eq_or_lt_of_le ge with
    | .inl eq => eq.symm
    | .inr lt => absurd same (Nat.ne_of_lt
        (left_drops rising renewal lt (Eq.subst (motive := fun v => 0 < v) same.symm pos)))

/-- **A run reaches a positive rest only by starting there.** Where demand rises strictly and renewal
does not, and `p` is a positive rest, a run that is at `p` at any step started at `p`. -/
theorem reached_only_from (rising : DemandRisesStrictly d) (renewal : RenewalNotRising R)
    {p x : Nat} (rest : Rest R d p) (pos : 0 < p) :
    ∀ n, Law.orbit (left R d) x n = p → x = p
  | 0, at0 => at0
  | n + 1, atN =>
    have e : left R d p = p := rest
    reached_only_from rising renewal rest pos n
      (left_injective_pos rising renewal
        ((atN : left R d (Law.orbit (left R d) x n) = p).trans e.symm)
        (Eq.subst (motive := fun v => 0 < v) e.symm pos))

/-- Where demand at nothing takes the whole renewal and demand rises while renewal does not, every
level is followed by zero. -/
theorem collapse_left (rises : DemandRises d) (renewal : RenewalNotRising R) (all : R 0 ≤ d 0)
    (y : Nat) : left R d y = 0 :=
  sub_eq_zero_of_le (Nat.le_trans (renewal 0 y (Nat.zero_le y))
    (Nat.le_trans all (rises 0 y (Nat.zero_le y))))

/-- **Collapse, or an alternation that never comes to rest.** Where demand rises strictly and renewal does not,
exactly one of two holds. Either demand at nothing takes the whole renewal (`R 0 ≤ d 0`), and every
run is at zero from step one. Or `d 0 < R 0`, and every start that is not a rest moves at every step
for ever; from a start up to `R 0` it is, from step `R 0 + R 0` on, had again two steps later, so it
moves between the same two levels. No rest need exist. -/
theorem collapses_or_never_settles (rising : DemandRisesStrictly d) (renewal : RenewalNotRising R) :
    (R 0 ≤ d 0 ∧ ∀ x n, Law.orbit (left R d) x (n + 1) = 0) ∨
    (d 0 < R 0 ∧ ∀ x, ¬ Rest R d x →
      (∀ k, Law.orbit (left R d) x (k + 1) ≠ Law.orbit (left R d) x k) ∧
      (x ≤ R 0 → ∀ k,
        Law.orbit (left R d) x (R 0 + R 0 + k + 1 + 1) = Law.orbit (left R d) x (R 0 + R 0 + k))) :=
  match Nat.decLe (R 0) (d 0) with
  | .isTrue all => Or.inl ⟨all, fun x n =>
      collapse_left rising.rises renewal all (Law.orbit (left R d) x n)⟩
  | .isFalse more =>
    have lt : d 0 < R 0 := Nat.lt_of_not_le more
    have zeroMoves : ¬ Rest R d 0 := fun rest => ((rest_iff 0).1 rest).elim
      (fun e => Nat.ne_of_lt lt (e : d 0 = R 0))
      (fun c => Nat.lt_irrefl (d 0) (Nat.lt_of_lt_of_le lt c.2))
    Or.inr ⟨lt, fun x notRest =>
      ⟨fun k same =>
        have rest : Rest R d (Law.orbit (left R d) x k) := same
        (Nat.eq_zero_or_pos (Law.orbit (left R d) x k)).elim
          (fun zero => zeroMoves (Eq.subst (motive := Rest R d) zero rest))
          (fun pos => notRest (Eq.subst (motive := Rest R d)
            (reached_only_from rising renewal rest pos k rfl).symm rest)),
       fun high k => period_two rising.rises renewal high (R 0 + R 0 + k) (Nat.le_add_right _ k)⟩⟩

/-! ## Witnesses and the stock's alternations -/

/-! Renewal one, demand the level: no rest; nothing and one are swapped. -/

namespace NoRest

theorem premises : DemandRisesStrictly (fun x => x) ∧ RenewalNotRising (fun _ => 1) :=
  ⟨fun _ _ lt => lt, fun _ _ _ => Nat.le_refl 1⟩

/-- **No level is a rest.** -/
theorem no_rest : ∀ p, ¬ Rest (fun _ => 1) (fun x => x) p
  | 0, r => (by decide : ¬ (1 : Nat) - 0 = 0) r
  | 1, r => (by decide : ¬ (1 : Nat) - 1 = 1) r
  | p + 2, r => Nat.ne_of_gt (Nat.zero_lt_succ (p + 1))
      ((r : 1 - (p + 2) = p + 2).symm.trans
        (sub_eq_zero_of_le (Nat.succ_le_succ (Nat.zero_le (p + 1)))))

/-- **The run from nothing is one, then nothing, every second step.** -/
theorem swaps_zero_one :
    Law.orbit (left (fun _ => 1) (fun x => x)) 0 1 = 1 ∧
      ∀ k, Law.orbit (left (fun _ => 1) (fun x => x)) 0 (2 * k) = 0 :=
  ⟨rfl, Law.orbit_mul (next := left (fun _ => 1) (fun x => x)) (s := 0) (p := 2) rfl⟩

end NoRest

/-- `ReflexivePrediction.Reflecting.reflect` is `left` with renewal two and demand the level. -/
theorem reflect_is_left (v : Nat) :
    ReflexivePrediction.Reflecting.reflect v = left (fun _ => 2) (fun x => x) v := rfl

/-- **Every run of the reflection other than from one moves at every step for ever**, a case of
`collapses_or_never_settles`; its rest is one. -/
theorem reflect_never_settles {x : Nat} (away : x ≠ 1) :
    ∀ k, Law.orbit ReflexivePrediction.Reflecting.reflect x (k + 1) ≠
      Law.orbit ReflexivePrediction.Reflecting.reflect x k :=
  (collapses_or_never_settles (R := fun _ => 2) (d := fun x => x) (fun _ _ lt => lt)
      (fun _ _ _ => Nat.le_refl 2)).elim
    (fun c => absurd c.1 (by decide))
    (fun c => (c.2 x fun rest => away (rest_unique (R := fun _ => 2) (d := fun x => x)
      (fun _ _ le => le) (fun _ _ _ => Nat.le_refl 2) rest
      ReflexivePrediction.Reflecting.middle_right)).1)

/-- **`RegimeMargin.Alternation`'s step under a draw of one agrees with `left` on its band up to two**,
with renewal two and demand `x - 1`; both keep that band, so its runs from the band are runs of
`left`. -/
theorem alternation_on_band : ∀ x, x ≤ 2 →
    RegimeMargin.step RegimeMargin.Alternation.giving 1 x = left (fun _ => 2) (fun x => x - 1) x
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | n + 3, high => absurd high (Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide) (Nat.le_add_left 3 n)))

/-! Renewal three at nothing and two above, demand `x - 2`: the run from nothing turns twice and
rests at two. It reaches the rest from one because demand and renewal are both flat between one and
two, so one and two leave the same; under a strictly rising demand that cannot happen
(`left_injective_pos`, `collapses_or_never_settles`). -/

namespace TurnsThenRests

/-- Three at nothing, two at every positive level. -/
def renewal (x : Nat) : Nat := 2 + (1 - x)

/-- Nothing up to two, then one more for each level. -/
def demand (x : Nat) : Nat := x - 2

theorem premises : DemandRises demand ∧ RenewalNotRising renewal :=
  ⟨fun _ _ le => Nat.sub_le_sub_right le 2,
   fun _ _ le => Nat.add_le_add_left (Naturals.sub_antitone 1 le) 2⟩

/-- Two is the rest: its demand, nothing, and itself make up its renewal. -/
theorem rest : Rest renewal demand 2 := rfl

/-- **One and two leave the same**, as demand and renewal are flat between them; demand does not
rise strictly. -/
theorem flat : left renewal demand 1 = left renewal demand 2 ∧ ¬ DemandRisesStrictly demand :=
  ⟨rfl, fun s => absurd (s 1 2 (by decide)) (by decide)⟩

/-- **The run from nothing rises to three, falls to one, rises to two, and stays at two.** -/
theorem turns_then_rests :
    Law.orbit (left renewal demand) 0 1 = 3 ∧ Law.orbit (left renewal demand) 0 2 = 1 ∧
      ∀ k, Law.orbit (left renewal demand) 0 (k + 3) = 2 :=
  ⟨rfl, rfl, stays⟩
where
  stays : ∀ k, Law.orbit (left renewal demand) 0 (k + 3) = 2
    | 0 => rfl
    | k + 1 => (congrArg (left renewal demand) (stays k)).trans (rest : left renewal demand 2 = 2)

end TurnsThenRests

/-! ## Walls -/

/-- The other reading of the level: it adds what it takes, the lesser of its demand and the renewal
at that level. -/
def accrue (R d : Nat → Nat) (x : Nat) : Nat := x + min (d x) (R x)

/-- A level read by `accrue` never falls. -/
theorem accrue_never_lowers (R d : Nat → Nat) (x : Nat) : x ≤ accrue R d x :=
  Nat.le_add_right x _

/-! Demand one more than the level, renewal `3 - x`: read by `accrue` the run climbs to three, where
renewal gives nothing, and stays; read by `left` it alternates. -/

namespace ClimbsToExhaustion

/-- Three less the level. -/
def renewal (x : Nat) : Nat := 3 - x

/-- Both premises hold: demand rises strictly, renewal does not rise. -/
theorem premises : DemandRisesStrictly Nat.succ ∧ RenewalNotRising renewal :=
  ⟨fun _ _ lt => Nat.succ_lt_succ lt, fun _ _ le => Naturals.sub_antitone 3 le⟩

/-- The step reading what the level gains. -/
def step : Nat → Nat := accrue renewal Nat.succ

/-- **From nothing the run is one at step one and three, where renewal gives nothing, from step two
on.** -/
theorem climbs : Law.orbit step 0 1 = 1 ∧ renewal 3 = 0 ∧ ∀ k, Law.orbit step 0 (k + 2) = 3 :=
  ⟨rfl, rfl, top⟩
where
  top : ∀ k, Law.orbit step 0 (k + 2) = 3
    | 0 => rfl
    | k + 1 => (congrArg step (top k)).trans (rfl : step 3 = 3)

/-- **The run never falls.** -/
theorem never_falls (n : Nat) : Law.orbit step 0 n ≤ Law.orbit step 0 (n + 1) :=
  accrue_never_lowers renewal Nat.succ _

/-- **Its step does not reverse the order of the band up to three:** nothing goes to one, one to
three. -/
theorem not_reversing : ¬ Reverses step 3 :=
  fun anti => absurd (anti 0 1 (by decide) (by decide)) (by decide)

/-- Under `left` the same demand and renewal have no rest. -/
theorem no_rest : ∀ p, ¬ Rest renewal Nat.succ p
  | 0, r => (by decide : ¬ renewal 0 - Nat.succ 0 = 0) r
  | p + 1, r => Nat.ne_of_gt (Nat.zero_lt_succ p)
      ((r : renewal (p + 1) - Nat.succ (p + 1) = p + 1).symm.trans
        (sub_eq_zero_of_le (Nat.le_trans (Nat.le_of_eq (Naturals.succ_sub_succ 2 p))
          (Nat.le_trans (Nat.sub_le 2 p) (Nat.le_add_left 2 p)))))

/-- **Under `left` every run moves at every step for ever**, and the run from nothing is two, then
nothing, every second step. -/
theorem alternates_under_left :
    Law.orbit (left renewal Nat.succ) 0 1 = 2 ∧
      (∀ k, Law.orbit (left renewal Nat.succ) 0 (2 * k) = 0) ∧
      ∀ x k, Law.orbit (left renewal Nat.succ) x (k + 1) ≠ Law.orbit (left renewal Nat.succ) x k :=
  ⟨rfl, Law.orbit_mul (next := left renewal Nat.succ) (s := 0) (p := 2) rfl,
   fun x => (collapses_or_never_settles premises.1 premises.2).elim
     (fun c => absurd c.1 (by decide)) (fun c => (c.2 x (no_rest x)).1)⟩

end ClimbsToExhaustion

/-- **A two-stock model, conserving, with the level the take.** At level `s.1` with reserve `s.2`, the take is the lesser of
the level's demand and the reserve with its renewal; the next level is the take, and the next reserve
what is left. -/
def conserve (R d : Nat → Nat) (s : Nat × Nat) : Nat × Nat :=
  (min (d s.1) (s.2 + R s.1), s.2 + R s.1 - min (d s.1) (s.2 + R s.1))

/-- **It balances:** the next reserve and the take make up the reserve and the renewal. -/
theorem conserve_balances (R d : Nat → Nat) (s : Nat × Nat) :
    (conserve R d s).2 + (conserve R d s).1 = s.2 + R s.1 :=
  Naturals.sub_add_cancel (RegimeMargin.Peaked.min_le_right' _ _)

/-! Demand `x + x`, renewal `4 - x`, conserved: period three under both premises, so the
rest-or-period-two law does not carry over to this model. -/

namespace ConservedPeriodThree

/-- Twice the level. -/
def demand (x : Nat) : Nat := x + x

/-- Four less the level. -/
def renewal (x : Nat) : Nat := 4 - x

/-- Both premises hold: demand rises strictly, renewal does not rise. -/
theorem premises : DemandRisesStrictly demand ∧ RenewalNotRising renewal :=
  ⟨fun _ _ lt => Nat.add_lt_add lt lt, fun _ _ le => Naturals.sub_antitone 4 le⟩

/-- The step. -/
def step : Nat × Nat → Nat × Nat := conserve renewal demand

/-- From level one with no reserve: level two with one kept, level three with none, and back. -/
theorem cycle :
    Law.orbit step (1, 0) 1 = (2, 1) ∧ Law.orbit step (1, 0) 2 = (3, 0) ∧
      Law.orbit step (1, 0) 3 = (1, 0) :=
  ⟨rfl, rfl, rfl⟩

/-- **The run returns every third step and at no earlier one.** -/
theorem returns : (∀ k, Law.orbit step (1, 0) (3 * k) = (1, 0)) ∧
    Law.orbit step (1, 0) 1 ≠ (1, 0) ∧ Law.orbit step (1, 0) 2 ≠ (1, 0) :=
  ⟨Law.orbit_mul (next := step) (s := (1, 0)) (p := 3) cycle.2.2,
   fun e => absurd (congrArg Prod.fst e) (by decide),
   fun e => absurd (congrArg Prod.fst e) (by decide)⟩

end ConservedPeriodThree

end LeftOfRenewal

end Becoming
