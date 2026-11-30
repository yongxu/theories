import Becoming.SelectionPace
import Becoming.SelectionHorizon

/-!
# Lineage inflow: how long a lineage lasts, and how fast it grows, on what flows in

Across any stretch balanced on a family, its ending stock plus what each formation takes
beyond what it gives, summed, equals its opening stock plus what flows in (`Flow.stock_drawn_on`).
`Flow.accumulates_on` uses gross transfers. `Flow.Balances.stock_gained` and
`Flow.Balances.stock_inflow` already bound net loss and rise. `Flow.Balances.lowered_by`
reads the case of no inflow at the grain of formations. `Flow.deficit_iff_drawn` rearranges
the ledger at a single step.

* For a distinct census whose members participate and have positive net draw (uptake in excess of their own
  giving, truncated at zero) of at least `d`, the guaranteed upkeep is `d * size`. If inflow is at most `I` and `I + e ≤ d * size` on every balanced
  step, ending stock plus `T * e` fits within opening stock (`outnumbering_within_stock`).
  The decline is strict for positive `e` and duration. Within `opening stock + 1` steps some
  generation's guaranteed upkeep is within `I` (`some_generation_within_inflow`).
  `LineageInflowCases.Pool` attains the bound.
* With balance on each listed condition of both families, both ending stocks and guaranteed
  upkeep fit within both opening stocks, inflow on their concatenation (including repeated
  entries), and the sum of each listed member's positive net gift to the source
  (`returns_with_union_inflow`). An empty source gives `members_within_inflow`. Gainlessness
  removes the concatenation's inflow (`returns_cover_overrun`), and one-way member flow removes
  the return (`members_within_two_stocks`). An overrun of both opening stocks by upkeep alone
  forces a positive member return in the gainless case (`return_of_outlasting`).
* Exact transmission of offspring number from any generation gives the final census as
  the sum of the founders' offspring numbers raised to the duration (`size_eq_founder_powers`).
  With zero lowering this sum is a lower bound. Any strict first size increase requires
  at least one founder with two children or more. Given that strict first increase, balance through the horizon, a cap
  `I` on inflow, and distinct final members standing inside the family at a positive floor,
  some transmission lowers by the horizon `2 * (opening stock + I) + 4`
  (`growth_forces_lowering_within`).
* Under the offspring-number reading, zero lowering also keeps later size ratios at least
  as large as the first wherever defined (`sizes_grow_ratio`, cross-multiplied). With
  balance and distinct final members standing inside the family at floor `m`, violating the
  first-ratio standing bound forces lowering to outweigh selection and raising together at
  one step (`open_lineage_lowered`). The doubling example attains the growth inequality at
  two steps. Reading: the strict lowering comparison is the open-family counterpart of
  Fisher's deterioration in `Reproduction.Flow.closed_lineage_lowered`.
* For descent into a balanced family with dissipating takers, reproducing steps with zero
  inflow cost at least one unit apiece (`reproducing_unfed_within_inflow`). Recurring taking
  precludes eventual zero inflow by `Flow.taking_not_recurring_from`; the gross neighbour is
  `Flow.uptake_needs_replenishment_from`.
* Exact transmission of offspring number preserves any founder floor on an inherited kind.
  Under the descent, gated-giver, global balance, active giving, dependence of every active formation
  (`W.Dependent`), draw and renewal hypotheses of
  `drawingCourse_of_exact_kind`, a nonempty inherited drawing kind with founder floor two
  supplies a drawing course.
  The all-drawer case and `DrawingCourse.first_crossing` give `exact_number_not_kept_while_met`.

Reading: splitting one formation into a net giver and a net taker can change both sides of
the draw and inflow accounting. The ratio bounds read the first ratio at generation zero.
The founder-power, deadline, census and two-stock bounds allow an arbitrary start.
-/

namespace Becoming

/-! ## The ledger -/

namespace Flow

variable {F C : Type}

/-- What the formations taking part draw from the family `cs` across the step from `t`: what each
takes from it beyond what it gives it (`Flow.residue`), summed over the formations taking part.
The dual of `Flow.inflow`. -/
def drawnFrom (L : Flow F C) (cs : List C) (t : Nat) : Nat :=
  total (L.present t) (L.residue cs t)

/-- **What is given to a family with what is drawn from it is what is taken from it with its
inflow.** For every flow, family and step, no premise: `replenishment + drawnFrom = uptake +
inflow`. Elementary bookkeeping: per formation `give + excess take give = take + excess give take`
(`excess_balance`), summed. -/
theorem replenishment_drawn (L : Flow F C) (cs : List C) (t : Nat) :
    L.replenishment cs t + L.drawnFrom cs t = L.uptake cs t + L.inflow cs t :=
  calc L.replenishment cs t + L.drawnFrom cs t
      = total (L.present t) (fun f => total cs (L.give t f)) + L.drawnFrom cs t :=
        congrArg (· + L.drawnFrom cs t)
          (total_swap (fun f c => L.give t f c) cs (L.present t)).symm
    _ = total (L.present t) (fun f => total cs (L.give t f) + L.residue cs t f) :=
        (total_add _ _ _).symm
    _ = total (L.present t) (fun f => total cs (L.take t f) +
          excess (total cs (L.give t f)) (total cs (L.take t f))) :=
        total_congr (fun f => excess_balance (total cs (L.give t f)) (total cs (L.take t f))) _
    _ = L.uptake cs t + L.inflow cs t :=
        (total_add _ _ _).trans (congrArg (· + L.inflow cs t)
          (total_swap (fun f c => L.take t f c) cs (L.present t)))

/-- The excess after summing all transfers is within the sum of the participants' draws. -/
theorem lost_le_drawn (L : Flow F C) (cs : List C) (t : Nat) : L.lost cs t ≤ L.drawnFrom cs t :=
  excess_le_of_le_add (Nat.le_trans (Nat.le_add_right _ (L.inflow cs t))
    (Nat.le_of_eq (L.replenishment_drawn cs t).symm))

/-- **A step of excess is a step at which more is drawn than flows in.** For every flow, family,
step and margin `e`, no premise: the family's uptake exceeds its replenishment by `e` or more
exactly where what is drawn from it exceeds its inflow by `e` or more, by rearranging the ledger. -/
theorem deficit_iff_drawn (L : Flow F C) (cs : List C) (t e : Nat) :
    L.replenishment cs t + e ≤ L.uptake cs t ↔ L.inflow cs t + e ≤ L.drawnFrom cs t :=
  have ledger := L.replenishment_drawn cs t
  ⟨fun deficit => Naturals.le_of_add_le_add_left (k := L.replenishment cs t)
      (calc L.replenishment cs t + (L.inflow cs t + e)
          = (L.replenishment cs t + e) + L.inflow cs t :=
            (congrArg (L.replenishment cs t + ·) (Nat.add_comm (L.inflow cs t) e)).trans
              (Nat.add_assoc _ _ _).symm
        _ ≤ L.uptake cs t + L.inflow cs t := Nat.add_le_add_right deficit _
        _ = L.replenishment cs t + L.drawnFrom cs t := ledger.symm),
   fun drawn => le_of_add_le_add_right (L.inflow cs t)
      (calc L.replenishment cs t + e + L.inflow cs t
          = L.replenishment cs t + (L.inflow cs t + e) :=
            (Nat.add_assoc _ _ _).trans
              (congrArg (L.replenishment cs t + ·) (Nat.add_comm e (L.inflow cs t)))
        _ ≤ L.replenishment cs t + L.drawnFrom cs t := Nat.add_le_add_left drawn _
        _ = L.uptake cs t + L.inflow cs t := ledger)⟩

variable {L : Flow F C} {W : Web F C}

/-- **The open ledger, exact.** Balanced on a family across the step from `t`: the family's stock
after the step with what is drawn from it is its stock before with its inflow. -/
theorem BalancesOn.stock_drawn {cs : List C} {t : Nat} (balances : L.BalancesOn W cs t) :
    W.stock cs (t + 1) + L.drawnFrom cs t = W.stock cs t + L.inflow cs t :=
  add_right_cancel (L.replenishment cs t) (by
    have over := balances.over
    have ledger := L.replenishment_drawn cs t
    calc W.stock cs (t + 1) + L.drawnFrom cs t + L.replenishment cs t
        = W.stock cs (t + 1) + (L.replenishment cs t + L.drawnFrom cs t) := by
          rw [Nat.add_assoc, Nat.add_comm (L.drawnFrom cs t)]
      _ = W.stock cs (t + 1) + L.uptake cs t + L.inflow cs t := by
          rw [ledger, Nat.add_assoc]
      _ = W.stock cs t + L.replenishment cs t + L.inflow cs t := by rw [over]
      _ = W.stock cs t + L.inflow cs t + L.replenishment cs t := Nat.add_right_comm _ _ _)

/-- **The open ledger over a stretch.** Balanced on a family across each step from `S` to
`S + N - 1`: the stock at `S + N` with everything drawn over the stretch is the stock at `S` with
everything that flowed in over it. `Flow.accumulates_on` is the same ledger in gross totals. -/
theorem stock_drawn_on {cs : List C} :
    ∀ S N, (∀ t, S ≤ t → t < S + N → L.BalancesOn W cs t) →
      W.stock cs (S + N) + total (steps S N) (L.drawnFrom cs) =
        W.stock cs S + total (steps S N) (L.inflow cs) :=
  fun S N balances => balance_over_stretch_on (q := fun t => W.stock cs t) S N
    fun t from_ below => (balances t from_ below).stock_drawn

/-- The balanced-on form of `Flow.Balances.stock_over_inflow`: balanced on a family across each step
of a stretch, its stock at the end is at most its stock at the start with what flowed in. -/
theorem stock_within_inflow_on {cs : List C} :
    ∀ S N, (∀ t, S ≤ t → t < S + N → L.BalancesOn W cs t) →
      W.stock cs (S + N) ≤ W.stock cs S + total (steps S N) (L.inflow cs) :=
  fun S N balances => Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_of_eq (stock_drawn_on S N balances))

/-! ## What flows in is drawn from beyond -/

/-- One formation's part of `inflow_le_drawn_beyond`: with `a, b` what it gives to and takes from a
family and `c, e` what it gives to and takes from a second, `excess a b ≤ excess e c + excess (a + c)
(b + e)`. -/
theorem excess_le_beyond (a b c e : Nat) :
    excess a b ≤ excess e c + excess (a + c) (b + e) :=
  have h := SelectionPace.excess_add_le (a + c) e (b + e) c
  by
    rw [Nat.add_right_comm b e c, Nat.add_assoc a c e, Nat.add_assoc b c e,
      excess_add_right, Nat.add_comm (excess (a + c) (b + e))] at h
    exact h

/-- **What flows into a family is drawn from beyond it, rise or no rise.** For every flow, two
families `ds` and `rest` and step, no premise: what flows into `ds` is at most what is drawn from
`rest` and what flows into the two together. -/
theorem inflow_le_drawn_beyond (L : Flow F C) (ds rest : List C) (t : Nat) :
    L.inflow ds t ≤ L.drawnFrom rest t + L.inflow (ds ++ rest) t :=
  Nat.le_trans
    (total_le (L.present t) fun f _ => by
      show excess (total ds (L.give t f)) (total ds (L.take t f)) ≤
        excess (total rest (L.take t f)) (total rest (L.give t f)) +
          excess (total (ds ++ rest) (L.give t f)) (total (ds ++ rest) (L.take t f))
      rw [total_append, total_append]
      exact excess_le_beyond _ _ _ _)
    (Nat.le_of_eq (total_add _ _ _))

/-- **The source falls by at least the family inflow less the inflows into the source and the union.** Balanced on a second family `rest` across
the step from `t`: its stock after the step with what flows into `ds` is at most its stock before
with what flows into `rest` and what flows into the two together. -/
theorem BalancesOn.inflow_within_beyond {ds rest : List C} {t : Nat}
    (balances : L.BalancesOn W rest t) :
    W.stock rest (t + 1) + L.inflow ds t ≤
      W.stock rest t + L.inflow rest t + L.inflow (ds ++ rest) t :=
  calc W.stock rest (t + 1) + L.inflow ds t
      ≤ W.stock rest (t + 1) + (L.drawnFrom rest t + L.inflow (ds ++ rest) t) :=
        Nat.add_le_add_left (inflow_le_drawn_beyond L ds rest t) _
    _ = W.stock rest t + L.inflow rest t + L.inflow (ds ++ rest) t := by
        rw [← Nat.add_assoc, balances.stock_drawn]

/-- Over a stretch: balanced on `rest` across each step from `S` to `S + N - 1`, its stock at the
end with everything that flowed into `ds` is at most its stock at the start with everything that
flowed into `rest` and into the two together. -/
theorem inflow_within_beyond_on {ds rest : List C} :
    ∀ S N, (∀ t, S ≤ t → t < S + N → L.BalancesOn W rest t) →
      W.stock rest (S + N) + total (steps S N) (L.inflow ds) ≤
        W.stock rest S + total (steps S N) (fun t => L.inflow rest t + L.inflow (ds ++ rest) t) :=
  fun S N balances => calc
    W.stock rest (S + N) + total (steps S N) (L.inflow ds)
        ≤ W.stock rest (S + N) + total (steps S N)
            (fun t => L.drawnFrom rest t + L.inflow (ds ++ rest) t) :=
          Nat.add_le_add_left (total_le _ fun t _ => inflow_le_drawn_beyond L ds rest t) _
    _ = W.stock rest S + total (steps S N) (fun t => L.inflow rest t + L.inflow (ds ++ rest) t) := by
        rw [total_add, ← Nat.add_assoc, stock_drawn_on S N balances, Nat.add_assoc,
          ← total_add]

end Flow

namespace LineageInflow

open SelectionTerm

/-- A step below `0 + T` is below `T`. -/
theorem below_of_zero_add {t T : Nat} (lt : t < 0 + T) : t < T :=
  Eq.subst (motive := fun x => t < x) (Nat.zero_add T) lt

/-- Bounded at each step below `T` by `I`, a quantity totals at most `T * I` over the first `T`
steps. -/
theorem total_steps_le {q : Nat → Nat} {I T : Nat} (le : ∀ t, t < T → q t ≤ I) :
    total (steps 0 T) q ≤ T * I :=
  Regulation.total_steps_le fun t _ lt => le t (below_of_zero_add lt)

section Census

variable {F C : Type} {L : Flow F C} {W : Web F C} {G : Generations F}

/-- **A census's upkeep is within what is drawn.** Where no member of the census's generation at
`t` is listed twice and each takes part at `t` and its uptake from `ds` in excess of its own giving is at least `d`, the floor summed over members
is at most what is drawn from `ds` at `t`. -/
theorem upkeep_le_drawn {ds : List C} {d t : Nat} (distinct : Distinct (G.family t))
    (upkeep : ∀ p, p ∈ G.family t → p ∈ L.present t ∧ d ≤ L.residue ds t p) :
    d * G.size t ≤ L.drawnFrom ds t :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_comm d _)) (Nat.le_trans
    (PacedStock.total_ge_length_mul d _ _ fun p mp => (upkeep p mp).2)
    (total_le_of_support distinct fun p mp _ => (upkeep p mp).1))

/-- **A census whose upkeep exceeds what flows in puts its family in the regime of excess.**
Where no member of generation `t` is listed twice, each takes part at `t` and its positive net draw after its own giving on `ds` is at least `d`, at most `I` flows into `ds` at `t`, and `I + e ≤ d * size t`: the uptake of `ds` at `t`
exceeds its replenishment by `e` or more. -/
theorem upkeep_above_inflow_is_excess {ds : List C} {d I e t : Nat}
    (distinct : Distinct (G.family t))
    (upkeep : ∀ p, p ∈ G.family t → p ∈ L.present t ∧ d ≤ L.residue ds t p)
    (fed : L.inflow ds t ≤ I) (outnumbers : I + e ≤ d * G.size t) :
    L.replenishment ds t + e ≤ L.uptake ds t :=
  (Flow.deficit_iff_drawn L ds t e).mpr
    (Nat.le_trans (Nat.add_le_add_right fed e)
      (Nat.le_trans outnumbers (upkeep_le_drawn distinct upkeep)))

/-- From any start, upkeep exceeding the inflow cap by `e` costs at least `e` per step. -/
theorem outnumbering_within_stock {ds : List C} {d I e S T : Nat}
    (balances : ∀ k, k < T → L.BalancesOn W ds (S + k))
    (distinct : ∀ k, k < T → Distinct (G.family (S + k)))
    (upkeep : ∀ k p, k < T → p ∈ G.family (S + k) →
      p ∈ L.present (S + k) ∧ d ≤ L.residue ds (S + k) p)
    (fed : ∀ k, k < T → L.inflow ds (S + k) ≤ I)
    (outnumbers : ∀ k, k < T → I + e ≤ d * G.size (S + k)) :
    W.stock ds (S + T) + T * e ≤ W.stock ds S :=
  Flow.deficit_bounded_prefix T balances fun k lt =>
    upkeep_above_inflow_is_excess (distinct k lt) (fun p mp => upkeep k p lt mp)
      (fed k lt) (outnumbers k lt)

/-- Among the first `stock at S + 1` steps from `S`, some generation's guaranteed upkeep `d * size` is within the cap. -/
theorem some_generation_within_inflow {ds : List C} {d I S : Nat}
    (balances : ∀ k, k < W.stock ds S + 1 → L.BalancesOn W ds (S + k))
    (distinct : ∀ k, k < W.stock ds S + 1 → Distinct (G.family (S + k)))
    (upkeep : ∀ k p, k < W.stock ds S + 1 → p ∈ G.family (S + k) →
      p ∈ L.present (S + k) ∧ d ≤ L.residue ds (S + k) p)
    (fed : ∀ k, k < W.stock ds S + 1 → L.inflow ds (S + k) ≤ I) :
    ∃ k, k < W.stock ds S + 1 ∧ d * G.size (S + k) ≤ I :=
  Reproduction.search (fun k => Nat.decLe (d * G.size (S + k)) I) _ fun none =>
    have runs := outnumbering_within_stock (e := 1) balances distinct upkeep fed fun k lt =>
      match Nat.lt_or_ge I (d * G.size (S + k)) with
      | .inl above => above
      | .inr within => absurd within (none k lt)
    Nat.not_succ_le_self _ (Nat.le_trans
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_add_left _ _)) runs)

/-! ## Two stocks read as one -/

section TwoStocks

variable {ds rest : List C} {d S T : Nat}
    (balances : ∀ t, S ≤ t → t < S + T → L.BalancesOn W ds t)
    (source : ∀ t, S ≤ t → t < S + T → L.BalancesOn W rest t)
    (distinct : ∀ t, S ≤ t → t < S + T → Distinct (G.family t))
    (upkeep : ∀ t p, S ≤ t → t < S + T → p ∈ G.family t → p ∈ L.present t ∧ d ≤ L.residue ds t p)
    (closed : ∀ t, S ≤ t → t < S + T → L.GainlessOn (ds ++ rest) t)

include balances source distinct upkeep in
/-- Both ending stocks and guaranteed upkeep fit within both opening stocks, inflow into
the concatenated condition lists and the sum of each listed member's positive net source gift. -/
theorem returns_with_union_inflow :
    W.stock ds (S + T) + W.stock rest (S + T) + d * total (steps S T) G.size ≤
      W.stock ds S + W.stock rest S + total (steps S T) (L.inflow (ds ++ rest)) +
        total (steps S T) (fun t => total (G.family t) fun p =>
          excess (total rest (L.give t p)) (total rest (L.take t p))) := by
  let back := fun t p => excess (total rest (L.give t p)) (total rest (L.take t p))
  have each (t : Nat) (lo : S ≤ t) (hi : t < S + T) :
      d * G.size t ≤ L.drawnFrom (ds ++ rest) t + total (G.family t) (back t) := by
    calc d * G.size t = (G.family t).length * d := Nat.mul_comm _ _
      _ ≤ total (G.family t) (fun p => L.residue (ds ++ rest) t p + back t p) := by
        apply PacedStock.total_ge_length_mul
        intro p mp
        rw [Nat.add_comm]
        apply Nat.le_trans (upkeep t p lo hi mp).2
        unfold Becoming.Flow.residue
        rw [total_append, total_append]
        exact Becoming.Flow.excess_le_beyond _ _ _ _
      _ ≤ _ := by
        rw [total_add]
        exact Nat.add_le_add_right (total_le_of_support (distinct t lo hi)
          fun p mp _ => (upkeep t p lo hi mp).1) _
  have ledger := Becoming.Flow.stock_drawn_on (L := L) (W := W) (cs := ds ++ rest) S T
    (fun t lo hi c mc => (mem_append_cases mc).elim (balances t lo hi c) (source t lo hi c))
  have split (u : Nat) : W.stock (ds ++ rest) u = W.stock ds u + W.stock rest u :=
    total_append (W.level u) rest ds
  rw [split, split] at ledger
  rw [← ledger, Nat.add_assoc (W.stock ds (S + T) + W.stock rest (S + T)), ← total_add, ← total_mul]
  exact Nat.add_le_add_left (total_le _ fun t mt =>
    each t (between_of_mem_steps mt).1 (between_of_mem_steps mt).2) _

include balances source distinct upkeep closed in
/-- Member returns to the source cover any overrun of the two opening stocks, including what
still stands at the end. Only the participating members' positive net gifts to `rest` are counted. -/
theorem returns_cover_overrun :
    W.stock ds (S + T) + W.stock rest (S + T) + d * total (steps S T) G.size ≤
      W.stock ds S + W.stock rest S + total (steps S T) (fun t =>
        total (G.family t) fun p => excess (total rest (L.give t p)) (total rest (L.take t p))) := by
  have bound := returns_with_union_inflow balances source distinct upkeep
  have zero : total (steps S T) (L.inflow (ds ++ rest)) = 0 := total_eq_zero fun t mt =>
    (Becoming.Flow.gainlessOn_iff_inflow.mp
      (closed t (between_of_mem_steps mt).1 (between_of_mem_steps mt).2))
  rw [zero, Nat.add_zero] at bound
  exact bound

include balances source distinct upkeep closed in
/-- Where members give the source no more than they take, its return term is zero. -/
theorem members_within_two_stocks
    (oneWay : ∀ t p, S ≤ t → t < S + T → p ∈ G.family t →
      total rest (L.give t p) ≤ total rest (L.take t p)) :
    W.stock ds (S + T) + W.stock rest (S + T) + d * total (steps S T) G.size ≤
      W.stock ds S + W.stock rest S := by
  have h := returns_cover_overrun balances source distinct upkeep closed
  have zero : total (steps S T) (fun t => total (G.family t) fun p =>
      excess (total rest (L.give t p)) (total rest (L.take t p))) = 0 :=
    total_eq_zero fun t mt => total_eq_zero fun p mp => Becoming.Flow.excess_zero_of_le
      (oneWay t p (between_of_mem_steps mt).1 (between_of_mem_steps mt).2 mp)
  rw [zero, Nat.add_zero] at h
  exact h

/-- Member-steps on any balanced stretch cost at least `d` each under distinctness and upkeep. -/
theorem members_within_inflow {ds : List C} {d S T : Nat}
    (balances : ∀ t, S ≤ t → t < S + T → L.BalancesOn W ds t)
    (distinct : ∀ t, S ≤ t → t < S + T → Distinct (G.family t))
    (upkeep : ∀ t p, S ≤ t → t < S + T → p ∈ G.family t → p ∈ L.present t ∧ d ≤ L.residue ds t p) :
    W.stock ds (S + T) + d * total (steps S T) G.size ≤
      W.stock ds S + total (steps S T) (L.inflow ds) := by
  have bound := returns_with_union_inflow (rest := []) balances
    (fun _ _ _ _ mc => nomatch mc) distinct upkeep
  have noReturns : total (steps S T) (fun t => total (G.family t) fun _ => 0) = 0 :=
    total_eq_zero fun t _ => total_zero (G.family t)
  change W.stock ds (S + T) + 0 + _ ≤ W.stock ds S + 0 +
    total (steps S T) (L.inflow (ds ++ [])) +
    total (steps S T) (fun t => total (G.family t) fun _ => 0) at bound
  rw [ListTests.append_nil, noReturns, Nat.add_zero] at bound
  exact bound

variable (outlasts : W.stock ds S + W.stock rest S < d * total (steps S T) G.size)

include balances distinct upkeep outlasts in
/-- If upkeep exceeds the two opening stocks, more flows into the family than the source held. -/
theorem inflow_of_outlasting : W.stock rest S < total (steps S T) (L.inflow ds) :=
  Naturals.lt_of_add_lt_add_left (Nat.lt_of_lt_of_le outlasts
    (Nat.le_trans (Nat.le_add_left _ _) (members_within_inflow balances distinct upkeep)))

include balances source distinct upkeep closed outlasts in
/-- Under the same overrun with the union gainless, some member makes a positive net return. -/
theorem return_of_outlasting : ∃ t p, S ≤ t ∧ t < S + T ∧ p ∈ G.family t ∧
    total rest (L.take t p) < total rest (L.give t p) := by
  have more := Nat.lt_of_lt_of_le outlasts (Nat.le_trans (Nat.le_add_left _ _)
    (returns_cover_overrun balances source distinct upkeep closed))
  have pos := Naturals.lt_of_add_lt_add_left (a := 0) more
  obtain ⟨t, mt, gave⟩ := total_pos (steps S T) pos
  obtain ⟨p, mp, gave⟩ := total_pos (G.family t) gave
  exact ⟨t, p, (between_of_mem_steps mt).1, (between_of_mem_steps mt).2, mp, excess_pos.mp gave⟩

end TwoStocks

end Census

/-! ## Growth from the first ratio and from the individual founders -/

section Growth

variable {α : Type}

/-- If the measured totals at zero and `T` are the following generation sizes, and before
`T` neither discord nor lowering occurs, the ratio at `T` is at least the first ratio
(cross-multiplied). Reading all members by offspring number supplies the endpoint identities
and zero discord. -/
theorem ratio_kept {G : Generations α} {T : Nat}
    (initial : G.sum 0 = G.size 1) (last : G.sum T = G.size (T + 1))
    (unopposed : ∀ t, t < T → G.discordAt t = 0) (unlowered : ∀ t, t < T → G.loweredAt t = 0) :
    G.size T * G.size 1 ≤ G.size 0 * G.size (T + 1) := by
  have h := G.not_lower T fun t lt => G.not_lower_step (unopposed t lt) (unlowered t lt)
  rw [initial, last] at h
  exact h

/-- **A sequence whose step ratios stay at least as large as its first grows at least as that ratio's
powers**: for every `s : Nat → Nat` and `T`, where `s 1 * s t ≤ s 0 * s (t + 1)` at each `t < T`,
`s 1 ^ T * s 0 ≤ s 0 ^ T * s T`. -/
theorem pow_ratio_of_steps (s : Nat → Nat) :
    ∀ T, (∀ t, t < T → s 1 * s t ≤ s 0 * s (t + 1)) → s 1 ^ T * s 0 ≤ s 0 ^ T * s T
  | 0, _ => Nat.le_of_eq rfl
  | T + 1, each => calc
      s 1 ^ (T + 1) * s 0 = s 1 * (s 1 ^ T * s 0) := by
        rw [Nat.pow_succ, Nat.mul_comm (s 1 ^ T) (s 1), mul_assoc_nat]
      _ ≤ s 1 * (s 0 ^ T * s T) :=
        Nat.mul_le_mul_left _ (pow_ratio_of_steps s T fun t lt => each t (Nat.lt_succ_of_lt lt))
      _ = s 0 ^ T * (s 1 * s T) := mul_turn _ _ _
      _ ≤ s 0 ^ T * (s 0 * s (T + 1)) := Nat.mul_le_mul_left _ (each T (Nat.lt_succ_self T))
      _ = s 0 ^ (T + 1) * s (T + 1) := by rw [Nat.pow_succ, mul_assoc_nat]

/-- **The sizes grow at least geometrically, at the first ratio.** Read by offspring number, where
transmission lowers no offspring number at any step `t` with `t + 1 < T`:
`size 1 ^ T * size 0 ≤ size 0 ^ T * size T`. -/
theorem sizes_grow_ratio {G : Generations α} (number : Reproduction.Generations.ByNumber G) :
    ∀ T, (∀ t, t + 1 < T → G.loweredAt t = 0) →
      G.size 1 ^ T * G.size 0 ≤ G.size 0 ^ T * G.size T :=
  fun T unlowered => pow_ratio_of_steps G.size T fun _ lt =>
    Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ _))
      (ratio_kept (Reproduction.Generations.ByNumber.sum_eq number 0)
        (Reproduction.Generations.ByNumber.sum_eq number _)
        (fun t _ => Reproduction.Generations.ByNumber.discord_none number t) fun t' lt' =>
        unlowered t' (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt') lt))

/-- **The whole-number case.** Read by offspring number, where the first step multiplies the size
by `k` or more and transmission lowers no offspring number at any step `t` with `t + 1 < T`:
`k ^ T * size 0 ≤ size T`. -/
theorem sizes_grow {G : Generations α} (number : Reproduction.Generations.ByNumber G) {k : Nat}
    (first : k * G.size 0 ≤ G.size 1) :
    ∀ T, (∀ t, t + 1 < T → G.loweredAt t = 0) → k ^ T * G.size 0 ≤ G.size T :=
  fun T unlowered => match Nat.eq_zero_or_pos (G.size 0) with
  | .inl zero => by rw [zero, Nat.mul_zero]; exact Nat.zero_le _
  | .inr pos => le_of_mul_le_mul (Nat.pow_pos (n := T) pos) (calc
      G.size 0 ^ T * (k ^ T * G.size 0) = (k * G.size 0) ^ T * G.size 0 := by
        rw [Naturals.mul_pow_eq, ← mul_assoc_nat, Nat.mul_comm (G.size 0 ^ T) (k ^ T)]
      _ ≤ G.size 1 ^ T * G.size 0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left first T)
      _ ≤ G.size 0 ^ T * G.size T := sizes_grow_ratio number T unlowered)

/-- Telescope the remaining offspring-number powers. Equality and lower bounds use the
same count: a parent with n children contributes n copies of its remaining power. -/
private theorem compare_founder_powers {G : Generations α} (S T : Nat) (R : Nat → Nat → Prop)
    (refl : ∀ n, R n n) (trans : ∀ {a b c}, R a b → R b c → R a c)
    (sum : ∀ (ps : List α) (f g : α → Nat), (∀ p, p ∈ ps → R (f p) (g p)) →
      R (total ps f) (total ps g))
    (child : ∀ j, j + 1 < T → ∀ p, p ∈ G.family (S+j) → ∀ q, q ∈ G.kids (S+j) p →
      ∀ r, R (G.offspringNumber (S+j) p ^ r) (G.offspringNumber (S+j+1) q ^ r)) :
    R (total (G.family S) (fun p => G.offspringNumber S p ^ T)) (G.size (S+T)) := by
  have through (r j : Nat) (ends : j + r = T) :
      R (total (G.family (S+j)) (fun p => G.offspringNumber (S+j) p ^ r)) (G.size (S+T)) := by
    induction r generalizing j with
    | zero =>
      rw [← ends]
      change R (total (G.family (S+j)) (fun _ => 1)) (G.family (S+j)).length
      rw [total_ones]
      exact refl _
    | succ r ih =>
      have next : j + 1 + r = T := (Nat.succ_add j r).trans ends
      apply trans _ (ih (j+1) next)
      change R _ (total ((G.family (S+j)).flatMap (G.kids (S+j)))
        (fun q => G.offspringNumber (S+j+1) q ^ r))
      rw [Generations.total_flatMap]
      apply sum
      intro p mp
      have count : total (G.kids (S+j) p) (fun _ => G.offspringNumber (S+j) p ^ r) =
          G.offspringNumber (S+j) p * G.offspringNumber (S+j) p ^ r := total_const _ _
      rw [Nat.pow_succ, Nat.mul_comm, ← count]
      apply sum
      intro q mq
      cases r with
      | zero => exact refl 1
      | succ r =>
        exact child j (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos r))
          (Nat.le_of_eq next)) p mp q mq (r+1)
  exact through T 0 (Nat.zero_add T)

/-- Under exact transmission the final size counts each founder with its own offspring
number raised to the duration. The last birth does not constrain the children's numbers. -/
theorem size_eq_founder_powers {G : Generations α} (S T : Nat)
    (number : Reproduction.Generations.ByNumber G)
    (exact : ∀ j, j + 1 < T → Exact (G.family (S+j)) (G.kids (S+j))
      (G.amount (S+j)) (G.amount (S+j+1))) :
    G.size (S+T) = total (G.family S) (fun p => G.offspringNumber S p ^ T) :=
  (compare_founder_powers S T Eq (fun _ => rfl) Eq.trans
    (fun _ _ _ agree => total_congr_on agree) fun j lt p mp q mq r =>
      congrArg (· ^ r) ((number _ p).symm.trans ((exact j lt p mp q mq).symm.trans (number _ q)))).symm

/-- Zero lowering suffices for the founder-power sum to bound final size from below. -/
theorem founder_powers_le_size {G : Generations α} (S T : Nat)
    (number : Reproduction.Generations.ByNumber G)
    (unlowered : ∀ j, j + 1 < T → G.loweredAt (S+j) = 0) :
    total (G.family S) (fun p => G.offspringNumber S p ^ T) ≤ G.size (S+T) := by
  apply compare_founder_powers S T Nat.le Nat.le_refl Nat.le_trans (fun ps _ _ => total_le ps)
  intro j lt p mp q mq r
  apply Nat.pow_le_pow_left _ r
  rw [← number, ← number]
  apply Nat.le_of_not_gt
  intro falls
  have positive : 0 < G.loweredAt (S+j) :=
    total_pos_of_mem (q := fun a => total (G.kids (S+j) a) fun b =>
      excess (G.amount (S+j) a) (G.amount (S+j+1) b)) mp
      (total_pos_of_mem (q := fun b => excess (G.amount (S+j) p) (G.amount (S+j+1) b))
        mq (excess_pos.mpr falls))
  rw [unlowered j lt] at positive
  exact Nat.lt_irrefl 0 positive

/-- A strict size increase forces a founder with two or more children. Its term alone
contributes at least two to the power T to the founder sum. -/
theorem two_pow_le_founder_powers {G : Generations α} (S T : Nat) (growth : G.size S < G.size (S+1)) :
    2 ^ T ≤ total (G.family S) (fun p => G.offspringNumber S p ^ T) := by
  have more : total (G.family S) (fun _ => 1) < total (G.family S) (G.offspringNumber S) := by
    change total (G.family S) (fun _ => 1) < born (G.family S) (G.kids S)
    rw [total_ones, G.born_eq S]
    exact growth
  obtain ⟨p, mp, many⟩ := exists_lt_of_total_lt more
  exact Nat.le_trans (Nat.pow_le_pow_left many T)
    (le_total_of_mem (q := fun p => G.offspringNumber S p ^ T) mp)

end Growth

/-! ## Standing and growth within what flows in -/

section OneKind

variable {X : Type} {L : Flow X X} {W : Web X X} {G : Generations X}

/-- Distinct final members standing at least `m` in `ds` account for that much final stock. -/
theorem standing_within_stock {ds : List X} {m T : Nat}
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p) :
    m * G.size T ≤ W.stock ds T := by
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_comm m _)) (Nat.le_trans
    (PacedStock.total_ge_length_mul m _ _ fun p mp => (stands p mp).2)
    (total_le_of_support distinct fun p mp _ => (stands p mp).1))

/-- At any start, if the standing required by the founders' powers exceeds opening stock
plus actual inflow, some transmission before the last birth lowers offspring number. -/
theorem lowering_of_founder_budget {ds : List X} {S T m : Nat}
    (number : Reproduction.Generations.ByNumber G)
    (balances : ∀ t, S ≤ t → t < S+T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family (S+T)))
    (stands : ∀ p, p ∈ G.family (S+T) → p ∈ ds ∧ m ≤ W.level (S+T) p)
    (over : W.stock ds S + total (steps S T) (L.inflow ds) <
      m * total (G.family S) (fun p => G.offspringNumber S p ^ T)) :
    ∃ j, j + 1 < T ∧ 0 < G.loweredAt (S+j) := by
  have within := Nat.le_trans (standing_within_stock distinct stands) (Flow.stock_within_inflow_on S T balances)
  obtain ⟨j, _, early, lowered⟩ := Reproduction.search
    (P := fun j => j + 1 < T ∧ 0 < G.loweredAt (S+j)) (fun _ => inferInstance) T (by
      intro none
      have grown := founder_powers_le_size S T number fun j lt =>
        eq_zero_of_not_pos fun pos => none j (Nat.lt_trans (Nat.lt_succ_self j) lt) ⟨lt, pos⟩
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le over (Nat.le_trans (Nat.mul_le_mul_left m grown) within)))
  exact ⟨j, early, lowered⟩

/-- With upkeep throughout a stretch, final standing and cumulative upkeep share one budget. -/
theorem standing_and_upkeep_within_inflow {ds : List X} {m d S T : Nat}
    (balances : ∀ t, S ≤ t → t < S + T → L.BalancesOn W ds t)
    (distinct : ∀ t, S ≤ t → t < S + T → Distinct (G.family t))
    (upkeep : ∀ t p, S ≤ t → t < S + T → p ∈ G.family t → p ∈ L.present t ∧ d ≤ L.residue ds t p)
    (last : Distinct (G.family (S + T)))
    (stands : ∀ p, p ∈ G.family (S + T) → p ∈ ds ∧ m ≤ W.level (S + T) p) :
    m * G.size (S + T) + d * total (steps S T) G.size ≤ W.stock ds S + total (steps S T) (L.inflow ds) :=
  Nat.le_trans (Nat.add_le_add_right (standing_within_stock last stands) _)
    (members_within_inflow balances distinct upkeep)

/-- **The stock bound with final standing summed.** One kind of relatum. Where the family
`ds` is balanced on across each step before `T`, and the members of generation `T`, none listed
twice, stand within `ds` at `m` or more: `m * size T` is at most the stock of `ds` at the start with
everything that flowed in before `T`. -/
theorem standing_within_inflow {ds : List X} {m : Nat} (T : Nat)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p) :
    m * G.size T ≤ W.stock ds 0 + total (steps 0 T) (L.inflow ds) := by
  have within := Flow.stock_within_inflow_on (L := L) (W := W) (cs := ds) 0 T
    fun t _ lt => balances t (below_of_zero_add lt)
  rw [Nat.zero_add] at within
  exact Nat.le_trans (standing_within_stock distinct stands) within

/-- **Growth without lowering within what flows in, at the first ratio.** One kind of relatum. Read by
offspring number, transmission lowering no offspring number at any `t` with `t + 1 < T`, the family
`ds` balanced on across each step before `T`, the members of generation `T` listed once and standing
within `ds` at `m` or more: `m * (size 1 ^ T * size 0) ≤ size 0 ^ T * (stock + inflow)`, the stock
of `ds` at the start and everything that flowed in before `T`. -/
theorem growth_within_inflow {ds : List X} {m : Nat}
    (number : Reproduction.Generations.ByNumber G) (T : Nat)
    (unlowered : ∀ t, t + 1 < T → G.loweredAt t = 0)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p) :
    m * (G.size 1 ^ T * G.size 0) ≤
      G.size 0 ^ T * (W.stock ds 0 + total (steps 0 T) (L.inflow ds)) :=
  calc m * (G.size 1 ^ T * G.size 0) ≤ m * (G.size 0 ^ T * G.size T) :=
        Nat.mul_le_mul_left _ (sizes_grow_ratio number T unlowered)
    _ = G.size 0 ^ T * (m * G.size T) := mul_turn _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (standing_within_inflow T balances distinct stands)

/-- **Where they meet, for an open family.** One kind of relatum, read by offspring number. Where
`ds` is balanced on across each step before `T`, the members of generation `T` are listed once and
stand within `ds` at `m` or more, and `size 0 ^ T * (stock + inflow) < m * (size 1 ^ T * size 0)`:
some step `t` with `t + 1 < T` has transmission lowering offspring number by more than selection on
it and what transmission raised together. No premise on transmission. -/
theorem open_lineage_lowered {ds : List X} {m T : Nat}
    (number : Reproduction.Generations.ByNumber G)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p)
    (beyond : G.size 0 ^ T * (W.stock ds 0 + total (steps 0 T) (L.inflow ds)) <
      m * (G.size 1 ^ T * G.size 0)) :
    ∃ t, t + 1 < T ∧ G.concordAt t + G.size t * G.raisedAt t < G.size t * G.loweredAt t :=
  have behind : G.size 0 ^ T * G.size T < G.size 1 ^ T * G.size 0 :=
    Naturals.lt_of_mul_lt_mul_left (m := m) (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_of_eq (mul_turn _ _ _))
        (Nat.mul_le_mul_left _ (standing_within_inflow T balances distinct stands))) beyond)
  match Reproduction.search (fun t => Nat.decLt (G.size 0 * G.size (t + 1)) (G.size 1 * G.size t))
      T (fun none => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le behind
        (pow_ratio_of_steps G.size T fun t lt => Nat.ge_of_not_lt (none t lt)))) with
  | ⟨T', below, slower⟩ =>
    have fell : G.size 0 * G.sum T' < G.size T' * G.sum 0 := by
      rw [Reproduction.Generations.ByNumber.sum_eq number T',
        Reproduction.Generations.ByNumber.sum_eq number 0, Nat.mul_comm (G.size T')]
      exact slower
    match Reproduction.Generations.fell_step fell with
    | ⟨t, lt, falls⟩ =>
      have lowered := (Reproduction.Generations.falls_step_iff t).mp falls
      ⟨t, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt lt) below, by
        rw [Reproduction.Generations.ByNumber.discord_none number t, Nat.add_zero] at lowered
        exact lowered⟩

/-- So, under the premises of `open_lineage_lowered`, offspring numbers are not transmitted exactly
at every step `t` with `t + 1 < T`. -/
theorem open_not_exact {ds : List X} {m T : Nat}
    (number : Reproduction.Generations.ByNumber G)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p)
    (beyond : G.size 0 ^ T * (W.stock ds 0 + total (steps 0 T) (L.inflow ds)) <
      m * (G.size 1 ^ T * G.size 0)) :
    ¬ ∀ t, t + 1 < T → Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)) :=
  fun exact => match open_lineage_lowered number balances distinct stands beyond with
    | ⟨t, lt, lowered⟩ => by
      have none : G.loweredAt t = 0 := lowered_exact (exact t lt)
      rw [none, Nat.mul_zero] at lowered
      exact Nat.not_lt_zero _ lowered

/-- **Growth without lowering within what flows in, by a whole factor.** Under the premises of
`growth_within_inflow`, with the first step multiplying the size by `k` or more:
`m * (k ^ T * size 0) ≤ stock + inflow`. -/
theorem exact_growth_within_inflow {ds : List X} {m k : Nat}
    (number : Reproduction.Generations.ByNumber G) (first : k * G.size 0 ≤ G.size 1) (T : Nat)
    (unlowered : ∀ t, t + 1 < T → G.loweredAt t = 0)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p) :
    m * (k ^ T * G.size 0) ≤ W.stock ds 0 + total (steps 0 T) (L.inflow ds) :=
  Nat.le_trans (Nat.mul_le_mul_left m (sizes_grow number first T unlowered))
    (standing_within_inflow T balances distinct stands)

/-- **Where they meet, within a bounded inflow.** Under the premises of `open_lineage_lowered`,
with the first step multiplying the size by `k` or more, at most `I` flowing into `ds` at each step
before `T`, and `stock + T * I < m * (k ^ T * size 0)`: some step `t` with `t + 1 < T` has
transmission lowering offspring number by more than selection on it and what transmission raised
together. -/
theorem open_lineage_lowered_bounded {ds : List X} {m k T I : Nat}
    (number : Reproduction.Generations.ByNumber G) (first : k * G.size 0 ≤ G.size 1)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (distinct : Distinct (G.family T))
    (stands : ∀ p, p ∈ G.family T → p ∈ ds ∧ m ≤ W.level T p)
    (fed : ∀ t, t < T → L.inflow ds t ≤ I)
    (beyond : W.stock ds 0 + T * I < m * (k ^ T * G.size 0)) :
    ∃ t, t + 1 < T ∧ G.concordAt t + G.size t * G.raisedAt t < G.size t * G.loweredAt t :=
  have seed : 0 < G.size 0 := Nat.pos_of_ne_zero fun zero => Nat.not_lt_zero _
    (Nat.lt_of_lt_of_le beyond (Nat.le_of_eq (by rw [zero, Nat.mul_zero, Nat.mul_zero])))
  open_lineage_lowered number balances distinct stands (calc
    G.size 0 ^ T * (W.stock ds 0 + total (steps 0 T) (L.inflow ds))
        ≤ G.size 0 ^ T * (W.stock ds 0 + T * I) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (total_steps_le fed) _)
    _ < G.size 0 ^ T * (m * (k ^ T * G.size 0)) :=
          Naturals.mul_lt_mul_of_pos (Nat.pow_pos (n := T) seed) beyond
    _ = m * ((k * G.size 0) ^ T * G.size 0) := by
          rw [Naturals.mul_pow_eq, mul_turn, ← mul_assoc_nat (G.size 0 ^ T),
            Nat.mul_comm (G.size 0 ^ T) (k ^ T), mul_assoc_nat (k ^ T)]
    _ ≤ m * (G.size 1 ^ T * G.size 0) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left first T)))

end OneKind

end LineageInflow

/-! ## The bridge to the closed laws (P2) -/

namespace Flow

variable {F C : Type}

/-- Across the step from `t`, every formation taking part that takes from the family `cs` gives it
less than it takes from it. -/
def TakersDissipateOn (L : Flow F C) (cs : List C) (t : Nat) : Prop :=
  ∀ f, f ∈ L.present t → 0 < total cs (L.take t f) →
    total cs (L.give t f) < total cs (L.take t f)

variable {L : Flow F C} {W : Web F C}

/-- (Near-definitional.) **Dissipation on a family is its takers' dissipation with no inflow.** For
every flow, family and step: `DissipatesOn cs t` exactly where `TakersDissipateOn cs t` and
`inflow cs t = 0`. -/
theorem dissipatesOn_iff_takers {cs : List C} {t : Nat} :
    L.DissipatesOn cs t ↔ L.TakersDissipateOn cs t ∧ L.inflow cs t = 0 :=
  ⟨fun dissipates => ⟨fun f present takes => Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq
        (congrArg (total cs (L.give t f) + ·) (sign_eq_one takes)).symm))
      (dissipates f present),
     (gainlessOn_iff_inflow (L := L)).mp dissipates.gainlessOn⟩,
   fun ⟨takers, zero⟩ f present =>
    have gainless := (gainlessOn_iff_inflow (L := L)).mpr zero
    match h : total cs (L.take t f) with
    | 0 => Nat.le_trans (gainless f present) (Nat.le_of_eq h)
    | n + 1 => Nat.lt_of_lt_of_le (takers f present
        (Eq.subst (motive := fun x => 0 < x) h.symm (Nat.succ_pos n))) (Nat.le_of_eq h)⟩

/-- **Takers dissipating, each draws one or more.** Where the takers from `cs` dissipate across the
step from `t`, the number of formations taking from `cs` is at most what is drawn from it. -/
theorem TakersDissipateOn.takers_le_drawn {cs : List C} {t : Nat}
    (dissipates : L.TakersDissipateOn cs t) : L.takers cs t ≤ L.drawnFrom cs t :=
  total_le (L.present t) fun f present =>
    show sign (total cs (L.take t f)) ≤ excess (total cs (L.take t f)) (total cs (L.give t f)) from
    match h : total cs (L.take t f) with
    | 0 => Nat.zero_le _
    | n + 1 => excess_pos.mpr (Nat.lt_of_lt_of_le (dissipates f present
        (Eq.subst (motive := fun x => 0 < x) h.symm (Nat.succ_pos n))) (Nat.le_of_eq h))

/-- **Takers within the stock and what flows in.** Balanced on a family, its takers dissipating,
across each step from `S` to `S + N - 1`: its stock at the end with the formations taking from it
over the stretch is at most its stock at the start with what flowed in. `Flow.takers_within_on` is
the case of no inflow (`takers_within_on_of_open`). -/
theorem takers_within_inflow_on {cs : List C} :
    ∀ S N, (∀ t, S ≤ t → t < S + N → L.BalancesOn W cs t) →
      (∀ t, S ≤ t → t < S + N → L.TakersDissipateOn cs t) →
      W.stock cs (S + N) + total (steps S N) (L.takers cs) ≤
        W.stock cs S + total (steps S N) (L.inflow cs) :=
  fun S N balances dissipates => Nat.le_trans
    (Nat.add_le_add_left (total_le (steps S N) fun t mt =>
      (dissipates t (between_of_mem_steps mt).1 (between_of_mem_steps mt).2).takers_le_drawn) _)
    (Nat.le_of_eq (stock_drawn_on S N balances))

/-- **The closed law as the case of no inflow.** The statement of `Flow.takers_within_on`, proved
from `takers_within_inflow_on` through `dissipatesOn_iff_takers`: a check that the open law
generalizes the closed one. -/
theorem takers_within_on_of_open {cs : List C} :
    ∀ S N, (∀ t, S ≤ t → t < S + N → L.BalancesOn W cs t) →
      (∀ t, S ≤ t → t < S + N → L.DissipatesOn cs t) →
      W.stock cs (S + N) + total (steps S N) (L.takers cs) ≤ W.stock cs S :=
  fun S N balances dissipates => Nat.le_trans
    (takers_within_inflow_on S N balances fun t from_ below =>
      (dissipatesOn_iff_takers.mp (dissipates t from_ below)).1)
    (Nat.le_of_eq ((congrArg (W.stock cs S + ·) (total_eq_zero fun t mt =>
      (dissipatesOn_iff_takers.mp
        (dissipates t (between_of_mem_steps mt).1 (between_of_mem_steps mt).2)).2)).trans
      (Nat.add_zero _)))

/-- **Taking that recurs is fed without end.** Balanced on a family and its takers dissipating from
step `T₀` on, taking from it recurring: at no step `N` does nothing flow in from `N` on. A corollary of `taking_not_recurring_from`. -/
theorem inflow_recurs_of_taking {ds : List C} {T₀ : Nat}
    (balances : ∀ t, T₀ ≤ t → L.BalancesOn W ds t)
    (dissipates : ∀ t, T₀ ≤ t → L.TakersDissipateOn ds t)
    (recurs : ∀ N, ∃ t, N ≤ t ∧ 0 < L.takers ds t) (N : Nat) :
    ¬ ∀ t, N ≤ t → L.inflow ds t = 0 :=
  fun none => taking_not_recurring_from (T := N + T₀)
    (fun t later => balances t (Nat.le_trans (Nat.le_add_left T₀ N) later))
    (fun t later => dissipatesOn_iff_takers.mpr
      ⟨dissipates t (Nat.le_trans (Nat.le_add_left T₀ N) later),
       none t (Nat.le_trans (Nat.le_add_right N T₀) later)⟩)
    recurs

/-- **A positive inflow into a family whose takers dissipate is a conveyance from beyond it.** Under
dissipation, across an enclosed step from `t` at which the takers from `ds` dissipate and something
flows into `ds`: some formation takes from a condition outside `ds` and gives to a member of it. -/
theorem fedFromBeyond_of_inflow {ds : List C} {t : Nat}
    (dissipative : L.Dissipative) (enclosed : L.Enclosed t)
    (dissipates : L.TakersDissipateOn ds t) (flows : 0 < L.inflow ds t) : L.FedFromBeyond ds t :=
  match total_pos (q := fun f => excess (total ds (L.give t f)) (total ds (L.take t f)))
      (L.present t) flows with
  | ⟨f, present, positive⟩ =>
    have more : total ds (L.take t f) < total ds (L.give t f) := excess_pos.mp positive
    match total_pos (q := L.give t f) ds (Nat.lt_of_le_of_lt (Nat.zero_le _) more) with
    | ⟨d, inside, gives⟩ =>
      match dissipative.giving_needs_uptake enclosed present gives with
      | ⟨e, takes⟩ => ⟨e, d, fun within => Nat.lt_irrefl _ (Nat.lt_trans more
          (dissipates f present (total_pos_of_mem within takes))), inside, f, present, takes, gives⟩

end Flow

namespace LineageInflow

open SelectionTerm

section Reproducing

variable {X : Type} {L : Flow X X} {W : Web X X} {G : Generations X}

/-- A step at which a lineage of descent reproduces into `ds` has a taker from `ds` or something
flowing into it. -/
theorem reproducing_le_takers_inflow {ds : List X} (descended : SelectionTerm.Flow.Descended L W G)
    (within : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → k ∈ ds) (t : Nat) :
    sign (G.size (t + 1)) ≤ L.takers ds t + sign (L.inflow ds t) :=
  match h : G.size (t + 1) with
  | 0 => Nat.zero_le _
  | n + 1 =>
    match Reproduction.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (Nat.succ_pos n)
        (Nat.le_of_eq (h.symm.trans ((G.born_eq t).symm.trans
          (Reproduction.born_flatMap (G.family t) (G.kids t)))))) with
    | ⟨k, mk⟩ => match Reproduction.mem_flatMap_cases mk with
      | ⟨p, mp, mkp⟩ =>
        have present : p ∈ L.present t := (descended t p k mp mkp).1
        have gives : 0 < total ds (L.give t p) :=
          total_pos_of_mem (q := L.give t p) (within t p k mp mkp) (descended t p k mp mkp).2.1
        match Nat.decLt 0 (total ds (L.take t p)) with
        | isTrue takes => Nat.le_trans (Nat.le_trans (sign_le_one _)
            (total_pos_of_mem (q := fun f => sign (total ds (L.take t f))) present (sign_pos takes)))
            (Nat.le_add_right _ _)
        | isFalse notTaking => Nat.le_trans (Nat.le_of_eq (sign_eq_one (Nat.succ_pos n)))
            (Nat.le_trans (Nat.le_of_eq (sign_eq_one (total_pos_of_mem
              (q := fun f => excess (total ds (L.give t f)) (total ds (L.take t f))) present
              (excess_pos.mpr (Nat.lt_of_le_of_lt (Nat.ge_of_not_lt notTaking) gives)))).symm)
              (Nat.le_add_left _ _))

/-- Reproducing steps with zero inflow cost at least one unit each. -/
theorem reproducing_unfed_within_inflow {ds : List X} (descended : SelectionTerm.Flow.Descended L W G)
    (within : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → k ∈ ds) (T : Nat)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (dissipates : ∀ t, t < T → L.TakersDissipateOn ds t) :
    W.stock ds T + total (steps 0 T) (fun t =>
      excess (sign (G.size (t + 1))) (sign (L.inflow ds t))) ≤
      W.stock ds 0 + total (steps 0 T) (L.inflow ds) := by
  have h := Becoming.Flow.takers_within_inflow_on (L := L) (W := W) (cs := ds) 0 T
    (fun t _ lt => balances t (below_of_zero_add lt))
    (fun t _ lt => dissipates t (below_of_zero_add lt))
  rw [Nat.zero_add] at h
  apply Nat.le_trans _ h
  apply Nat.add_le_add_left
  apply total_le
  intro t _
  apply excess_le_of_le_add
  rw [Nat.add_comm (sign (L.inflow ds t))]
  exact reproducing_le_takers_inflow descended within t

/-- Counting all reproducing steps adds at most one per positive-inflow step to the unfed bound. -/
theorem reproducing_within_inflow {ds : List X} (descended : SelectionTerm.Flow.Descended L W G)
    (within : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → k ∈ ds) (T : Nat)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (dissipates : ∀ t, t < T → L.TakersDissipateOn ds t) :
    W.stock ds T + total (steps 0 T) (fun t => sign (G.size (t + 1))) ≤
      W.stock ds 0 + total (steps 0 T) (fun t => L.inflow ds t + sign (L.inflow ds t)) := by
  have h := reproducing_unfed_within_inflow descended within T balances dissipates
  let fed := fun t => sign (L.inflow ds t)
  let unfed := fun t => excess (sign (G.size (t + 1))) (fed t)
  calc W.stock ds T + total (steps 0 T) (fun t => sign (G.size (t + 1)))
      ≤ W.stock ds T + total (steps 0 T) (fun t => unfed t + fed t) :=
        Nat.add_le_add_left (total_le _ fun t _ =>
          Nat.le_trans (le_add_excess _ _) (Nat.le_of_eq (Nat.add_comm _ _))) _
    _ = (W.stock ds T + total (steps 0 T) unfed) + total (steps 0 T) fed := by
        rw [total_add, Nat.add_assoc]
    _ ≤ _ := by rw [total_add, ← Nat.add_assoc]; exact Nat.add_le_add_right h _

/-- The closed reproducing bound follows by specializing the open bound to dissipation. -/
theorem reproducing_within_of_open {ds : List X} (descended : SelectionTerm.Flow.Descended L W G)
    (within : ∀ t p k, p ∈ G.family t → k ∈ G.kids t p → k ∈ ds) (T : Nat)
    (balances : ∀ t, t < T → L.BalancesOn W ds t)
    (dissipates : ∀ t, t < T → L.DissipatesOn ds t) :
    W.stock ds T + total (steps 0 T) (fun t => sign (G.size (t + 1))) ≤ W.stock ds 0 := by
  have h := reproducing_within_inflow descended within T balances
    fun t lt => (Becoming.Flow.dissipatesOn_iff_takers.mp (dissipates t lt)).1
  have z : total (steps 0 T) (fun t => L.inflow ds t + sign (L.inflow ds t)) = 0 := by
    apply total_eq_zero
    intro t mt
    rw [(Becoming.Flow.dissipatesOn_iff_takers.mp
      (dissipates t (below_of_zero_add (between_of_mem_steps mt).2))).2]
    rfl
  rw [z, Nat.add_zero] at h
  exact h

end Reproducing

/-! ## The join to `SelectionHorizon` (P2) -/

section Join

variable {X : Type} {L : Flow X X} {W : Web X X} {G : Generations X}

open SelectionHorizon

/-- Exact transmission of offspring number keeps any founder floor on an inherited kind. -/
theorem offspring_floor_kept (number : Reproduction.Generations.ByNumber G) {S b : Nat}
    {kind : X → Bool}
    (inherited : ∀ i p, p ∈ G.family (S + i) → ∀ q, q ∈ G.kids (S + i) p → kind q = kind p)
    (founders : ∀ p, p ∈ drawersAt G kind S → b ≤ G.offspringNumber S p) :
    ∀ i, (∀ j, j < i → Exact (G.family (S + j)) (G.kids (S + j)) (G.amount (S + j))
        (G.amount (S + j + 1))) →
      ∀ p, p ∈ drawersAt G kind (S + i) → b ≤ G.offspringNumber (S + i) p
  | 0, _ => founders
  | i + 1, exact => fun p mp => by
    obtain ⟨listed, drawer⟩ := ListTests.mem_filter_iff.mp mp
    obtain ⟨q, mq, mpq⟩ := Reproduction.mem_flatMap_cases
      (show p ∈ (G.family (S + i)).flatMap (G.kids (S + i)) from listed)
    have parent := ListTests.mem_filter_iff.mpr ⟨mq, (inherited i q mq p mpq).symm.trans drawer⟩
    exact Nat.le_trans (offspring_floor_kept number inherited founders i
      (fun j lt => exact j (Nat.lt_succ_of_lt lt)) q parent)
      (Nat.le_of_eq ((number (S + i) q).symm.trans
        ((exact i (Nat.lt_succ_self i) q mq p mpq).symm.trans (number (S + i + 1) p))))

/-- The floor two for the constant kind. -/
theorem two_kept (number : Reproduction.Generations.ByNumber G) {S : Nat}
    (founders : ∀ p, p ∈ G.family S → 2 ≤ G.offspringNumber S p) (i : Nat)
    (exact : ∀ j, j < i → Exact (G.family (S + j)) (G.kids (S + j)) (G.amount (S + j))
        (G.amount (S + j + 1))) :
    ∀ p, p ∈ G.family (S + i) → 2 ≤ G.offspringNumber (S + i) p :=
  fun p mp => offspring_floor_kept (kind := fun _ => true) number (fun _ _ _ _ _ => rfl)
    (fun q mq => founders q (ListTests.mem_filter_iff.mp mq).1) i exact p
    (ListTests.mem_filter_iff.mpr ⟨mp, rfl⟩)

/-- Under descent, global balance, active giving, dependence of all active formations and
gated giving, nonempty drawing founders with at least two children each produce a drawing course
if their kind is inherited, offspring numbers are transmitted exactly while the gate is met, and the specified
drawers are distinct and draw at least `d` against renewal at most `R` there. -/
theorem drawingCourse_of_exact_kind {kind : X → Bool} {c : X} {S m d R : Nat}
    (number : Reproduction.Generations.ByNumber G)
    (descended : SelectionTerm.Flow.Descended L W G)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (seed : 0 < (drawersAt G kind S).length) (positive : 0 < d)
    (inherited : ∀ i p, p ∈ G.family (S + i) → ∀ q, q ∈ G.kids (S + i) p → kind q = kind p)
    (founders : ∀ p, p ∈ drawersAt G kind S → 2 ≤ G.offspringNumber S p)
    (exact : ∀ i, m ≤ W.level (S + i) c → Exact (G.family (S + i))
      (G.kids (S + i)) (G.amount (S + i)) (G.amount (S + i + 1)))
    (distinct : ∀ i, m ≤ W.level (S + i) c → Distinct (drawersAt G kind (S + i)))
    (draws : ∀ i, m ≤ W.level (S + i) c → ∀ p, p ∈ drawersAt G kind (S + i) → d ≤ L.take (S + i) p c)
    (renewed : ∀ i, m ≤ W.level (S + i) c → L.given (S + i) c ≤ R) :
    DrawingCourse L W G kind c S m d R where
  descended := descended
  seed := seed
  positive := positive
  inherited := inherited
  distinct := distinct
  parents := fun i met p mp =>
    ⟨offspring_floor_kept number inherited founders i (fun j lt => exact j (met_before balances acting
        dependent gated (Nat.add_le_add_left (Nat.le_of_lt lt) S) met)) p mp, draws i met p mp⟩
  renewed := renewed

/-- **An exact lineage drawing on a gated source is a drawing course.** One kind of relatum, read by
offspring number. Under global balance, only active formations giving, activity needing support,
every giver to `c` requiring it at `m` or more; generation `S` nonempty with every member leaving
two or more; across each step `S + i` at which `c` meets `m`, transmission exact, no member listed
twice, each member taking at least `d > 0` from `c`, and `c` given at most `R`: the generations are
a `SelectionHorizon.DrawingCourse` of the constant kind, every member a drawer. -/
theorem drawingCourse_of_exact {c : X} {S m d R : Nat}
    (number : Reproduction.Generations.ByNumber G)
    (descended : SelectionTerm.Flow.Descended L W G)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (seed : 0 < G.size S) (positive : 0 < d)
    (founders : ∀ p, p ∈ G.family S → 2 ≤ G.offspringNumber S p)
    (exact : ∀ i, m ≤ W.level (S + i) c → Exact (G.family (S + i))
      (G.kids (S + i)) (G.amount (S + i)) (G.amount (S + i + 1)))
    (distinct : ∀ i, m ≤ W.level (S + i) c → Distinct (G.family (S + i)))
    (draws : ∀ i, m ≤ W.level (S + i) c → ∀ p, p ∈ G.family (S + i) → d ≤ L.take (S + i) p c)
    (renewed : ∀ i, m ≤ W.level (S + i) c → L.given (S + i) c ≤ R) :
    SelectionHorizon.DrawingCourse L W G (fun _ => true) c S m d R := by
  apply drawingCourse_of_exact_kind number descended balances acting dependent gated _ positive
    (fun _ _ _ _ _ => rfl) _ exact _ _ renewed
  · change 0 < ((G.family S).filter (fun _ => true)).length
    rw [ListTests.filter_of_all (p := fun _ => true) (fun _ _ => rfl)]; exact seed
  · exact fun p mp => founders p (ListTests.mem_filter_iff.mp mp).1
  · intro i met
    unfold drawersAt
    rw [ListTests.filter_of_all (p := fun _ => true) (fun _ _ => rfl)]
    exact distinct i met
  · exact fun i met p mp => draws i met p (ListTests.mem_filter_iff.mp mp).1

/-- **An offspring number of two or more is not transmitted exactly at every step at which the
source meets its gate.** Under the premises of `drawingCourse_of_exact` without `exact`, where
every member of every generation from `S` on requires `c` at `m` or more: transmission is not exact
at every step `S + i` at which `c` meets `m`. A call of `DrawingCourse.first_crossing`. -/
theorem exact_number_not_kept_while_met {c : X} {S m d R : Nat}
    (number : Reproduction.Generations.ByNumber G)
    (descended : SelectionTerm.Flow.Descended L W G)
    (balances : L.Balances W) (acting : L.Acting W) (dependent : W.Dependent)
    (gated : ∀ t f, f ∈ L.present t → 0 < L.give t f c → W.requires t f c ∧ m ≤ W.need t f c)
    (seed : 0 < G.size S) (positive : 0 < d)
    (founders : ∀ p, p ∈ G.family S → 2 ≤ G.offspringNumber S p)
    (distinct : ∀ i, m ≤ W.level (S + i) c → Distinct (G.family (S + i)))
    (draws : ∀ i, m ≤ W.level (S + i) c → ∀ p, p ∈ G.family (S + i) → d ≤ L.take (S + i) p c)
    (renewed : ∀ i, m ≤ W.level (S + i) c → L.given (S + i) c ≤ R)
    (needs : ∀ i p, p ∈ G.family (S + i) → W.requires (S + i) p c ∧ m ≤ W.need (S + i) p c) :
    ¬ ∀ i, m ≤ W.level (S + i) c → Exact (G.family (S + i))
      (G.kids (S + i)) (G.amount (S + i)) (G.amount (S + i + 1)) := by
  intro exact
  have course := drawingCourse_of_exact number descended balances acting dependent gated seed
    positive founders exact distinct draws renewed
  obtain ⟨_, before, counts, after⟩ :=
    course.first_crossing (loss := 1) balances acting dependent gated (Nat.succ_pos 0)
  have many := counts _ (Nat.le_refl _)
  obtain ⟨p, mp⟩ := Reproduction.exists_mem_of_length_pos
    (Nat.lt_of_lt_of_le (Nat.mul_pos course.seed (Nat.pow_pos (Nat.succ_pos 1))) many)
  have listed := (ListTests.mem_filter_iff.mp mp).1
  obtain ⟨k, mk⟩ := Reproduction.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (Nat.succ_pos 1)
    (two_kept number founders _ (fun j lt => exact j (before j lt)) p listed))
  have descends := descended _ p k listed mk
  have met := Nat.le_trans (needs _ p listed).2
    (dependent _ p (acting _ p k descends.1 descends.2.1) c (needs _ p listed).1)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (after 0) met)

end Join

/-! ## The horizon, crudely (P2) -/

section Horizon

/-- Two to the `2 (S + I) + 4` exceeds `S + (2 (S + I) + 4) I`, for every `S` and `I`. -/
theorem past_linear (S I : Nat) : S + (2 * (S + I) + 4) * I < 2 ^ (2 * (S + I) + 4) :=
  have twice := Naturals.two_mul (S + I)
  have halves : 2 * (S + I) + 4 = 2 * (S + I + 2) := (Nat.left_distrib 2 (S + I) 2).symm
  have whole : S + I + 2 + (S + I + 2) = 2 * (S + I) + 4 :=
    (Nat.add_add_add_comm (S + I) 2 (S + I) 2).trans (congrArg (· + 4) twice.symm)
  have low : S + I + 1 < 2 ^ (S + I + 2) :=
    Nat.lt_trans (Nat.lt_succ_self _) (Naturals.lt_two_pow (S + I + 2))
  have height : 2 * (S + I) + 4 ≤ 2 ^ (S + I + 2) :=
    Nat.le_trans (Nat.le_of_eq halves) (Nat.le_trans
      (Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt (Naturals.lt_two_pow (S + I + 1))))
      (Nat.le_of_eq (Nat.mul_comm 2 _)))
  calc S + (2 * (S + I) + 4) * I
      ≤ (2 * (S + I) + 4) + (2 * (S + I) + 4) * (S + I) :=
        Nat.add_le_add
          (Nat.le_trans (Nat.le_add_right S I) (Nat.le_trans
            (Nat.le_trans (Nat.le_add_right (S + I) (S + I)) (Nat.le_of_eq twice.symm))
            (Nat.le_add_right _ 4)))
          (Nat.mul_le_mul_left _ (Nat.le_add_left I S))
    _ = (2 * (S + I) + 4) * (S + I + 1) :=
        (Nat.add_comm _ _).trans (Nat.mul_succ _ _).symm
    _ < (2 * (S + I) + 4) * 2 ^ (S + I + 2) :=
        Naturals.mul_lt_mul_of_pos (Nat.succ_pos _) low
    _ ≤ 2 ^ (S + I + 2) * 2 ^ (S + I + 2) := Nat.mul_le_mul_right _ height
    _ = 2 ^ (2 * (S + I) + 4) :=
        (Naturals.pow_add 2 (S + I + 2) (S + I + 2)).symm.trans (congrArg (2 ^ ·) whole)

variable {X : Type} {L : Flow X X} {W : Web X X} {G : Generations X}

/-- At any start, any strict initial size increase forces positive lowering before the
deadline H = 2 * (opening stock + inflow cap) + 4 if all final members stand at a positive
floor in the balanced family and are listed once. -/
theorem growth_forces_lowering_within {ds : List X} {S m I : Nat}
    (number : Reproduction.Generations.ByNumber G) (growth : G.size S < G.size (S+1))
    (positive : 0 < m) :
    let H := 2 * (W.stock ds S + I) + 4
    (∀ t, S ≤ t → t < S + H → L.BalancesOn W ds t) →
    Distinct (G.family (S+H)) →
    (∀ p, p ∈ G.family (S+H) → p ∈ ds ∧ m ≤ W.level (S+H) p) →
    (∀ t, S ≤ t → t < S + H → L.inflow ds t ≤ I) →
    ∃ j, j + 1 < H ∧ 0 < G.loweredAt (S+j) := by
  intro H balances distinct stands fed
  apply lowering_of_founder_budget number balances distinct stands
  calc W.stock ds S + total (steps S H) (L.inflow ds)
      ≤ W.stock ds S + H * I := Nat.add_le_add_left (Regulation.total_steps_le fed) _
    _ < 2 ^ H := past_linear _ _
    _ ≤ m * total (G.family S) (fun p => G.offspringNumber S p ^ H) :=
        Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
          (Nat.mul_le_mul positive (two_pow_le_founder_powers S H growth))

/-- **A doubling lineage does not transmit its offspring number exactly through `2 (S + I) + 4`
steps.** One kind of relatum, read by offspring number, the first step at least doubling a nonempty
first generation, `m > 0`; `ds` balanced on across each of the `H = 2 (S + I) + 4` steps, `S` its
starting stock, at most `I` flowing into it at each; the members of generation `H` listed once and
standing within `ds` at `m` or more: transmission is not exact at every step `t` with
`t + 1 < H`. Crude: linear in `S` and `I`. -/
theorem doubling_not_exact_within {ds : List X} {m I : Nat}
    (number : Reproduction.Generations.ByNumber G) (first : 2 * G.size 0 ≤ G.size 1)
    (seed : 0 < G.size 0) (positive : 0 < m)
    (balances : ∀ t, t < 2 * (W.stock ds 0 + I) + 4 → L.BalancesOn W ds t)
    (distinct : Distinct (G.family (2 * (W.stock ds 0 + I) + 4)))
    (stands : ∀ p, p ∈ G.family (2 * (W.stock ds 0 + I) + 4) →
      p ∈ ds ∧ m ≤ W.level (2 * (W.stock ds 0 + I) + 4) p)
    (fed : ∀ t, t < 2 * (W.stock ds 0 + I) + 4 → L.inflow ds t ≤ I) :
    ¬ ∀ t, t + 1 < 2 * (W.stock ds 0 + I) + 4 →
      Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)) := by
  intro exact
  have growth : G.size 0 < G.size 1 := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right seed) (Nat.le_of_eq (Naturals.two_mul _).symm)) first
  have obstruction := growth_forces_lowering_within (L := L) (W := W) (ds := ds) (I := I) number growth positive
  dsimp only at obstruction
  rw [Nat.zero_add] at obstruction
  obtain ⟨j, early, pos⟩ := obstruction (fun t _ => balances t) distinct stands (fun t _ => fed t)
  rw [Nat.zero_add, show G.loweredAt j = 0 from lowered_exact (exact j early)] at pos
  exact Nat.lt_irrefl 0 pos

end Horizon

end LineageInflow

end Becoming
