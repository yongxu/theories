import Becoming.ConditionalWeights
import Becoming.Flow

/-!
# Pooled shares: a comparison held in every stratum, kept or turned in the pool

A share (`ConditionalWeights.Share`) is a part of a whole, two naturals compared by
cross-multiplication. Pooling shares across strata adds the parts and adds the wholes (`pool`,
`poolAll`: the mediant, never divided); weighting a stratum `k` times scales its part and its whole
(`scale`); `Below` is the strict order. This module states when a comparison made stratum by
stratum survives the pool, and when a weighting of the strata turns it.

* **A sharp obstruction: only cross-stratum dominance survives every positive weighting.** Where one
  share lies strictly below another, weighting that pair by any weight at least `heavyWeight`
  decides the pooled comparison whatever else is pooled beside it
  (`heavy_weight_at_least_decides`, with the threshold written out in naturals;
  `heavy_weight_decides` is its case at the threshold and `heavy_pair_decides` its existence form).
  No premise on the shares. So over any listed strata (a stratum listed twice counts twice), one
  arm's pool is at most the other's under every positive weighting of each arm's strata exactly
  where every stratum of the one arm lies at most every stratum of the other
  (`kept_every_positive_weighting_list_iff`); two strata with the four cells weighted freely is its
  case (`kept_every_positive_weighting_iff`). A positive weight on every stratum of both arms does
  not prevent a reversal: overlap of the strata's ranges permits one. One-sided: an arm that sets
  its own positive mix of its listed contexts ends strictly above a fixed share exactly where one of
  its contexts lies strictly above that share (`own_mix_beats_list_iff`; two contexts,
  `own_mix_beats_iff`; one context beside any other share, `own_mix_above`).
* **A constructive principle: compare at common weights.** Where each stratum's whole is to its
  arm's whole in the one arm as in the other (alike weights), and the lower arm's shares are
  grounded (a zero whole has a zero part), the stratum-by-stratum comparison passes to the pool
  (`poolAll_le_of_alike`). On records, with two strata and two arms of one weighting, alike weights
  is one equation of the strata's shares in the two arms (`pooled_le_of_alike_record`, through
  `share_split` and `poolAll_le_of_alike`), and that equation cannot be dropped
  (`Witness.alike_needed`). Under a product weighting whose arm is read on one coordinate and whose
  stratum on the other, the equation holds by `ConditionalWeights.restrict_independent`, so the
  stratum-by-stratum comparison passes to the pool with no further premise
  (`pooled_le_of_independent_arm`). That an actual assignment, randomized or not, yields such a
  product weighting is a recognition (see the correspondence below).
* **The law of total weight, read for shares** (near-definitional identity). An event's share under
  a weighting is the pool of its shares under the weighting restricted to a record and to the
  record's complement (`share_split`, from `ConditionalWeights.mass_split` and `mass_restrict`).
  This is the one seat where pooling meets conditioning.
* **Pooling stays within its parts** (infrastructure, no premise). A share at most two shares is at
  most their pool, and a pool of shares each at most a share is at most it (`le_pool`, `pool_le`,
  `le_poolAll`, `poolAll_le`, with `le_pool_iff` and `pool_le_iff`). So where every stratum of one
  arm lies at most every stratum of the other, the pooled comparison holds under every weighting of
  the strata, the two arms weighted separately (`poolAll_le_of_cross`,
  `kept_under_every_weighting`).
* **Witnesses.** The strict reversal, each stratum of each arm with a positive whole: `0/1 < 1/5`
  and `4/5 < 1/1` stratum by stratum, `2/6 < 4/6` the other way when pooled (`Witness.reversal`, by
  evaluation); the same as conditional shares of a weighting of eight listed cells, with the pooled
  conjunct written through `share_split` over evaluated stratum shares
  (`Witness.reversal_on_records`), which refutes `pooled_le_of_alike_record` without its alike
  premise (`Witness.alike_needed`); and the same stratum rates under alike weights, where the pool
  keeps the strata's verdict (`Witness.alike_keeps`, by evaluation), so the weights alone turned it.
  Grounding is representation hygiene, not the content: the statement of `poolAll_le_of_alike`
  without it fails at `⟨1, 0⟩` (`Witness.grounded_needed`; compare
  `ConditionalWeights.Witness.positive_part_zero_whole`).

**Siblings, cited and not cases.** `ClosedCapture.Drawn.pool` is the two-stratum weighted mediant on
`RuleCapture.CarrierCounts`, whose order needs a positive other; `Drawn.pool_favours` states on that
carrier what `le_poolAll` states at the share `⟨1, 1⟩`, and is not a case of it by proof term.
`Weighting.widens_iff_every_positive` and `Weighting.mixed_either_way` (`Becoming.Weightings`) are
the additive analogue of `kept_every_positive_weighting_list_iff`, whose positivity premise is the
condition of `Weighting.Positive`: unanimity across positive weightings is dominance there too.
`Becoming.PooledSelection` joins the share form to Price's division of selection by proof term
(`SelectionTerm.covariation`, `SelectionLevels.rises_iff_sized`, and `poolAll_le_of_alike` for
groups alike in carrier share); the covariance-form collapsibility
`SelectionLevels.rises_iff_within_of_alike` is pointed to there, not called. Read under Firewall 2
(a reading; no theorem here calls the kernel): a stratum-by-stratum verdict does not read the
weights, so by `Kernel.Modal.ParamIndep.entails_iff_universal_at_dep` it would entail the pooled
verdict exactly where the pooled verdict holds under every weighting: over positive weightings that
is the left side of `kept_every_positive_weighting_list_iff`, equivalent by it to cross-stratum
dominance. That kernel step is near-definitional, and the weights here are an empirical mix of
strata, not a value.

**Correspondence (a reading).** Read a share as a rate and a stratum as a context: a comparison that
holds in every context can turn when the contexts are pooled with unequal weights (Yule 1903,
Simpson 1951; Blyth 1972 on the sure-thing principle), and pooling keeps it under common weights
(collapsibility: Bishop, Fienberg and Holland 1975, Whittemore 1978), which randomized assignment
supplies (Fisher 1935). Whose result the cross-dominance iff is, is not checked. Read for alignment:
a judge pooling over contexts reads the mixture, so a policy that shifts its own mix of contexts can
come out ahead while lower in every context, and beats a fixed rival exactly where one of its
contexts lies above the rival (`own_mix_beats_list_iff`). Applying `poolAll_le_of_alike` or
`pooled_le_of_independent_arm` to an actual evaluation is a recognition: that the arms' mixes are
alike, or that assignment is independent of the stratum, has to be measured. What counts against
such a reading is fixed beforehand: a measured case with alike mixes, every stratum favouring one
arm and the pool favouring the other, refutes the counts or the alikeness, not the theorem.

What is not shown: whether the stratified or the pooled comparison is the right one. That turns on
whether the stratifier is a confounder or a mediator, and no causal graph is on this substrate.
Weights are naturals; no real weight, limit or division is taken.
-/

namespace Becoming

namespace PooledShares

open ConditionalWeights

universe u

/-! ## Pooling -/

/-- **Two shares pooled**: the parts added and the wholes added (the mediant, never divided). -/
def pool (a b : Share) : Share := ⟨a.part + b.part, a.whole + b.whole⟩

/-- **A list of shares pooled**; nothing pooled is `⟨0, 0⟩`. -/
def poolAll : List Share → Share
  | [] => ⟨0, 0⟩
  | s :: ss => pool s (poolAll ss)

/-- **A share weighted `k` times**: its part and its whole each times `k`. As a ratio it is the
share; in a pool it counts `k` times. -/
def scale (k : Nat) (s : Share) : Share := ⟨k * s.part, k * s.whole⟩

/-- **`a` lies strictly below `b`** as a ratio, by cross-multiplication. -/
def Below (a b : Share) : Prop := a.part * b.whole < b.part * a.whole

/-- What lies strictly below a share is not at least it. -/
theorem not_le_of_below {a b : Share} (below : Below b a) : ¬ a.le b :=
  fun le => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le below le)

/-- A check by evaluation that one share is at most another. -/
theorem le_of_ble {a b : Share} (check : Nat.ble (a.part * b.whole) (b.part * a.whole) = true) :
    a.le b :=
  Nat.le_of_ble_eq_true check

/-- A check by evaluation that one share lies strictly below another. -/
theorem below_of_ble {a b : Share}
    (check : Nat.ble (a.part * b.whole + 1) (b.part * a.whole) = true) : Below a b :=
  Nat.le_of_ble_eq_true check

/-- Pooling in either order gives one share. -/
theorem pool_comm (a b : Share) : pool a b = pool b a :=
  show Share.mk (a.part + b.part) (a.whole + b.whole) =
      Share.mk (b.part + a.part) (b.whole + a.whole) from
  congr (congrArg Share.mk (Nat.add_comm a.part b.part)) (Nat.add_comm a.whole b.whole)

/-- A pool of a mapped list has the total of the parts as its part and the total of the wholes as
its whole. -/
theorem poolAll_map {K : Type} (f : K → Share) :
    ∀ σ : List K,
      poolAll (σ.map f) = ⟨total σ fun k => (f k).part, total σ fun k => (f k).whole⟩
  | [] => rfl
  | k :: σ => congrArg (pool (f k)) (poolAll_map f σ)

/-! ## The law of total weight, for shares -/

/-- **An event's share is the pool of its shares given a record and given its complement**
(near-definitional: the law of total weight, `ConditionalWeights.mass_split`, read for the part and
for the whole, with `mass_restrict`). No premise. -/
theorem share_split {Ω : Type u} (l : List Ω) (w : Ω → Nat) (r e : Ω → Bool) :
    share l w e = pool (share l (restrict r w) e) (share l (restrict (fun x => !r x) w) e) :=
  congr (congrArg Share.mk ((mass_split r w e l).trans
      (Naturals.add_congr (mass_restrict r w e l).symm (mass_restrict (fun x => !r x) w e l).symm)))
    ((mass_split r w (fun _ => true) l).trans
      (Naturals.add_congr (mass_restrict r w (fun _ => true) l).symm
        (mass_restrict (fun x => !r x) w (fun _ => true) l).symm))

/-! ## Pooling stays within its parts -/

/-- A share at most two shares is at most their pool. No premise. -/
theorem le_pool {ρ a b : Share} (ha : ρ.le a) (hb : ρ.le b) : ρ.le (pool a b) :=
  show ρ.part * (a.whole + b.whole) ≤ (a.part + b.part) * ρ.whole from
  Nat.le_trans (Nat.le_of_eq (Nat.left_distrib _ _ _))
    (Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (add_mul_split _ _ _).symm))

/-- Two shares each at most a share pool to at most it. No premise. -/
theorem pool_le {ρ a b : Share} (ha : a.le ρ) (hb : b.le ρ) : (pool a b).le ρ :=
  show (a.part + b.part) * ρ.whole ≤ ρ.part * (a.whole + b.whole) from
  Nat.le_trans (Nat.le_of_eq (add_mul_split _ _ _))
    (Nat.le_trans (Nat.add_le_add ha hb) (Nat.le_of_eq (Nat.left_distrib _ _ _).symm))

/-- **A share is at most its pool with another exactly where it is at most the other.** -/
theorem le_pool_iff (a b : Share) : a.le (pool a b) ↔ a.le b :=
  have l : a.part * (a.whole + b.whole) = a.part * a.whole + a.part * b.whole :=
    Nat.left_distrib _ _ _
  have r : (a.part + b.part) * a.whole = a.part * a.whole + b.part * a.whole :=
    add_mul_split _ _ _
  ⟨fun h => Naturals.le_of_add_le_add_left
      (Nat.le_trans (Nat.le_of_eq l.symm)
        (Nat.le_trans (h : a.part * (a.whole + b.whole) ≤ (a.part + b.part) * a.whole)
          (Nat.le_of_eq r))),
    fun h => Nat.le_trans (Nat.le_of_eq l)
      (Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq r.symm))⟩

/-- **A pool is at most its second share exactly where the first is at most it.** -/
theorem pool_le_iff (a b : Share) : (pool a b).le b ↔ a.le b :=
  have l : (a.part + b.part) * b.whole = a.part * b.whole + b.part * b.whole :=
    add_mul_split _ _ _
  have r : b.part * (a.whole + b.whole) = b.part * a.whole + b.part * b.whole :=
    Nat.left_distrib _ _ _
  ⟨fun h => le_of_add_le_add_right (b.part * b.whole)
      (Nat.le_trans (Nat.le_of_eq l.symm)
        (Nat.le_trans (h : (a.part + b.part) * b.whole ≤ b.part * (a.whole + b.whole))
          (Nat.le_of_eq r))),
    fun h => Nat.le_trans (Nat.le_of_eq l)
      (Nat.le_trans (Nat.add_le_add_right h _) (Nat.le_of_eq r.symm))⟩

/-- **A share at most every share of a list is at most their pool.** No premise. -/
theorem le_poolAll {ρ : Share} :
    ∀ {ss : List Share}, (∀ s, s ∈ ss → ρ.le s) → ρ.le (poolAll ss)
  | [], _ => Nat.zero_le (0 * ρ.whole)
  | s :: _, all => le_pool (all s (.head _)) (le_poolAll fun x mem => all x (.tail s mem))

/-- **Shares each at most a share pool to at most it.** No premise. -/
theorem poolAll_le {ρ : Share} :
    ∀ {ss : List Share}, (∀ s, s ∈ ss → s.le ρ) → (poolAll ss).le ρ
  | [], _ => Nat.le_of_eq (Nat.zero_mul ρ.whole)
  | s :: _, all => pool_le (all s (.head _)) (poolAll_le fun x mem => all x (.tail s mem))

/-- **Where every share of one list is at most every share of another, the first pool is at most
the second.** No premise. -/
theorem poolAll_le_of_cross {cs ts : List Share}
    (cross : ∀ c, c ∈ cs → ∀ t, t ∈ ts → c.le t) : (poolAll cs).le (poolAll ts) :=
  le_poolAll fun t mt => poolAll_le fun c mc => cross c mc t mt

/-- Weighting two shares keeps their order, whatever the two weights. -/
theorem scale_le_scale {a b : Share} (j k : Nat) (le : a.le b) : (scale j a).le (scale k b) :=
  show j * a.part * (k * b.whole) ≤ k * b.part * (j * a.whole) from
  calc j * a.part * (k * b.whole) = j * k * (a.part * b.whole) := Naturals.mul_mul_mul_comm _ _ _ _
    _ ≤ j * k * (b.part * a.whole) := Nat.mul_le_mul_left _ le
    _ = k * j * (b.part * a.whole) := congrArg (· * (b.part * a.whole)) (Nat.mul_comm j k)
    _ = k * b.part * (j * a.whole) := (Naturals.mul_mul_mul_comm _ _ _ _).symm

/-- A share weighted is still at most what the share is at most. -/
theorem scale_le {a b : Share} (k : Nat) (le : a.le b) : (scale k a).le b :=
  show k * a.part * b.whole ≤ b.part * (k * a.whole) from
  calc k * a.part * b.whole = k * (a.part * b.whole) := mul_assoc_nat _ _ _
    _ ≤ k * (b.part * a.whole) := Nat.mul_le_mul_left _ le
    _ = b.part * (k * a.whole) := mul_turn _ _ _

/-- **Kept under every weighting.** Where every stratum's share in the one arm is at most every
stratum's share in the other, the one arm's pool is at most the other's under every weighting of
the strata, the two arms weighted separately and any weight allowed. The weight-free half of
collapsibility. -/
theorem kept_under_every_weighting {K : Type} (σ : List K) (c t : K → Share)
    (cross : ∀ i, i ∈ σ → ∀ j, j ∈ σ → (c i).le (t j)) (wc wt : K → Nat) :
    (poolAll (σ.map fun k => scale (wc k) (c k))).le
      (poolAll (σ.map fun k => scale (wt k) (t k))) :=
  poolAll_le_of_cross fun _ mc t' mt =>
    match preimage_of_mem_map mc, preimage_of_mem_map mt with
    | ⟨i, mi, ei⟩, ⟨j, mj, ej⟩ =>
      Eq.subst (motive := fun s => s.le t') ei
        (Eq.subst (motive := fun s => Share.le (scale (wc i) (c i)) s) ej
          (scale_le_scale (wc i) (wt j) (cross i mi j mj)))

/-! ## A heavy pair decides the pool -/

/-- The pooled product, expanded. -/
theorem expand (k p v x y : Nat) :
    (k * p + v) * (k * x + y) = k * k * (p * x) + (k * (p * y + v * x) + v * y) := by
  rw [add_mul_split (k * p) v (k * x + y), Nat.left_distrib (k * p) (k * x) y,
    Nat.left_distrib v (k * x) y, Naturals.mul_mul_mul_comm k p k x, mul_assoc_nat k p y,
    mul_turn v k x, Nat.left_distrib k (p * y) (v * x),
    Nat.add_assoc (k * k * (p * x)) (k * (p * y)),
    Nat.add_assoc (k * (p * y)) (k * (v * x)) (v * y)]

/-- **A weight at least one more than two numbers together exceeds, squared, its product with the
first and the second added.** -/
theorem big_enough (A B : Nat) {k : Nat} (le : A + B + 1 ≤ k) : k * A + B < k * k :=
  have kpos : 0 < k := Nat.lt_of_lt_of_le (Nat.succ_pos _) le
  have bB : B ≤ k * B :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm) (Nat.mul_le_mul_right B kpos)
  calc k * A + B < k * A + (k * B + k) :=
        Nat.add_lt_add_left (Nat.lt_of_le_of_lt bB (Nat.add_lt_add_left kpos (k * B))) _
    _ = k * (A + B) + k := by
        rw [Nat.left_distrib k A B, Nat.add_assoc (k * A) (k * B) k]
    _ = k * (A + B + 1) := (Nat.mul_succ _ _).symm
    _ ≤ k * k := Nat.mul_le_mul_left k le

/-- A weight `k` whose square exceeds what the cross terms add up to, put on a strictly ordered
pair, decides the pooled comparison. -/
theorem below_of_heavy {u x : Share} (v y : Share) (k : Nat) (below : Below u x)
    (small : k * (u.part * y.whole + v.part * x.whole) + v.part * y.whole < k * k) :
    Below (pool (scale k u) v) (pool (scale k x) y) :=
  show (k * u.part + v.part) * (k * x.whole + y.whole) <
      (k * x.part + y.part) * (k * u.whole + v.whole) from
  calc (k * u.part + v.part) * (k * x.whole + y.whole)
      = k * k * (u.part * x.whole) +
          (k * (u.part * y.whole + v.part * x.whole) + v.part * y.whole) := expand _ _ _ _ _
    _ < k * k * (u.part * x.whole) + k * k := Nat.add_lt_add_left small _
    _ = k * k * (u.part * x.whole + 1) := (Nat.mul_succ _ _).symm
    _ ≤ k * k * (x.part * u.whole) := Nat.mul_le_mul_left _ below
    _ = k * x.part * (k * u.whole) := (Naturals.mul_mul_mul_comm _ _ _ _).symm
    _ ≤ (k * x.part + y.part) * (k * u.whole + v.whole) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- **The threshold weight for a strictly ordered pair** `u`, `x` pooled beside `v` and `y`:
`u.part·y.whole + v.part·x.whole + v.part·y.whole + 1`. -/
def heavyWeight (u x v y : Share) : Nat :=
  u.part * y.whole + v.part * x.whole + v.part * y.whole + 1

/-- **Any weight at least the threshold decides the pooled comparison.** Where `u` lies strictly
below `x`, weighting both by any `k ≥ heavyWeight u x v y` and pooling them beside any `v` and `y`
leaves the pool of `u` strictly below the pool of `x`. No premise on the shares. -/
theorem heavy_weight_at_least_decides {u x : Share} (v y : Share) {k : Nat}
    (heavy : heavyWeight u x v y ≤ k) (below : Below u x) :
    Below (pool (scale k u) v) (pool (scale k x) y) :=
  below_of_heavy v y k below
    (big_enough (u.part * y.whole + v.part * x.whole) (v.part * y.whole) heavy)

/-- **The heavy weight decides the pooled comparison**: `heavy_weight_at_least_decides` at the
threshold itself. No premise on the shares. -/
theorem heavy_weight_decides {u x : Share} (v y : Share) (below : Below u x) :
    Below (pool (scale (heavyWeight u x v y) u) v) (pool (scale (heavyWeight u x v y) x) y) :=
  heavy_weight_at_least_decides v y (Nat.le_refl _) below

/-- **A heavy enough weight on one strictly ordered pair decides the pooled comparison**: the
existence form of `heavy_weight_decides`, whose weight is `heavyWeight u x v y`. No premise on the
shares. -/
theorem heavy_pair_decides {u x : Share} (v y : Share) (below : Below u x) :
    ∃ k, 0 < k ∧ Below (pool (scale k u) v) (pool (scale k x) y) :=
  ⟨heavyWeight u x v y, Nat.succ_pos _, heavy_weight_decides v y below⟩

/-- **One at every stratum, with `extra` more at `i`**: a positive weighting. -/
def bumpAt {K : Type} [DecidableEq K] (i : K) (extra : Nat) (k : K) : Nat :=
  1 + (if k = i then extra else 0)

/-- The weighting `bumpAt` is positive at every stratum. -/
theorem bump_pos {K : Type} [DecidableEq K] (i : K) (extra : Nat) (k : K) :
    0 < bumpAt i extra k :=
  Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right 1 _)

/-- **How often `i` is listed in `σ`.** -/
def listed {K : Type} [DecidableEq K] (σ : List K) (i : K) : Nat :=
  total σ fun k => if k = i then 1 else 0

/-- A listed stratum is listed at least once (by `le_total_of_mem`). -/
theorem listed_pos {K : Type} [DecidableEq K] {σ : List K} {i : K} (inside : i ∈ σ) :
    0 < listed σ i :=
  Nat.lt_of_lt_of_le Nat.one_pos
    (Nat.le_trans (Nat.le_of_eq (if_pos (rfl : i = i) : (if i = i then 1 else 0) = 1).symm)
      (le_total_of_mem (q := fun k => if k = i then 1 else 0) inside))

/-- A number times a positive number is at least the number. -/
theorem le_mul_of_pos {H a : Nat} (pa : 0 < a) : H ≤ H * a :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one H).symm) (Nat.mul_le_mul_left H pa)

/-- Pointwise, the extra weight at `i` is `extra` times the value at `i`, where the stratum is
`i`, and nothing elsewhere. -/
theorem extra_at {K : Type} [DecidableEq K] (i : K) (extra : Nat) (q : K → Nat) (k : K) :
    (if k = i then extra else 0) * q k = extra * q i * (if k = i then 1 else 0) :=
  Decidable.byCases (p := k = i)
    (fun same => by rw [if_pos same, if_pos same, same, Nat.mul_one])
    (fun other => by rw [if_neg other, if_neg other, Nat.zero_mul, Nat.mul_zero])

/-- The extra weight at `i`, totalled: `extra` times how often `i` is listed, times the value at
`i` (by `total_congr` and `total_mul`). -/
theorem total_extra {K : Type} [DecidableEq K] (σ : List K) (i : K) (extra : Nat)
    (q : K → Nat) :
    total σ (fun k => (if k = i then extra else 0) * q k) = extra * listed σ i * q i :=
  (total_congr (extra_at i extra q) σ).trans
    ((total_mul (extra * q i) (fun k => if k = i then 1 else 0) σ).trans
      (Naturals.mul_right_comm extra (q i) (listed σ i)))

/-- Over any listed strata, a total weighted by `bumpAt` is the unweighted total with `extra` times
the value at `i` once for each time `i` is listed. -/
theorem total_bump {K : Type} [DecidableEq K] (σ : List K) (i : K) (extra : Nat)
    (q : K → Nat) :
    total σ (fun k => bumpAt i extra k * q k) = extra * listed σ i * q i + total σ q :=
  (total_congr (fun k => (add_mul_split 1 (if k = i then extra else 0) (q k)).trans
      ((congrArg (· + (if k = i then extra else 0) * q k) (Nat.one_mul (q k))).trans
        (Nat.add_comm _ _))) σ).trans
    ((total_add (fun k => (if k = i then extra else 0) * q k) q σ).trans
      (congrArg (· + total σ q) (total_extra σ i extra q)))

/-- So the pool of strata weighted by `bumpAt i extra` is the pool of the unweighted strata with
the stratum at `i` weighted `extra` times its listing beside it. -/
theorem pool_bumped {K : Type} [DecidableEq K] (σ : List K) (i : K) (extra : Nat)
    (f : K → Share) :
    poolAll (σ.map fun k => scale (bumpAt i extra k) (f k)) =
      pool (scale (extra * listed σ i) (f i)) (poolAll (σ.map f)) :=
  (poolAll_map (fun k => scale (bumpAt i extra k) (f k)) σ).trans
    ((congr (congrArg Share.mk (total_bump σ i extra fun k => (f k).part))
      (total_bump σ i extra fun k => (f k).whole)).trans
      (congrArg (pool (scale (extra * listed σ i) (f i))) (poolAll_map f σ)).symm)

/-- **A strictly ordered pair of listed strata turns the pools.** Where stratum `j`'s share in the
second arm lies strictly below stratum `i`'s in the first, and `H` is at least the threshold for
that pair beside the unweighted pools, weighting the first arm by `bumpAt i (H · listed σ j)` and
the second by `bumpAt j (H · listed σ i)` puts one common weight `H · listed σ i · listed σ j` on
the pair (`pool_bumped`), and the second arm's pool lies strictly below the first's
(`heavy_weight_at_least_decides`). -/
theorem turned_with {K : Type} [DecidableEq K] (σ : List K) (c t : K → Share) {i j : K}
    (mi : i ∈ σ) (mj : j ∈ σ) {H : Nat}
    (heavy : heavyWeight (t j) (c i) (poolAll (σ.map t)) (poolAll (σ.map c)) ≤ H)
    (below : Below (t j) (c i)) :
    Below (poolAll (σ.map fun k => scale (bumpAt j (H * listed σ i) k) (t k)))
      (poolAll (σ.map fun k => scale (bumpAt i (H * listed σ j) k) (c k))) :=
  Eq.mpr (congr (congrArg Below (pool_bumped σ j (H * listed σ i) t))
      ((pool_bumped σ i (H * listed σ j) c).trans
        (congrArg (fun k => pool (scale k (c i)) (poolAll (σ.map c)))
          (Naturals.mul_right_comm H (listed σ j) (listed σ i)))))
    (heavy_weight_at_least_decides (poolAll (σ.map t)) (poolAll (σ.map c))
      (Nat.le_trans heavy (Nat.le_trans (le_mul_of_pos (listed_pos mi))
        (le_mul_of_pos (listed_pos mj))))
      below)

/-- **Kept under every positive weighting exactly where every stratum lies at most every
stratum.** Over any listed strata (a stratum listed more than once counts each time), one arm's
pool is at most the other's under every positive weighting of each arm's strata (each arm weighted
separately) exactly where every stratum's share in the one arm is at most every stratum's share in
the other. No premise on the shares. The ⇐ direction is `kept_under_every_weighting`; for ⇒, where
a stratum `i` of the one arm lies strictly above a stratum `j` of the other, `turned_with` at the
threshold gives two positive weightings under which the pools turn. -/
theorem kept_every_positive_weighting_list_iff {K : Type} [DecidableEq K] (σ : List K)
    (c t : K → Share) :
    (∀ wc wt : K → Nat, (∀ k, k ∈ σ → 0 < wc k) → (∀ k, k ∈ σ → 0 < wt k) →
      (poolAll (σ.map fun k => scale (wc k) (c k))).le
        (poolAll (σ.map fun k => scale (wt k) (t k)))) ↔
      ∀ i, i ∈ σ → ∀ j, j ∈ σ → (c i).le (t j) :=
  ⟨fun kept i mi j mj =>
    match Nat.lt_or_ge ((t j).part * (c i).whole) ((c i).part * (t j).whole) with
    | .inr le => le
    | .inl below => absurd
        (kept
          (bumpAt i (heavyWeight (t j) (c i) (poolAll (σ.map t)) (poolAll (σ.map c)) * listed σ j))
          (bumpAt j (heavyWeight (t j) (c i) (poolAll (σ.map t)) (poolAll (σ.map c)) * listed σ i))
          (fun s _ => bump_pos i _ s) (fun s _ => bump_pos j _ s))
        (not_le_of_below (turned_with σ c t mi mj (Nat.le_refl _) below)),
   fun cross wc wt _ _ => kept_under_every_weighting σ c t cross wc wt⟩

/-- **Two strata, the four cells weighted freely.** The first arm's pool is at most the second's
under every positive weighting of the four stratum cells exactly where each of the first arm's two
strata is at most each of the second arm's. No premise on the shares. The case of
`kept_every_positive_weighting_list_iff` at the strata `[true, false]`. -/
theorem kept_every_positive_weighting_iff (c₁ t₁ c₂ t₂ : Share) :
    (∀ i j k l : Nat, 0 < i → 0 < j → 0 < k → 0 < l →
      (pool (scale i c₁) (scale j c₂)).le (pool (scale k t₁) (scale l t₂))) ↔
      (c₁.le t₁ ∧ c₁.le t₂ ∧ c₂.le t₁ ∧ c₂.le t₂) :=
  have list := kept_every_positive_weighting_list_iff [true, false]
    (fun s => cond s c₁ c₂) (fun s => cond s t₁ t₂)
  have mt : true ∈ [true, false] := .head _
  have mf : false ∈ [true, false] := .tail _ (.head _)
  ⟨fun kept =>
    have cross := list.mp fun wc wt pc pt =>
      kept (wc true) (wc false) (wt true) (wt false) (pc true mt) (pc false mf) (pt true mt)
        (pt false mf)
    ⟨cross true mt true mt, cross true mt false mf, cross false mf true mt,
      cross false mf false mf⟩,
   fun ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ i j k l pi pj pk pl =>
    list.mpr
      (fun s _ s' _ => match s, s' with
        | true, true => h₁₁
        | true, false => h₁₂
        | false, true => h₂₁
        | false, false => h₂₂)
      (fun s => cond s i j) (fun s => cond s k l)
      (fun s _ => match s with
        | true => pi
        | false => pj)
      (fun s _ => match s with
        | true => pk
        | false => pl)⟩

/-- A share weighted `k` times, with nothing pooled beside it, lies strictly below a share only
where the share itself does: the weight cancels. -/
theorem below_of_scaled {r s : Share} {k : Nat} (below : Below (pool (scale k r) ⟨0, 0⟩) s) :
    Below r s :=
  Naturals.lt_of_mul_lt_mul_left (m := k)
    (calc k * (r.part * s.whole) = (k * r.part + 0) * s.whole := (mul_assoc_nat _ _ _).symm
      _ < s.part * (k * r.whole + 0) := below
      _ = k * (s.part * r.whole) := mul_turn _ _ _)

/-- **An arm setting its own mix.** Where a context's share `x` lies strictly above a fixed share
`r`, weighting that context heavily enough beside any other share `y` leaves the pool strictly above
`r` (`heavy_pair_decides` with nothing pooled beside `r`, the weight cancelled by
`below_of_scaled`). -/
theorem own_mix_above {r x : Share} (y : Share) (below : Below r x) :
    ∃ k, 0 < k ∧ Below r (pool (scale k x) y) :=
  match heavy_pair_decides (u := r) (x := x) ⟨0, 0⟩ y below with
  | ⟨k, pos, heavy⟩ => ⟨k, pos, below_of_scaled heavy⟩

/-- Over listed contexts, either one context's share lies strictly above `r` or every context's
share is at most `r` (decided context by context). -/
theorem above_or_all_le {K : Type} (r : Share) (x : K → Share) :
    ∀ σ : List K, (∃ i, i ∈ σ ∧ Below r (x i)) ∨ ∀ i, i ∈ σ → (x i).le r
  | [] => .inr fun _ mem => nomatch mem
  | k :: σ =>
    match Nat.lt_or_ge (r.part * (x k).whole) ((x k).part * r.whole), above_or_all_le r x σ with
    | .inl above, _ => .inl ⟨k, .head _, above⟩
    | _, .inl ⟨i, mi, above⟩ => .inl ⟨i, .tail k mi, above⟩
    | .inr le, .inr all => .inr fun i mi => match i, mi with
      | _, .head _ => le
      | i, .tail _ m => all i m

/-- **An arm can mix its listed contexts strictly above a fixed share exactly where one of its
contexts lies strictly above it**, every weight positive. No premise on the shares. ⇒: where every
context is at most `r`, so is every weighted pool (`poolAll_le`, `scale_le`). ⇐: the weighting
`bumpAt i` at the threshold for `r` and the context beside the unweighted pool
(`heavy_weight_at_least_decides`, `pool_bumped`), the weight cancelled (`below_of_scaled`). -/
theorem own_mix_beats_list_iff {K : Type} [DecidableEq K] (σ : List K) (r : Share)
    (x : K → Share) :
    (∃ w : K → Nat, (∀ k, k ∈ σ → 0 < w k) ∧
        Below r (poolAll (σ.map fun k => scale (w k) (x k)))) ↔
      ∃ i, i ∈ σ ∧ Below r (x i) :=
  ⟨fun ⟨w, _, beats⟩ => match above_or_all_le r x σ with
    | .inl above => above
    | .inr all => absurd
        (poolAll_le fun _ ms => match preimage_of_mem_map ms with
          | ⟨k, mk, ek⟩ => Eq.subst (motive := fun s => s.le r) ek (scale_le (w k) (all k mk)))
        (not_le_of_below beats),
   fun ⟨i, mi, above⟩ =>
    ⟨bumpAt i (heavyWeight r (x i) ⟨0, 0⟩ (poolAll (σ.map x))), fun k _ => bump_pos i _ k,
     Eq.mpr (congrArg (Below r)
         (pool_bumped σ i (heavyWeight r (x i) ⟨0, 0⟩ (poolAll (σ.map x))) x))
       (below_of_scaled (heavy_weight_at_least_decides ⟨0, 0⟩ (poolAll (σ.map x))
         (le_mul_of_pos (listed_pos mi)) above))⟩⟩

/-- **An arm with two contexts can mix its way strictly above a fixed share exactly where one of
its contexts lies strictly above it**, every weight positive. No premise on the shares. The case of
`own_mix_beats_list_iff` at the contexts `[true, false]`. -/
theorem own_mix_beats_iff (r x y : Share) :
    (∃ k j, 0 < k ∧ 0 < j ∧ Below r (pool (scale k x) (scale j y))) ↔
      (Below r x ∨ Below r y) :=
  have list := own_mix_beats_list_iff [true, false] r (fun s => cond s x y)
  have mt : true ∈ [true, false] := .head _
  have mf : false ∈ [true, false] := .tail _ (.head _)
  ⟨fun ⟨k, j, pk, pj, beats⟩ =>
    match list.mp ⟨fun s => cond s k j, fun s _ => (match s with
        | true => pk
        | false => pj), beats⟩ with
    | ⟨true, _, above⟩ => .inl above
    | ⟨false, _, above⟩ => .inr above,
   fun either => match either with
    | .inl above => match list.mpr ⟨true, mt, above⟩ with
      | ⟨w, pos, beats⟩ => ⟨w true, w false, pos true mt, pos false mf, beats⟩
    | .inr above => match list.mpr ⟨false, mf, above⟩ with
      | ⟨w, pos, beats⟩ => ⟨w true, w false, pos true mt, pos false mf, beats⟩⟩

/-! ## Collapsibility: compare at common weights -/

/-- One stratum's term: where the stratum's whole is to `C` in the one arm as the other arm's is to
`T`, its share's order carries to its part over `T` against the other's part over `C`. -/
theorem term_le_of_alike {c t : Share} {T C : Nat} (grounded : c.whole = 0 → c.part = 0)
    (le : c.le t) (alike : c.whole * T = t.whole * C) : c.part * T ≤ t.part * C :=
  match Nat.eq_zero_or_pos c.whole with
  | .inl zero => Nat.le_trans
      (Nat.le_of_eq ((congrArg (· * T) (grounded zero)).trans (Nat.zero_mul T))) (Nat.zero_le _)
  | .inr pos => Nat.le_of_mul_le_mul_left
      (calc c.whole * (c.part * T) = c.part * (c.whole * T) := mul_turn _ _ _
        _ = c.part * (t.whole * C) := congrArg (c.part * ·) alike
        _ = c.part * t.whole * C := (mul_assoc_nat _ _ _).symm
        _ ≤ t.part * c.whole * C := Nat.mul_le_mul_right C le
        _ = c.whole * (t.part * C) :=
            (congrArg (· * C) (Nat.mul_comm t.part c.whole)).trans (mul_assoc_nat _ _ _)) pos

/-- Parts over fixed wholes add up stratum by stratum. -/
theorem parts_le {K : Type} {c t : K → Share} {T C : Nat} :
    ∀ {σ : List K}, (∀ k, k ∈ σ → (c k).part * T ≤ (t k).part * C) →
      (poolAll (σ.map c)).part * T ≤ (poolAll (σ.map t)).part * C
  | [], _ => Nat.le_of_eq ((Nat.zero_mul T).trans (Nat.zero_mul C).symm)
  | k :: _, each =>
    show ((c k).part + _) * T ≤ ((t k).part + _) * C from
    Nat.le_trans (Nat.le_of_eq (add_mul_split _ _ _))
      (Nat.le_trans (Nat.add_le_add (each k (.head _)) (parts_le fun j mj => each j (.tail k mj)))
        (Nat.le_of_eq (add_mul_split _ _ _).symm))

/-- **Collapsibility under alike weights.** Over listed strata, where each stratum's share in the
one arm is at most its share in the other, each stratum's whole is to the one arm's whole as its
whole in the other arm is to the other arm's whole (alike weights), and the one arm's shares are
grounded (a zero whole has a zero part), the one arm's pool is at most the other's. Grounding is
needed on the lower arm only (`Witness.grounded_needed`: representation hygiene). -/
theorem poolAll_le_of_alike {K : Type} (σ : List K) (c t : K → Share)
    (grounded : ∀ k, k ∈ σ → (c k).whole = 0 → (c k).part = 0)
    (each : ∀ k, k ∈ σ → (c k).le (t k))
    (alike : ∀ k, k ∈ σ → Share.Same ⟨(c k).whole, (poolAll (σ.map c)).whole⟩
      ⟨(t k).whole, (poolAll (σ.map t)).whole⟩) :
    (poolAll (σ.map c)).le (poolAll (σ.map t)) :=
  parts_le fun k mk => term_le_of_alike (grounded k mk) (each k mk) (alike k mk)

/-- An event's share is grounded: its part is within its whole. -/
theorem grounded_share {Ω : Type u} (l : List Ω) (w : Ω → Nat) (e : Ω → Bool) :
    (share l w e).whole = 0 → (share l w e).part = 0 :=
  fun zero => Nat.eq_zero_of_le_zero (Nat.le_trans (share_within l w e) (Nat.le_of_eq zero))

/-- With two strata, alike weights for the first is alike weights for the second. -/
theorem alike_complement {a₁ a₂ b₁ b₂ : Nat} (first : a₁ * (b₁ + b₂) = b₁ * (a₁ + a₂)) :
    a₂ * (b₁ + b₂) = b₂ * (a₁ + a₂) :=
  Naturals.add_left_cancel ((congrArg (· + a₂ * (b₁ + b₂)) first).symm.trans
    ((add_mul_split a₁ a₂ (b₁ + b₂)).symm.trans
      ((Nat.mul_comm (a₁ + a₂) (b₁ + b₂)).trans (add_mul_split b₁ b₂ (a₁ + a₂)))))

/-- **Collapsibility on records.** For one weighting, two arms (the courses meeting `x` and those
not) and two strata (meeting `z` and not): where the event's share in each stratum is at most as
large in the arm not meeting `x` as in the arm meeting it, and the stratum `z` takes the same share
of both arms, the event's share in the arm not meeting `x` is at most its share in the arm meeting
it. Through `share_split` and `poolAll_le_of_alike`; the alike weights of the second stratum follow
from the first's (`alike_complement`). The alike premise cannot be dropped
(`Witness.alike_needed`). -/
theorem pooled_le_of_alike_record {Ω : Type u} (l : List Ω) (w : Ω → Nat) (x z e : Ω → Bool)
    (inside : (share l (restrict z (restrict (fun c => !x c) w)) e).le
      (share l (restrict z (restrict x w)) e))
    (outside : (share l (restrict (fun c => !z c) (restrict (fun c => !x c) w)) e).le
      (share l (restrict (fun c => !z c) (restrict x w)) e))
    (alike : (share l (restrict (fun c => !x c) w) z).Same (share l (restrict x w) z)) :
    (share l (restrict (fun c => !x c) w) e).le (share l (restrict x w) e) := by
  have hc : (share l (restrict (fun c => !x c) w) e).whole =
      (share l (restrict z (restrict (fun c => !x c) w)) e).whole +
        (share l (restrict (fun c => !z c) (restrict (fun c => !x c) w)) e).whole :=
    congrArg Share.whole (share_split l (restrict (fun c => !x c) w) z e)
  have ht : (share l (restrict x w) e).whole =
      (share l (restrict z (restrict x w)) e).whole +
        (share l (restrict (fun c => !z c) (restrict x w)) e).whole :=
    congrArg Share.whole (share_split l (restrict x w) z e)
  have first : (share l (restrict z (restrict (fun c => !x c) w)) e).whole *
        ((share l (restrict z (restrict x w)) e).whole +
          (share l (restrict (fun c => !z c) (restrict x w)) e).whole) =
      (share l (restrict z (restrict x w)) e).whole *
        ((share l (restrict z (restrict (fun c => !x c) w)) e).whole +
          (share l (restrict (fun c => !z c) (restrict (fun c => !x c) w)) e).whole) := by
    rw [← hc, ← ht]
    show mass l (restrict z (restrict (fun c => !x c) w)) (fun _ => true) *
        mass l (restrict x w) (fun _ => true) =
      mass l (restrict z (restrict x w)) (fun _ => true) *
        mass l (restrict (fun c => !x c) w) (fun _ => true)
    rw [whole_restrict z (restrict (fun c => !x c) w) l, whole_restrict z (restrict x w) l]
    exact alike
  rw [share_split l (restrict (fun c => !x c) w) z e, share_split l (restrict x w) z e]
  exact poolAll_le_of_alike [true, false]
    (fun k => cond k (share l (restrict z (restrict (fun c => !x c) w)) e)
      (share l (restrict (fun c => !z c) (restrict (fun c => !x c) w)) e))
    (fun k => cond k (share l (restrict z (restrict x w)) e)
      (share l (restrict (fun c => !z c) (restrict x w)) e))
    (fun k _ => match k with
      | true => grounded_share l (restrict z (restrict (fun c => !x c) w)) e
      | false => grounded_share l (restrict (fun c => !z c) (restrict (fun c => !x c) w)) e)
    (fun k _ => match k with
      | true => inside
      | false => outside)
    (fun k _ => match k with
      | true => first
      | false => alike_complement first)

/-- A share whose whole is nothing is the same ratio as any. -/
theorem same_of_zero_whole {Ω : Type u} (l : List Ω) (w : Ω → Nat) (e : Ω → Bool) (b : Share)
    (zero : (share l w e).whole = 0) : (share l w e).Same b := by
  rw [share_zero_whole l w e zero]
  exact (Share.zero_whole b).2.2

/-- **A product weighting with the arm on one coordinate supplies the common weights.** Over the
pairs of two listed domains weighted by products, with the stratum read on the first coordinate
(`s`) and the arm on the second (`a`): where the event's share in each stratum is at most as large
in the arm not meeting `a` as in the arm meeting it, its share in the arm not meeting `a` is at most
its share in the arm meeting it. No premise beyond the two stratum comparisons: the alike weights
are `ConditionalWeights.restrict_independent` for the record `a` and for its complement, joined
through the stratum's share under the product weighting (`Share.Same.trans`); where that weighting
weighs nothing every share is `⟨0, 0⟩`. Reading an actual assignment as such a weighting (randomized
assignment) is a recognition, not part of the statement. -/
theorem pooled_le_of_independent_arm {α β : Type} (w₁ : α → Nat) (w₂ : β → Nat) (as : List α)
    (bs : List β) (s : α → Bool) (a : β → Bool) (e : α × β → Bool)
    (inside : (share (openSteps as bs) (restrict (fun c => s c.1)
        (restrict (fun c => !a c.2) (fun c => w₁ c.1 * w₂ c.2))) e).le
      (share (openSteps as bs) (restrict (fun c => s c.1)
        (restrict (fun c => a c.2) (fun c => w₁ c.1 * w₂ c.2))) e))
    (outside : (share (openSteps as bs) (restrict (fun c => !s c.1)
        (restrict (fun c => !a c.2) (fun c => w₁ c.1 * w₂ c.2))) e).le
      (share (openSteps as bs) (restrict (fun c => !s c.1)
        (restrict (fun c => a c.2) (fun c => w₁ c.1 * w₂ c.2))) e)) :
    (share (openSteps as bs) (restrict (fun c => !a c.2) (fun c => w₁ c.1 * w₂ c.2)) e).le
      (share (openSteps as bs) (restrict (fun c => a c.2) (fun c => w₁ c.1 * w₂ c.2)) e) :=
  pooled_le_of_alike_record (openSteps as bs) (fun c => w₁ c.1 * w₂ c.2) (fun c => a c.2)
    (fun c => s c.1) e inside outside
    (match Nat.eq_zero_or_pos
        (mass (openSteps as bs) (fun c => w₁ c.1 * w₂ c.2) (fun _ => true)) with
     | .inr pos => Share.Same.trans
         (b := share (openSteps as bs) (fun c => w₁ c.1 * w₂ c.2) (fun c => s c.1)) pos
         (restrict_independent w₁ w₂ s (fun b => !a b) as bs)
         (Eq.symm (restrict_independent w₁ w₂ s a as bs))
     | .inl zero => same_of_zero_whole (openSteps as bs)
         (restrict (fun c => !a c.2) (fun c => w₁ c.1 * w₂ c.2)) (fun c => s c.1) _
         (Nat.eq_zero_of_le_zero (Nat.le_trans
           (mass_restrict_le (fun c => !a c.2) (fun c => w₁ c.1 * w₂ c.2) (fun _ => true)
             (openSteps as bs)) (Nat.le_of_eq zero))))

/-! ## Witnesses -/

namespace Witness

/-- **The strict reversal** (by evaluation). The second arm's share is strictly higher in each
stratum (`0/1` below `1/5`, `4/5` below `1/1`), and strictly lower when the strata are pooled (`2/6`
below `4/6`): the second arm sits mostly in the stratum where both do worse. Each stratum of each
arm has a positive whole (two of the eight `Cell`s of `reversal_on_records` count nothing). -/
theorem reversal :
    Below ⟨0, 1⟩ ⟨1, 5⟩ ∧ Below ⟨4, 5⟩ ⟨1, 1⟩ ∧ Below (pool ⟨1, 5⟩ ⟨1, 1⟩) (pool ⟨0, 1⟩ ⟨4, 5⟩) :=
  ⟨below_of_ble rfl, below_of_ble rfl, below_of_ble rfl⟩

/-- A cell of a trial with two strata and two arms: its stratum, its arm and its outcome. -/
structure Cell where
  inStratum : Bool
  treated : Bool
  ok : Bool

/-- The eight cells, each listed once. -/
def cells : List Cell :=
  [⟨true, false, true⟩, ⟨true, false, false⟩, ⟨true, true, true⟩, ⟨true, true, false⟩,
    ⟨false, false, true⟩, ⟨false, false, false⟩, ⟨false, true, true⟩, ⟨false, true, false⟩]

/-- The counts: in the stratum, the untreated arm has no success in one and the treated one in
five; outside it, four in five and one in one. -/
def count : Cell → Nat
  | ⟨true, false, true⟩ => 0
  | ⟨true, false, false⟩ => 1
  | ⟨true, true, true⟩ => 1
  | ⟨true, true, false⟩ => 4
  | ⟨false, false, true⟩ => 4
  | ⟨false, false, false⟩ => 1
  | ⟨false, true, true⟩ => 1
  | ⟨false, true, false⟩ => 0

/-- **The reversal as conditional shares of one weighting.** Given each stratum, success takes a
strictly larger share of the treated arm than of the untreated; given the arm alone, a strictly
smaller one. The four stratum shares are evaluated; the pooled conjunct is written through
`share_split` from them and `reversal`. -/
theorem reversal_on_records :
    Below (share cells (restrict Cell.inStratum (restrict (fun c => !c.treated) count)) Cell.ok)
        (share cells (restrict Cell.inStratum (restrict Cell.treated count)) Cell.ok) ∧
      Below (share cells (restrict (fun c => !c.inStratum)
          (restrict (fun c => !c.treated) count)) Cell.ok)
        (share cells (restrict (fun c => !c.inStratum) (restrict Cell.treated count)) Cell.ok) ∧
      Below (share cells (restrict Cell.treated count) Cell.ok)
        (share cells (restrict (fun c => !c.treated) count) Cell.ok) := by
  have t₁ : share cells (restrict Cell.inStratum (restrict Cell.treated count)) Cell.ok =
      ⟨1, 5⟩ := rfl
  have t₂ : share cells (restrict (fun c => !c.inStratum) (restrict Cell.treated count)) Cell.ok =
      ⟨1, 1⟩ := rfl
  have c₁ : share cells (restrict Cell.inStratum (restrict (fun c => !c.treated) count))
      Cell.ok = ⟨0, 1⟩ := rfl
  have c₂ : share cells (restrict (fun c => !c.inStratum) (restrict (fun c => !c.treated) count))
      Cell.ok = ⟨4, 5⟩ := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [c₁, t₁]; exact reversal.1
  · rw [c₂, t₂]; exact reversal.2.1
  · rw [share_split cells (restrict Cell.treated count) Cell.inStratum Cell.ok,
      share_split cells (restrict (fun c => !c.treated) count) Cell.inStratum Cell.ok,
      t₁, t₂, c₁, c₂]
    exact reversal.2.2

/-- **Alike weights are needed on records.** The statement of `pooled_le_of_alike_record` without
its alike premise is false: on the eight cells, success is a larger share of the treated arm in each
stratum and a smaller one in the arm as a whole (`reversal_on_records`). -/
theorem alike_needed :
    ¬ (∀ (l : List Cell) (w : Cell → Nat) (x z e : Cell → Bool),
        (share l (restrict z (restrict (fun c => !x c) w)) e).le
          (share l (restrict z (restrict x w)) e) →
        (share l (restrict (fun c => !z c) (restrict (fun c => !x c) w)) e).le
          (share l (restrict (fun c => !z c) (restrict x w)) e) →
        (share l (restrict (fun c => !x c) w) e).le (share l (restrict x w) e)) :=
  fun claim => not_le_of_below reversal_on_records.2.2
    (claim cells count Cell.treated Cell.inStratum Cell.ok
      (Nat.le_of_lt reversal_on_records.1) (Nat.le_of_lt reversal_on_records.2.1))

/-- **Alike weights keep the verdict** (by evaluation). The same stratum rates as in `reversal`
(`0/5` and `0/1`, `4/5`, `1/5`, `5/5` and `1/1`), each stratum now weighing five in each arm:
pooled, the treated arm's `6/10` lies above the untreated arm's `4/10`, as in each stratum. -/
theorem alike_keeps :
    Share.Same ⟨0, 5⟩ ⟨0, 1⟩ ∧ Share.Same ⟨4, 5⟩ ⟨4, 5⟩ ∧ Share.Same ⟨1, 5⟩ ⟨1, 5⟩ ∧
      Share.Same ⟨5, 5⟩ ⟨1, 1⟩ ∧ Below (pool ⟨0, 5⟩ ⟨4, 5⟩) (pool ⟨1, 5⟩ ⟨5, 5⟩) :=
  ⟨rfl, rfl, rfl, rfl, below_of_ble rfl⟩

/-- **Grounding is needed** (representation hygiene). The statement of `poolAll_le_of_alike` without
its grounding premise is false: with `⟨1, 0⟩`, a positive part over nothing, in the lower arm, each
stratum comparison and the alike weights hold and the pooled comparison fails. -/
theorem grounded_needed :
    ¬ (∀ (σ : List Bool) (c t : Bool → Share), (∀ k, k ∈ σ → (c k).le (t k)) →
        (∀ k, k ∈ σ → Share.Same ⟨(c k).whole, (poolAll (σ.map c)).whole⟩
          ⟨(t k).whole, (poolAll (σ.map t)).whole⟩) →
        (poolAll (σ.map c)).le (poolAll (σ.map t))) :=
  fun claim => absurd
    (claim [true, false] (fun k => cond k ⟨1, 0⟩ ⟨0, 1⟩) (fun k => cond k ⟨0, 0⟩ ⟨0, 1⟩)
      (fun k _ => match k with
        | true => Nat.le_refl _
        | false => Nat.le_refl _)
      (fun k _ => match k with
        | true => rfl
        | false => rfl))
    (not_le_of_below (below_of_ble rfl))

end Witness

end PooledShares

end Becoming
