import Becoming.NormalEquations
import Becoming.ScaleTypes
import Becoming.ReadingsSpread

/-!
# Covariation in any unit: what a change of unit and origin keeps

`Becoming.NormalEquations` solves the normal equations with natural amounts. For amounts with a common denominator, the results compare recountings of the
carried numerators in a common unit and from a common origin. This module states once which statements of the selection term keep their truth when an
amount is so recounted, in `Becoming.ScaleTypes`' vocabulary of meaningful statements, and what the
recounting does to the normal equations, the breeding value and Price's step.

* **The breeding value whatever the clearings.** Amounts recounted in other units from other origins
  span no more (`spans_recount`, through `recount_list`; the constant on each side of
  `CombinationOn` is where the origins go). So a spanned solution for a list of amounts and one for
  the list recounted, each scaled by the other's denominator, keep every relative position on the listed members
  (`recounted`, by `NormalEquations.unique`). With the weight in the normal equation counted in a unit `k` times
  finer from any origin, a spanned solution for it and one for the count, the first scaled by the
  other's denominator times `k`, keep every relative position on the listed members (`weight_recounted`).
* **The generations at a finer unit.** With every amount of a course of generations counted in a
  unit `k` times finer from an origin `c` lower (`recount`, the spine's
  `Generations.withAmount`), the families and sizes are the same (`recount_family`,
  `recount_size`), the total moves by the unit and by the origin once for each member
  (`recount_sum`), and every term of Price's step (concordance, discordance, what transmission
  raised and lowered) is `k` times the term (`recount_terms`). So for `0 < k` a step's balance, its
  rise and exact transmission are the same at every unit and origin (`recount_agree`), and so is
  whether the mean is kept or rises across the step (`recount_means`, through the spine's
  `Generations.kept_step_iff`, `rises_step_iff`).
* **Transfer under a change of unit.** Under a move `a ↦ k · a + c` with natural `k > 0` and
  `c`, each covariation pair with a fixed weight scales by `k` and the amount's spread by `k²` (`covPair_moved`, `UnitsOfSelection.covPair_affine` on both slots).
  A predicate of those pairs and that spread invariant under these scalings keeps its truth
  (`covariation_meaningful_spread`). Ignoring the spread gives `covariation_meaningful`.
  Cases include the normal equation of a carried amount (`normal_meaningful`), the direction of
  selection (`goes_for_meaningful`) and the cross-added covariance equality (`covariance_eq_meaningful`).
* **The two slots of the normal equation.** For a spanned solution of all the normal equations at a positive unit `k`, recounting the value as
  `k · g + c` changes its denominator from `d` to `k · d` (`normal_value_unit`). Fisher's identity
  holds for that value and denominator (`balance_recounted`). Using `k · w + c` as the weight at
  `d` gives the equation for `w` at `d · k` (`normal_weight_unit`). Both calculations use the pair
  equations `covPair_moved` and `covPair_moved_weight`.
* **What reads a value does not carry.** "The normal equation has a spanned solution at denominator
  one" holds of an amount in one unit and fails of it in half units: it is not meaningful even at
  the ratio rung (`whole_coefficients_not_meaningful`, by `NormalEquations.Halved`). Two clearings of
  the same ratios read alike under every extensional statement meaningful at the ratio rung
  (`clearings_agree`, near-definitional, general measurement theory).

Scope. The generation results recount the carried amounts in the same unit at both ends of a step.
A Fisher response for inexact transmission requires a separate transmission argument. They leave open a
denominator changing between generations and ratio-valued offspring counts. The weight-slot theorem
`normal_weight_unit` is about the normal equation. The spine's `World.atFinerUnit_agree` proves
agreement of model relations under positive rescaling. Transferring quantitative flow bounds on
offspring number and recasting `Generations.ByNumber` lie outside these statements. The individual
degree-two spine bounds (`Reproduction.additive_le`, `covariance_sq_le`,
`Generations.response_sq_le`) and the fit's `whole_iff` are not packaged as cases of
`covariation_meaningful_spread` here.
-/

namespace Becoming
namespace CovariationUnits

open SelectionTerm Reproduction Reproduction.Breeding NormalEquations

variable {α : Type}

/-! ## The pair at another unit and origin -/

/-- **The covariation pair with an amount counted in a unit `k` times finer from an origin `c`
lower is `k` times the pair**, by the affine law on listed members. -/
theorem covPair_moved (ps : List α) (f h : α → Nat) (k c : Nat) :
    covPair ps f (fun p => k * h p + c) = scale k (covPair ps f h) := by
  have pair := UnitsOfSelection.covPair_affine (ps := ps) (w := f) (w' := f)
    (a := h) (a' := fun p => k * h p + c) (e := 1) (d := k) (M' := 0) (M := c)
    (fun p _ => (Nat.one_mul (f p)).symm) (fun _ _ => rfl)
  rw [Nat.one_mul] at pair
  exact pair

/-- And with the weight so counted. -/
theorem covPair_moved_weight (ps : List α) (f h : α → Nat) (k c : Nat) :
    covPair ps (fun p => k * f p + c) h = scale k (covPair ps f h) :=
  UnitsOfSelection.covPair_weight_affine ps f h k c

/-- **The transfer with the amount's own spread.** A statement that reads an amount through its
covariation pairs with given weights and through its own spread, and holds of pairs all times a
positive `k` with the spread times `k * k` exactly where it holds of them, is meaningful at the
interval rung. -/
theorem covariation_meaningful_spread {ι : Type} (ps : List α) (F : ι → α → Nat)
    (Φ : (ι → Nat × Nat) → Nat → Prop)
    (hom : ∀ (k : Nat) (x y : ι → Nat × Nat) (s : Nat), 0 < k →
      (∀ i, y i = scale k (x i)) → (Φ y (k * k * s) ↔ Φ x s)) :
    ScaleTypes.Meaningful ScaleTypes.IntervalMove
      (fun a : α → Nat => Φ (fun i => covPair ps (F i) a) (concord ps a a)) :=
  fun g ⟨k, c, kpos, eqg⟩ φ =>
    have moved : ∀ f, covPair ps f (ScaleTypes.rescale g φ) = scale k (covPair ps f φ) := fun f =>
      (covPair_congr ps f (h := ScaleTypes.rescale g φ) (h' := fun p => k * φ p + c)
        fun p => eqg (φ p)).trans (covPair_moved ps f φ k c)
    have pair : covPair ps (ScaleTypes.rescale g φ) (ScaleTypes.rescale g φ) =
        scale (k * k) (covPair ps φ φ) :=
      (moved (ScaleTypes.rescale g φ)).trans
        ((congrArg (scale k) ((covPair_symm ps _ φ).trans (moved φ))).trans (scale_mul k k _))
    have spread : concord ps (ScaleTypes.rescale g φ) (ScaleTypes.rescale g φ) =
        k * k * concord ps φ φ := congrArg Prod.fst pair
    by
      show Φ (fun i => covPair ps (F i) (ScaleTypes.rescale g φ))
          (concord ps (ScaleTypes.rescale g φ) (ScaleTypes.rescale g φ)) ↔
        Φ (fun i => covPair ps (F i) φ) (concord ps φ φ)
      rw [spread]
      exact hom k _ _ _ kpos fun i => moved (F i)

/-- **The transfer, once.** A statement that reads an amount only through its covariation pairs
with given weights, and that holds of a family of pairs exactly where it holds of them all times a
positive factor, is meaningful at the interval rung: it keeps its truth when the amount is counted in
any unit from any origin. -/
theorem covariation_meaningful {ι : Type} (ps : List α) (F : ι → α → Nat)
    (Φ : (ι → Nat × Nat) → Prop)
    (hom : ∀ (k : Nat) (x y : ι → Nat × Nat), 0 < k → (∀ i, y i = scale k (x i)) → (Φ y ↔ Φ x)) :
    ScaleTypes.Meaningful ScaleTypes.IntervalMove
      (fun a : α → Nat => Φ fun i => covPair ps (F i) a) :=
  covariation_meaningful_spread ps F (fun x _ => Φ x)
    fun k x y _ kpos hy => hom k x y kpos hy

/-- **The normal equation of a carried amount does not depend on the amount's unit or origin.** A
case of `covariation_meaningful` (the two weights `g` and `w`). -/
theorem normal_meaningful (ps : List α) (w g : α → Nat) (d : Nat) :
    ScaleTypes.Meaningful ScaleTypes.IntervalMove (fun z : α → Nat => Normal ps w g d z) :=
  covariation_meaningful (ι := Bool) ps (fun b => bif b then g else w)
    (fun x => Integers.Same (x true) (scale d (x false)))
    fun k x y kpos hy => by
      show Integers.Same (y true) (scale d (y false)) ↔ Integers.Same (x true) (scale d (x false))
      rw [hy true, hy false, scale_scale d k]
      exact ⟨same_of_scale kpos, same_scale k⟩

/-- So each carried amount may be counted in its own unit from its own origin. -/
theorem normal_amount_unit (ps : List α) (w g z : α → Nat) (d : Nat) {k : Nat} (pos : 0 < k)
    (c : Nat) : Normal ps w g d (fun p => k * z p + c) ↔ Normal ps w g d z :=
  normal_meaningful ps w g d (fun x => k * x + c) ⟨k, c, pos, fun _ => rfl⟩ z

/-- **Which way selection goes for an amount does not depend on its unit or origin.** A second
case of `covariation_meaningful` (one weight, `UnreadStandings.lt_scaled`). -/
theorem goes_for_meaningful (ps : List α) (w : α → Nat) :
    ScaleTypes.Meaningful ScaleTypes.IntervalMove
      (fun a : α → Nat => discord ps w a < concord ps w a) :=
  covariation_meaningful (ι := Unit) ps (fun _ => w) (fun x => (x ()).2 < (x ()).1)
    fun k x y kpos hy => by
      show (y ()).2 < (y ()).1 ↔ (x ()).2 < (x ()).1
      rw [hy ()]
      exact UnreadStandings.lt_scaled kpos _ _

/-- Arithmetic for `covariance_eq_meaningful`: a positive `k` scaling the two parts and `k * k` the
spread leaves the equation. -/
theorem cs_scaled {k : Nat} (pos : 0 < k) (a b s W : Nat) :
    k * a * (k * a) + k * b * (k * b) = k * k * s * W + 2 * (k * a * (k * b)) ↔
      a * a + b * b = s * W + 2 * (a * b) := by
  rw [Naturals.mul_mul_mul_comm k a k a, Naturals.mul_mul_mul_comm k b k b,
    Naturals.mul_mul_mul_comm k a k b, mul_assoc_nat (k * k) s W, mul_turn 2 (k * k) (a * b),
    ← Nat.left_distrib, ← Nat.left_distrib]
  exact ⟨Nat.eq_of_mul_eq_mul_left (Nat.mul_pos pos pos), congrArg (k * k * ·)⟩

/-- **The equality case of Cauchy–Schwarz for one amount keeps its truth in every unit and from
every origin of the amount.** The left side of `NormalEquations.covariance_eq_iff`, read as a
statement of the amount `z`, is meaningful at the interval rung: a case of
`covariation_meaningful_spread`. The direction-specific equalities are identified in
`NormalEquations.covariance_sq_eq_iff`. -/
theorem covariance_eq_meaningful (ps : List α) (w : α → Nat) :
    ScaleTypes.Meaningful ScaleTypes.IntervalMove (fun z : α → Nat =>
      concord ps w z * concord ps w z + discord ps w z * discord ps w z =
        concord ps z z * concord ps w w + 2 * (concord ps w z * discord ps w z)) :=
  covariation_meaningful_spread (ι := Unit) ps (fun _ => w)
    (fun x s => (x ()).1 * (x ()).1 + (x ()).2 * (x ()).2 =
      s * concord ps w w + 2 * ((x ()).1 * (x ()).2))
    fun k x y s kpos hy => by
      show (y ()).1 * (y ()).1 + (y ()).2 * (y ()).2 = k * k * s * concord ps w w +
          2 * ((y ()).1 * (y ()).2) ↔
        (x ()).1 * (x ()).1 + (x ()).2 * (x ()).2 = s * concord ps w w + 2 * ((x ()).1 * (x ()).2)
      rw [hy ()]
      exact cs_scaled kpos (x ()).1 (x ()).2 s (concord ps w w)

/-- **A unit of the breeding value goes into the denominator.** With the value counted in a unit
`k` times finer from any origin, it meets the normal equation at `k * d` exactly where the value
meets it at `d`. -/
theorem normal_value_unit (ps : List α) (w g z : α → Nat) (d : Nat) {k : Nat} (pos : 0 < k)
    (c : Nat) : Normal ps w (fun p => k * g p + c) (k * d) z ↔ Normal ps w g d z := by
  show Integers.Same (covPair ps (fun p => k * g p + c) z) (scale (k * d) (covPair ps w z)) ↔
    Integers.Same (covPair ps g z) (scale d (covPair ps w z))
  rw [covPair_moved_weight, ← scale_mul]
  exact ⟨same_of_scale pos, same_scale k⟩

/-- Fisher's identity for a spanned solution of all the normal equations counted in a finer unit. The value becomes
`v = k · g + c` and its denominator becomes `k · d`. Apply the two unit laws to the self
normal equation given by linearity. -/
theorem balance_recounted {ps : List α} {w g : α → Nat} {Z : List (α → Nat)} {d k : Nat}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z) (pos : 0 < k) (c : Nat) :
    let v := fun p => k * g p + c
    (k * d) * concord ps w v = (k * d) * discord ps w v + concord ps v v :=
  balance_of_normal ((normal_amount_unit ps w (fun p => k * g p + c) g (k * d) pos c).mpr
    ((normal_value_unit ps w g g d pos c).mpr (normal_spans normal spans)))

/-- **So does a unit of the weight.** With the weight in the normal equation counted in a unit `k` times finer from
any origin, a value meets the normal equation at `d` exactly where it meets that of the weight at
`d * k`. An equation of the two statements; no positivity. -/
theorem normal_weight_unit (ps : List α) (w g z : α → Nat) (d k c : Nat) :
    Normal ps (fun p => k * w p + c) g d z ↔ Normal ps w g (d * k) z := by
  show Integers.Same (covPair ps g z) (scale d (covPair ps (fun p => k * w p + c) z)) ↔
    Integers.Same (covPair ps g z) (scale (d * k) (covPair ps w z))
  rw [covPair_moved_weight, scale_mul]

/-! ## The breeding value whatever the clearings -/

/-- The normal equation reads the amount on the members only. -/
theorem normal_congr_on {ps : List α} {w g : α → Nat} {d : Nat} {a b : α → Nat}
    (agree : ∀ p, p ∈ ps → a p = b p) : Normal ps w g d a ↔ Normal ps w g d b := by
  show Integers.Same (covPair ps g a) (scale d (covPair ps w a)) ↔
    Integers.Same (covPair ps g b) (scale d (covPair ps w b))
  rw [covPair_congr_on ps g agree, covPair_congr_on ps w agree]

/-- A coefficient list over recounted amounts is, over the members, a constant with a list over
the amounts they recount. -/
theorem recount_list {ps : List α} {Z Z' : List (α → Nat)}
    (into : ∀ z', z' ∈ Z' → ∃ z k c, z ∈ Z ∧ ∀ p, p ∈ ps → z' p = k * z p + c) :
    ∀ L : List ((α → Nat) × Nat), Over Z' L →
      ∃ (L' : List ((α → Nat) × Nat)) (C₀ : Nat), Over Z L' ∧
        ∀ p, p ∈ ps → combine L p = C₀ + combine L' p
  | [], _ => ⟨[], 0, (fun _ m => nomatch m), fun _ _ => rfl⟩
  | y :: L, o =>
    match into y.1 (o y (.head L)), recount_list into L (fun x m => o x (.tail y m)) with
    | ⟨z, k, c, mz, eqz⟩, ⟨L', C₀, o', eqL⟩ =>
      ⟨(z, y.2 * k) :: L', y.2 * c + C₀,
        fun x m => match mem_cons_cases m with
          | .inl same => by rw [same]; exact mz
          | .inr m' => o' x m',
        fun p m => by
          show y.2 * y.1 p + combine L p = y.2 * c + C₀ + (y.2 * k * z p + combine L' p)
          rw [eqz p m, eqL p m, Nat.left_distrib, ← mul_assoc_nat, Naturals.add_regroup,
            Nat.add_comm (y.2 * k * z p + combine L' p)]⟩

/-- **Amounts recounted in other units from other origins span no more.** Where each amount of `Z'`
is, over the members, a multiple of an amount of `Z` with a constant, whatever `Z'` spans `Z`
spans. -/
theorem spans_recount {ps : List α} {Z Z' : List (α → Nat)}
    (into : ∀ z', z' ∈ Z' → ∃ z k c, z ∈ Z ∧ ∀ p, p ∈ ps → z' p = k * z p + c)
    {g : α → Nat} : Spans ps Z' g → Spans ps Z g
  | ⟨B, C, pos, neg, ⟨op, on, comb⟩⟩ =>
    match recount_list into pos op, recount_list into neg on with
    | ⟨P', Cp, oP, eqP⟩, ⟨N', Cn, oN, eqN⟩ =>
      ⟨B + Cp, C + Cn, P', N', ⟨oP, oN, fun p m => by
        have h := comb p m
        rw [eqP p m, eqN p m, ← Nat.add_assoc C, ← Nat.add_assoc B] at h
        exact h⟩⟩

/-- **The breeding value does not depend on the unit or origin in which each carried amount is
counted.** Let `Z'` recount `Z`: each amount of `Z'` a multiple of one of `Z` with a constant over
the members, and each amount of `Z` so recounted, at a positive unit, in `Z'`. Then a spanned
solution for `Z` and a spanned solution for `Z'`, each scaled by the other's denominator, keep every
relative position over the members. -/
theorem recounted {ps : List α} {w : α → Nat} {Z Z' : List (α → Nat)}
    (into : ∀ z', z' ∈ Z' → ∃ z k c, z ∈ Z ∧ ∀ p, p ∈ ps → z' p = k * z p + c)
    (onto : ∀ z, z ∈ Z → ∃ z' k c, z' ∈ Z' ∧ 0 < k ∧ ∀ p, p ∈ ps → z' p = k * z p + c)
    {g g' : α → Nat} {d d' : Nat}
    (s : Spans ps Z g) (n : ∀ z, z ∈ Z → Normal ps w g d z)
    (s' : Spans ps Z' g') (n' : ∀ z', z' ∈ Z' → Normal ps w g' d' z') :
    RelativePosition.Keeps ps (fun p => d' * g p) (fun p => d * g' p) :=
  unique s (spans_recount into s') n fun z m => match onto z m with
    | ⟨z', _, c, m', kpos, eq⟩ =>
      (normal_amount_unit ps w g' z d' kpos c).mp ((normal_congr_on eq).mp (n' z' m'))

/-- **The breeding value does not depend on the unit or origin of the normal-equation weight.** A
spanned solution for `w` at `d` and a spanned solution for `w` counted in a unit `k` times finer
from any origin at `d'`, the first scaled by `d' · k` and the second by `d`, keep every relative
position over the members. `NormalEquations.unique` after `normal_weight_unit`; no positivity. -/
theorem weight_recounted {ps : List α} {w : α → Nat} {Z : List (α → Nat)} {k c : Nat}
    {g g' : α → Nat} {d d' : Nat}
    (s : Spans ps Z g) (n : ∀ z, z ∈ Z → Normal ps w g d z)
    (s' : Spans ps Z g') (n' : ∀ z, z ∈ Z → Normal ps (fun p => k * w p + c) g' d' z) :
    RelativePosition.Keeps ps (fun p => d' * k * g p) (fun p => d * g' p) :=
  unique s s' n fun z m => (normal_weight_unit ps w g' z d' k c).mp (n' z m)

/-- **Whole coefficients are a fact about the unit.** "The normal equation of the amount has a
spanned solution at denominator one" is not meaningful even at the ratio rung: it holds of
`Mutation.holds` (the weight itself) and fails of the same amount in half units (`Halved`). -/
theorem whole_coefficients_not_meaningful :
    ¬ ScaleTypes.Meaningful ScaleTypes.RatioMove
      (fun z : Bool → Nat => ∃ g, Spans Halved.ps [z] g ∧ Normal Halved.ps Halved.w g 1 z) :=
  fun mean => Halved.needs_denominator.2
    ((mean (fun x => 2 * x) ⟨2, by decide, fun _ => rfl⟩ Mutation.holds).mpr
      ⟨Mutation.holds, spans_self (.head []), normal_self Halved.ps Halved.w Mutation.holds⟩)

/-- Two clearings of the same ratios read alike under every extensional statement meaningful at the
ratio rung. Near-definitional (three steps). -/
theorem clearings_agree {T : (α → Nat) → Prop}
    (mean : ScaleTypes.Meaningful ScaleTypes.RatioMove T) (ext : ScaleTypes.Extensional T)
    {φ φ' : α → Nat} {D D' : Nat} (pos : 0 < D) (pos' : 0 < D')
    (same : ∀ a, D' * φ a = D * φ' a) : T φ ↔ T φ' :=
  (mean (fun x => D' * x) ⟨D', pos', fun _ => rfl⟩ φ).symm.trans
    ((ext _ _ same).trans (mean (fun x => D * x) ⟨D, pos, fun _ => rfl⟩ φ'))

/-! ## The generations at a finer unit -/

/-- Generations with every amount counted in a unit `k` times finer from an origin `c` lower: the
spine's `Generations.withAmount`. -/
def recount (G : Generations α) (k c : Nat) : Generations α :=
  G.withAmount fun t p => k * G.amount t p + c

/-- Recounting the amounts leaves every family: the spine's `withAmount_family`. -/
theorem recount_family (G : Generations α) (k c : Nat) :
    ∀ t, (recount G k c).family t = G.family t :=
  Generations.withAmount_family G _

/-- And every generation's size. -/
theorem recount_size (G : Generations α) (k c t : Nat) : (recount G k c).size t = G.size t :=
  congrArg List.length (recount_family G k c t)

/-- The total moves by the unit and by the origin once for each member. -/
theorem recount_sum (G : Generations α) (k c t : Nat) :
    (recount G k c).sum t = k * G.sum t + G.size t * c := by
  show total ((recount G k c).family t) (fun p => k * G.amount t p + c) =
    k * total (G.family t) (G.amount t) + (G.family t).length * c
  rw [recount_family, total_add, total_mul, total_const]

/-- In a unit `k` times finer from a common origin, an excess is `k` times the excess. -/
theorem excess_moved (k c x y : Nat) : excess (k * x + c) (k * y + c) = k * excess x y :=
  UnitsOfSelection.excess_moved k c x y

/-- **Every term of Price's step is multiplied by the unit; the origin does not enter.** The
concordance, the discordance, and what transmission raised and lowered, at a step. -/
theorem recount_terms (G : Generations α) (k c t : Nat) :
    (recount G k c).concordAt t = k * G.concordAt t ∧
      (recount G k c).discordAt t = k * G.discordAt t ∧
      (recount G k c).raisedAt t = k * G.raisedAt t ∧
      (recount G k c).loweredAt t = k * G.loweredAt t := by
  change concord ((recount G k c).family t) _ _ = _ ∧ discord ((recount G k c).family t) _ _ = _ ∧
    raised ((recount G k c).family t) _ _ _ = _ ∧ lowered ((recount G k c).family t) _ _ _ = _
  rw [recount_family]
  have pair := covPair_moved (G.family t) (G.offspringNumber t) (G.amount t) k c
  exact ⟨congrArg Prod.fst pair, congrArg Prod.snd pair,
    UnitsOfSelection.transmission_affine (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)) k c⟩

/-- **So the step's balance, its rise and exact transmission are the same at every unit and
origin.** For a positive unit `k` and any origin `c`. -/
theorem recount_agree (G : Generations α) {k : Nat} (pos : 0 < k) (c t : Nat) :
    ((recount G k c).Balanced t ↔ G.Balanced t) ∧
      ((recount G k c).Raises t ↔ G.Raises t) ∧
      (Exact ((recount G k c).family t) ((recount G k c).kids t) ((recount G k c).amount t)
          ((recount G k c).amount (t + 1)) ↔
        Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1))) :=
  match recount_terms G k c t with
  | ⟨hc, hd, hr, hl⟩ =>
  have size := recount_size G k c t
  ⟨by
    show (recount G k c).size t * (recount G k c).loweredAt t + (recount G k c).discordAt t =
        (recount G k c).concordAt t + (recount G k c).size t * (recount G k c).raisedAt t ↔
      G.size t * G.loweredAt t + G.discordAt t = G.concordAt t + G.size t * G.raisedAt t
    rw [size, hc, hd, hr, hl, mul_turn (G.size t) k, mul_turn (G.size t) k]
    exact UnreadStandings.sum_eq_scaled pos _ _ _ _,
   by
    show (recount G k c).size t * (recount G k c).loweredAt t + (recount G k c).discordAt t <
        (recount G k c).concordAt t + (recount G k c).size t * (recount G k c).raisedAt t ↔
      G.size t * G.loweredAt t + G.discordAt t < G.concordAt t + G.size t * G.raisedAt t
    rw [size, hc, hd, hr, hl, mul_turn (G.size t) k, mul_turn (G.size t) k, ← Nat.left_distrib,
      ← Nat.left_distrib]
    exact UnreadStandings.lt_scaled pos _ _,
   by
    show (∀ p, p ∈ (recount G k c).family t → ∀ j, j ∈ G.kids t p →
        k * G.amount (t + 1) j + c = k * G.amount t p + c) ↔
      (∀ p, p ∈ G.family t → ∀ j, j ∈ G.kids t p → G.amount (t + 1) j = G.amount t p)
    rw [recount_family]
    exact ⟨fun h p m j mj => Nat.eq_of_mul_eq_mul_left pos (add_right_cancel c (h p m j mj)),
      fun h p m j mj => congrArg (k * · + c) (h p m j mj)⟩⟩

/-- **So whether the mean is kept or rises across a step is the same at every unit and origin.**
For a positive unit: `recount_agree` through the spine's `Generations.kept_step_iff`,
`rises_step_iff` at both countings. -/
theorem recount_means (G : Generations α) {k : Nat} (pos : 0 < k) (c t : Nat) :
    ((recount G k c).size (t + 1) * (recount G k c).sum t =
        (recount G k c).size t * (recount G k c).sum (t + 1) ↔
      G.size (t + 1) * G.sum t = G.size t * G.sum (t + 1)) ∧
    ((recount G k c).size (t + 1) * (recount G k c).sum t <
        (recount G k c).size t * (recount G k c).sum (t + 1) ↔
      G.size (t + 1) * G.sum t < G.size t * G.sum (t + 1)) :=
  match recount_agree G pos c t with
  | ⟨bal, rises, _⟩ =>
    ⟨(Generations.kept_step_iff (recount G k c) t).trans
        (bal.trans (Generations.kept_step_iff G t).symm),
     (Generations.rises_step_iff (recount G k c) t).trans
        (rises.trans (Generations.rises_step_iff G t).symm)⟩

end CovariationUnits
end Becoming
