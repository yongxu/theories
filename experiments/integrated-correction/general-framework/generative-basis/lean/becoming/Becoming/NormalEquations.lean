import Becoming.SelectionShift
import Becoming.UnreadStandings
import Becoming.CircleAggregation
import Becoming.UnitsOfSelection

/-!
# The normal equations: always solvable over the members; the breeding value unique, and least squares

For any finite list of members, natural carried amounts and natural weight `w`, there are a
positive denominator `d` and a natural value `g` such that the counted covariance of `g` with each
carried amount equals `d` times the covariance of `w` with it (`solvable`). Over the members,
`g` plus a constant and one natural combination equals another constant and natural combination
(`CombinationOn`, `Spans`). This represents coefficients of either sign. Moving the left constant
into `g` gives the one-constant form (`solvable_on`). If the list contains every element of the
type, the witness satisfies the spine's everywhere predicate `Breeding.Combination` (`solvable_listed`).

* **Construction.** On adjoining an amount to a list, solve for the weight and for the new amount
  on the old list. Subtract the fitted part of the new amount after scaling, with a constant to
  keep the residual natural on all members (`realize`). A flat residual has zero covariation with
  every weight, so the old solution suffices. Otherwise its positive spread supplies the factor
  in the new denominator (`solvable_step`). The construction covers empty lists, repeated members
  and dependent amounts.
* **Which value is determined.** The equations pass to every combination (`normal_combination`,
  `normal_spans`). In particular, a spanned solution satisfies Fisher's identity (`balance`), and
  a spanned amount orthogonal to all the carried amounts is constant over the members
  (`flat_of_orthogonal`). Two spanned solutions of all the normal equations keep all relative positions on the listed members when each is multiplied
  by the other's denominator (`unique`). At a fixed denominator with a spanned solution, a spanned
  candidate solves precisely when it keeps those positions (`solutions_iff`, including at zero).
  The invariance of the counted terms under a common shift is `PositionTerms.keeps_iff_terms`.
  `SpanNeeded` witnesses the span premise of uniqueness. `Collinear` gives two coefficient lists
  with different net coefficients for the same value.
* **Least squares.** The residual of a solution is orthogonal to every spanned amount
  (`residual_orthogonal`). Replacing a spanned solution by another spanned amount adds the spread
  of their difference to the residual spread (`least_squares`). At a denominator admitting a
  spanned solution, equality of residual spreads characterizes the solutions (`normal_iff_least`).
  The spreads of fit and residual sum to `d²` times the weight's spread (`whole_splits`).
  The fit accounts for the whole exactly when it keeps the positions of `d · w` (`whole_iff`),
  equivalently when `d · w` is spanned (`whole_iff_spans`), including at zero.
* **One amount.** For an amount `z` of spread `V`, write `c` and `δ` for its concordance and
  discordance with the weight. Where `V > 0`, the line with coefficients `c` and `δ` gives a
  fit at denominator `V` (`regression_line`, a case of `one_coefficient`). When `V = 0`, the
  line equation is degenerate. In the direction of the covariance, equality in
  `Reproduction.covariance_sq_le` holds precisely when `V · w` agrees with the line up to a
  constant over the members (`covariance_sq_eq_iff`, via the cross-added `covariance_eq_iff`).
  The equality criterion for the sum-form bound `Reproduction.additive_le` remains open.
* **Witnesses.** `Halved.needs_denominator` solves at two and rules out one.
  `Falling.needs_two_sides` rules out an empty negative list at every positive denominator.
  `Unbounded.no_everywhere_combination` solves over two members and rules out an everywhere
  combination on the same infinite type.
* **Across generations.** When the amount carried at time `t` is a spanned solution against
  offspring number and transmission is exact, the cross-multiplied response satisfies Fisher's
  equation (`response_spanned`); the mean never falls and rises exactly when the carried amount
  has positive spread (`response_rises_spanned`). At denominator zero that spread vanishes.

Reading: the flat-residual branch has the consistency role of the Fredholm alternative in
`DiscreteField.met_or_contradicts`. Wanted: a least denominator, closed-form coefficients and a
coefficient-uniqueness theorem under independence of the measured amounts. Integration note:
`covPair_combination_rel` adapts the spine's `Breeding.covPair_combination` proof to agreement
on members. `covPair_combination_on` gives its conclusion in the spine's signed-pair form.
-/

namespace Becoming
namespace NormalEquations

open SelectionTerm Reproduction Reproduction.Breeding

variable {α : Type}

/-! ## Two-sided combinations over the members -/

/-- A two-sided combination over the members of a list, with a constant on each side: at every
member, `g` with `C` and the combination of `neg` is `B` with the combination of `pos`. -/
def CombinationOn (ps : List α) (g : α → Nat) (B C : Nat)
    (pos neg : List ((α → Nat) × Nat)) : Prop :=
  ∀ p, p ∈ ps → g p + (C + combine neg p) = B + combine pos p

/-- Every amount of a coefficient list is among the carried amounts `Z`. -/
def Over (Z : List (α → Nat)) (L : List ((α → Nat) × Nat)) : Prop :=
  ∀ y, y ∈ L → y.1 ∈ Z

/-- `g` is, over the members, a two-sided combination of carried amounts of `Z` with natural
coefficients and a constant on each side. -/
def Spans (ps : List α) (Z : List (α → Nat)) (g : α → Nat) : Prop :=
  ∃ B C pos neg, Over Z pos ∧ Over Z neg ∧ CombinationOn ps g B C pos neg

/-- A coefficient list with every coefficient multiplied. -/
def smul (k : Nat) (L : List ((α → Nat) × Nat)) : List ((α → Nat) × Nat) :=
  L.map fun y => (y.1, k * y.2)

/-- The total of a coefficient list's coefficients. -/
def totalCoeff (L : List ((α → Nat) × Nat)) : Nat := total L fun y => y.2

/-- The spine's everywhere-combination is a combination over any members, with no constant on the
left. -/
theorem of_combination {ps : List α} {g : α → Nat} {B : Nat} {pos neg : List ((α → Nat) × Nat)}
    (comb : Combination g B pos neg) : CombinationOn ps g B 0 pos neg :=
  fun p _ => (congrArg (g p + ·) (Nat.zero_add _)).trans (comb p)

/-! ## Helpers: pairs -/

/-- Scaled by nothing, a pair is nothing. -/
theorem scale_zero (x : Nat × Nat) : scale 0 x = (0, 0) :=
  show (0 * x.1, 0 * x.2) = (0, 0) by rw [Nat.zero_mul, Nat.zero_mul]

/-- Scaling twice is scaling by the product. -/
theorem scale_mul (k m : Nat) (x : Nat × Nat) : scale k (scale m x) = scale (k * m) x :=
  show (k * (m * x.1), k * (m * x.2)) = (k * m * x.1, k * m * x.2) by
    rw [mul_assoc_nat k m x.1, mul_assoc_nat k m x.2]

/-- A pair is alike to nothing exactly where its two parts are equal. -/
theorem same_zero_iff {x : Nat × Nat} : Integers.Same x (0, 0) ↔ x.1 = x.2 :=
  ⟨fun h => Eq.trans (h : x.1 + 0 = 0 + x.2) (Nat.zero_add _),
    fun h => (show x.1 + 0 = 0 + x.2 from h.trans (Nat.zero_add _).symm)⟩

/-- Cancelling alike parts of two alike sums. `CircleAggregation.same_cancel_left` is its case
with the parts equal (up to `plus_comm`). -/
theorem same_cancel {x x' y y' : Nat × Nat}
    (sum : Integers.Same (Integers.plus x y) (Integers.plus x' y'))
    (part : Integers.Same y y') : Integers.Same x x' :=
  have s : x.1 + y.1 + (x'.2 + y'.2) = x'.1 + y'.1 + (x.2 + y.2) := sum
  have p : y.1 + y'.2 = y'.1 + y.2 := part
  add_right_cancel (y.1 + y'.2) (calc
    x.1 + x'.2 + (y.1 + y'.2) = x.1 + y.1 + (x'.2 + y'.2) := Nat.add_add_add_comm _ _ _ _
    _ = x'.1 + y'.1 + (x.2 + y.2) := s
    _ = x'.1 + x.2 + (y'.1 + y.2) := Nat.add_add_add_comm _ _ _ _
    _ = x'.1 + x.2 + (y.1 + y'.2) := congrArg (x'.1 + x.2 + ·) p.symm)

/-- A positive factor cancels from alike pairs: a call of `UnreadStandings.sum_eq_scaled`. -/
theorem same_of_scale {k : Nat} (pos : 0 < k) {x y : Nat × Nat}
    (same : Integers.Same (scale k x) (scale k y)) : Integers.Same x y :=
  (UnreadStandings.sum_eq_scaled pos x.1 y.2 y.1 x.2).mp same

/-- What is alike to a sum with a part alike to nothing is alike to the other part. -/
theorem same_drop {x y z : Nat × Nat} (same : Integers.Same x (Integers.plus y z))
    (zero : Integers.Same z (0, 0)) : Integers.Same x y :=
  have h : x.1 + (y.2 + z.2) = y.1 + z.1 + x.2 := same
  have hz : z.1 + 0 = 0 + z.2 := zero
  have hz' : z.1 = z.2 := hz.trans (Nat.zero_add _)
  add_right_cancel z.2 (calc
    x.1 + y.2 + z.2 = x.1 + (y.2 + z.2) := Nat.add_assoc _ _ _
    _ = y.1 + z.1 + x.2 := h
    _ = y.1 + x.2 + z.1 := Nat.add_right_comm _ _ _
    _ = y.1 + x.2 + z.2 := congrArg (y.1 + x.2 + ·) hz')

/-- A pair alike to nothing scales to a pair alike to nothing: `same_scale` with its target fixed
as `(0, 0)`, which the chains of `Integers.Same.trans` below need syntactically. -/
theorem scale_flat (k : Nat) {x : Nat × Nat} (zero : Integers.Same x (0, 0)) :
    Integers.Same (scale k x) (0, 0) :=
  same_scale k zero

/-! ## Helpers: the covariation pair -/

/-- The counted concordance is symmetric in its two readings. -/
theorem concord_symm (ps : List α) (f h : α → Nat) : concord ps f h = concord ps h f :=
  UnitsOfSelection.concord_comm ps f h

/-- And the discordance. -/
theorem discord_symm (ps : List α) (f h : α → Nat) : discord ps f h = discord ps h f :=
  UnitsOfSelection.discord_comm ps f h

/-- The covariation pair is symmetric in its two readings. -/
theorem covPair_symm (ps : List α) (f h : α → Nat) : covPair ps f h = covPair ps h f :=
  show (concord ps f h, discord ps f h) = (concord ps h f, discord ps h f) by
    rw [concord_symm ps f h, discord_symm ps f h]

/-- Read on itself an amount has its spread and no discordance. -/
theorem covPair_self (ps : List α) (r : α → Nat) : covPair ps r r = (concord ps r r, 0) :=
  show (concord ps r r, discord ps r r) = (concord ps r r, 0) by rw [discord_self]

/-- Amounts alike at every listed member have the same pair: both counted terms agree by the two-sided membership laws. -/
theorem covPair_congr_on (ps : List α) (f : α → Nat) {h h' : α → Nat}
    (agree : ∀ p, p ∈ ps → h p = h' p) : covPair ps f h = covPair ps f h' :=
  Prod.ext (UnitsOfSelection.concord_congr_on (fun _ _ => rfl) agree)
    (UnitsOfSelection.discord_congr_on (fun _ _ => rfl) agree)

/-- A common amount added to the amount leaves the pair (`SelectionShift`). -/
theorem covPair_shift (ps : List α) (f h : α → Nat) (c : Nat) :
    covPair ps f (fun p => h p + c) = covPair ps f h :=
  show (concord ps f (fun p => h p + c), discord ps f (fun p => h p + c)) =
      (concord ps f h, discord ps f h) by
    rw [SelectionShift.concord_shift_amount, SelectionShift.discord_shift_amount]

/-- A common amount added on the left of the amount leaves the pair. -/
theorem covPair_add_const (ps : List α) (f h : α → Nat) (c : Nat) :
    covPair ps f (fun p => c + h p) = covPair ps f h :=
  (covPair_congr ps f (h := fun p => c + h p) (h' := fun p => h p + c)
    (fun p => Nat.add_comm c (h p))).trans (covPair_shift ps f h c)

/-- Amounts that differ over the members by a common amount have the same pair. -/
theorem covPair_rel {ps : List α} {u v : α → Nat} {c c' : Nat}
    (rel : ∀ p, p ∈ ps → u p + c = c' + v p) (f : α → Nat) : covPair ps f u = covPair ps f v :=
  (covPair_shift ps f u c).symm.trans
    ((covPair_congr_on ps f (h := fun p => u p + c) (h' := fun p => c' + v p) rel).trans
      (covPair_add_const ps f v c'))

/-- The pair of a members-only relation `g + y = K + x`. -/
theorem cov_rel {ps : List α} {g x y : α → Nat} {K : Nat}
    (rel : ∀ p, p ∈ ps → g p + y p = K + x p) (f : α → Nat) :
    Integers.Same (Integers.plus (covPair ps f g) (covPair ps f y)) (covPair ps f x) :=
  (covPair_add ps f g y).symm.trans
    (Integers.Same.of_eq ((covPair_congr_on ps f (h := fun p => g p + y p)
      (h' := fun p => K + x p) rel).trans (covPair_add_const ps f x K)))

/-! ## Helpers: combinations -/

/-- The combination of two coefficient lists joined is the sum of their combinations. -/
theorem combine_append (L M : List ((α → Nat) × Nat)) (p : α) :
    combine (L ++ M) p = combine L p + combine M p :=
  show total (L ++ M) (fun z => z.2 * z.1 p) = total L (fun z => z.2 * z.1 p) +
      total M (fun z => z.2 * z.1 p) from total_append (fun z => z.2 * z.1 p) M L

/-- Multiplying every coefficient by `k` multiplies the combination by `k`. -/
theorem combine_smul (k : Nat) (L : List ((α → Nat) × Nat)) (p : α) :
    combine (smul k L) p = k * combine L p :=
  (total_map (fun y : (α → Nat) × Nat => (y.1, k * y.2)) (fun z => z.2 * z.1 p) L).trans
    ((total_congr (fun y => mul_assoc_nat k y.2 (y.1 p)) L).trans (total_mul k _ L))

/-- Two coefficient lists over `Z` joined are over `Z`. -/
theorem over_append {Z : List (α → Nat)} {L M : List ((α → Nat) × Nat)}
    (oL : Over Z L) (oM : Over Z M) : Over Z (L ++ M) :=
  fun y mem => match mem_append_cases mem with
    | .inl h => oL y h
    | .inr h => oM y h

/-- A coefficient list over `Z` with its coefficients multiplied is over `Z`. -/
theorem over_smul {Z : List (α → Nat)} (k : Nat) {L : List ((α → Nat) × Nat)}
    (o : Over Z L) : Over Z (smul k L) :=
  fun y mem =>
    match ListTests.mem_map_iff.mp (show y ∈ L.map (fun y => (y.1, k * y.2)) from mem) with
    | ⟨x, mx, e⟩ => by rw [← e]; exact o x mx

/-- **The covariance with a two-sided combination over the members.** For any weight, its pair
with the amount, with the combined pairs of `neg`, is alike to the combined pairs of `pos`; the two
constants do not enter. -/
theorem covPair_combination_rel {ps : List α} {g : α → Nat} {B C : Nat}
    {pos neg : List ((α → Nat) × Nat)} (comb : CombinationOn ps g B C pos neg) (f : α → Nat) :
    Integers.Same (Integers.plus (covPair ps f g) (combined ps f neg)) (combined ps f pos) :=
  (Integers.Same.add (Integers.Same.refl (covPair ps f g)) (covPair_combine ps f neg).symm).trans
    ((Integers.Same.of_eq (congrArg (Integers.plus (covPair ps f g))
        (covPair_add_const ps f (combine neg) C).symm)).trans
      ((covPair_add ps f g (fun p => C + combine neg p)).symm.trans
        (Integers.Same.of_eq ((covPair_congr_on ps f (h := fun p => g p + (C + combine neg p))
            (h' := fun p => B + combine pos p) comb).trans
          (covPair_add_const ps f (combine pos) B)) |>.trans (covPair_combine ps f pos))))

/-- `Breeding.covPair_combination` with the combination asked of the members only. -/
theorem covPair_combination_on {ps : List α} {g : α → Nat} {B C : Nat}
    {pos neg : List ((α → Nat) × Nat)} (comb : CombinationOn ps g B C pos neg) (f : α → Nat) :
    Integers.Same (covPair ps f g)
      (Integers.plus (combined ps f pos) (Integers.swap (combined ps f neg))) :=
  same_move (covPair_combination_rel comb f)

/-! ## Helpers: spans -/

/-- A carried amount is spanned by any list holding it. -/
theorem spans_self {ps : List α} {Z : List (α → Nat)} {z : α → Nat} (mem : z ∈ Z) :
    Spans ps Z z :=
  ⟨0, 0, [(z, 1)], [],
    ⟨fun y m => by rw [ListTests.mem_singleton_iff.mp m]; exact mem,
    (fun _ m => nomatch m),
    fun p _ => show z p = 0 + (1 * z p + 0) by rw [Nat.add_zero, Nat.one_mul, Nat.zero_add]⟩⟩

/-- What a list spans, a list holding all its amounts spans. -/
theorem spans_mono {ps : List α} {Z Z' : List (α → Nat)} (sub : ∀ z, z ∈ Z → z ∈ Z')
    {g : α → Nat} : Spans ps Z g → Spans ps Z' g
  | ⟨B, C, pos, neg, op, on, comb⟩ =>
    ⟨B, C, pos, neg, ⟨fun y m => sub _ (op y m), fun y m => sub _ (on y m), comb⟩⟩

/-- A multiple of a spanned amount is spanned. -/
theorem spans_smul {ps : List α} {Z : List (α → Nat)} (k : Nat) {g : α → Nat} :
    Spans ps Z g → Spans ps Z fun p => k * g p
  | ⟨B, C, pos, neg, op, on, comb⟩ =>
    ⟨k * B, k * C, smul k pos, smul k neg, ⟨over_smul k op, over_smul k on, fun p m => by
      show k * g p + (k * C + combine (smul k neg) p) = k * B + combine (smul k pos) p
      rw [combine_smul, combine_smul, ← Nat.left_distrib, ← Nat.left_distrib, ← Nat.left_distrib]
      exact congrArg (k * ·) (comb p m)⟩⟩

/-- The sum of two spanned amounts is spanned. -/
theorem spans_add {ps : List α} {Z : List (α → Nat)} {x y : α → Nat} :
    Spans ps Z x → Spans ps Z y → Spans ps Z fun p => x p + y p
  | ⟨Bx, Cx, px, nx, opx, onx, cx⟩, ⟨By, Cy, py, ny, opy, ony, cy⟩ =>
    ⟨Bx + By, Cx + Cy, px ++ py, nx ++ ny, ⟨over_append opx opy, over_append onx ony, fun p m => by
      show x p + y p + (Cx + Cy + combine (nx ++ ny) p) = Bx + By + combine (px ++ py) p
      rw [combine_append, combine_append, Nat.add_add_add_comm Cx Cy, Nat.add_add_add_comm (x p),
        Nat.add_add_add_comm Bx By, cx p m, cy p m]⟩⟩

/-- A step of arithmetic: from `g + y = K + x`, `x + cx = bx`, `y + cy = by` follows
`g + (cx + by) = K + bx + cy`. -/
theorem lin3 {g y K x cx bx cy b : Nat} (hg : g + y = K + x) (hx : x + cx = bx)
    (hy : y + cy = b) : g + (cx + b) = K + bx + cy := by
  rw [← hy, Nat.add_left_comm cx y cy, ← Nat.add_assoc g y, hg, ← hx, ← Nat.add_assoc (K + x),
    Nat.add_assoc K x cx]

/-- **What is related to spanned amounts by a members-only difference is spanned.** -/
theorem spans_rel {ps : List α} {Z : List (α → Nat)} {x y g : α → Nat} {K : Nat}
    (sx : Spans ps Z x) (sy : Spans ps Z y) (rel : ∀ p, p ∈ ps → g p + y p = K + x p) :
    Spans ps Z g :=
  match sx, sy with
  | ⟨Bx, Cx, px, nx, opx, onx, cx⟩, ⟨By, Cy, py, ny, opy, ony, cy⟩ =>
    ⟨K + (Bx + Cy), Cx + By, px ++ ny, nx ++ py, ⟨over_append opx ony, over_append onx opy,
      fun p m => by
        show g p + (Cx + By + combine (nx ++ py) p) = K + (Bx + Cy) + combine (px ++ ny) p
        have h := lin3 (rel p m) (cx p m) (cy p m)
        rw [combine_append, combine_append, Nat.add_add_add_comm Cx By, Nat.add_assoc K,
          Nat.add_add_add_comm Bx Cy, ← Nat.add_assoc K]
        exact h⟩⟩

/-- For every two amounts `x`, `y` there is a natural amount that, over the members, is `x − y`
with a constant. -/
theorem realize (ps : List α) (x y : α → Nat) :
    ∃ (g : α → Nat) (K : Nat), ∀ p, p ∈ ps → g p + y p = K + x p :=
  ⟨fun p => total ps y + x p - y p, total ps y, fun _ m =>
    Naturals.sub_add_cancel (Nat.le_trans (le_total_of_mem m) (Nat.le_add_right _ _))⟩

/-- A constant is spanned. -/
theorem spans_const (ps : List α) (Z : List (α → Nat)) (c : Nat) : Spans ps Z fun _ => c :=
  ⟨c, 0, [], [], ⟨(fun _ m => nomatch m), (fun _ m => nomatch m), fun _ _ => rfl⟩⟩

/-- **What is spanned is spanned in every relative position.** An amount that differs from a
spanned one by a common amount over the members (the spine's `RelativePosition.Keeps`) is
spanned. -/
theorem spans_keeps {Z : List (α → Nat)} {g g' : α → Nat} :
    ∀ {ps : List α}, RelativePosition.Keeps ps g g' → Spans ps Z g → Spans ps Z g'
  | [], _, _ => ⟨0, 0, [], [], ⟨(fun _ m => nomatch m), (fun _ m => nomatch m),
      fun _ m => nomatch m⟩⟩
  | p₀ :: rest, keeps, spans =>
    spans_rel spans (spans_const (p₀ :: rest) Z (g p₀)) fun p m =>
      (Nat.add_comm _ _).trans
        ((RelativePosition.keeps_iff_common.mp keeps p₀ p (.head rest) m).trans (Nat.add_comm _ _))

/-! ## Helpers: pairs, once more -/

/-- Where a pair with `(b, 0)` is alike to `(a, 0)`, the pair is alike to `(a, b)`. -/
theorem same_move_zero {x : Nat × Nat} {a b : Nat}
    (h : Integers.Same (Integers.plus x (b, 0)) (a, 0)) : Integers.Same x (a, b) :=
  have m : Integers.Same x (Integers.plus (a, 0) (Integers.swap (b, 0))) := same_move h
  show x.1 + b = a + x.2 from Eq.trans (congrArg (x.1 + ·) (Nat.zero_add b)).symm m

/-- The normal equation is, by unfolding, alike pairs: `g`'s pair with `z` and `d` times `w`'s.
An unfolding, kept as a named cast for the chains below. -/
theorem normal_same {ps : List α} {w g : α → Nat} {d : Nat} {z : α → Nat}
    (n : Normal ps w g d z) : Integers.Same (covPair ps g z) (scale d (covPair ps w z)) := n

/-- The normal equation, read with the amount in the weight's slot. -/
theorem normal_turned {ps : List α} {w g : α → Nat} {d : Nat} {z : α → Nat} :
    Normal ps w g d z ↔ Integers.Same (covPair ps z g) (scale d (covPair ps z w)) := by
  show Integers.Same (covPair ps g z) (scale d (covPair ps w z)) ↔ _
  rw [covPair_symm ps g z, covPair_symm ps w z]

/-- Any weight is normal to itself at denominator one. -/
theorem normal_self (ps : List α) (w z : α → Nat) : Normal ps w w 1 z :=
  show concord ps w z + 1 * discord ps w z = 1 * concord ps w z + discord ps w z by
    rw [Nat.one_mul, Nat.one_mul, Nat.add_comm]

/-! ## The normal equations pass to every combination -/

/-- **Linearity at the coefficient lists.** Where `g` meets the normal equation (denominator `d`,
weight `w`) of every amount a two-sided combination combines, it meets that of the combination,
whatever its constants. No premise on `g`, `d` or the list. -/
theorem normal_combination {ps : List α} {w g : α → Nat} {d : Nat} {h : α → Nat} {B C : Nat}
    {pos neg : List ((α → Nat) × Nat)} (comb : CombinationOn ps h B C pos neg)
    (normal : ∀ y, y ∈ pos ++ neg → Normal ps w g d y.1) : Normal ps w g d h :=
  have ng : ∀ L, (∀ y, y ∈ L → y ∈ pos ++ neg) →
      Integers.Same (combined ps g L) (scale d (combined ps w L)) :=
    fun L sub => combined_normal ps w g d L fun y m => normal y (sub y m)
  show Integers.Same (covPair ps g h) (scale d (covPair ps w h)) from
    same_cancel
      ((covPair_combination_rel comb g).trans ((ng pos fun _ m => List.mem_append_left neg m).trans
        ((same_scale d (covPair_combination_rel comb w)).symm.trans
          (Integers.Same.of_eq (scale_plus d _ _)))))
      (ng neg fun _ m => List.mem_append_right pos m)

/-- **Linearity: the normal equations pass to every combination.** Where `g` meets the normal
equation of every amount of `Z`, it meets that of every amount `Z` spans. A case of
`normal_combination`. -/
theorem normal_spans {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (normal : ∀ z, z ∈ Z → Normal ps w g d z) {h : α → Nat} (spans : Spans ps Z h) :
    Normal ps w g d h :=
  match spans with
  | ⟨_, _, _, _, ⟨op, on, comb⟩⟩ => normal_combination comb fun y m =>
    match mem_append_cases m with
    | .inl h => normal y.1 (op y h)
    | .inr h => normal y.1 (on y h)

/-- Covarying with no carried amount, an amount covaries with no combination of them. -/
theorem orth_spans {ps : List α} {Z : List (α → Nat)} {r : α → Nat}
    (orth : ∀ z, z ∈ Z → Integers.Same (covPair ps r z) (0, 0)) {h : α → Nat}
    (spans : Spans ps Z h) : Integers.Same (covPair ps r h) (0, 0) :=
  Eq.mp (congrArg (Integers.Same (covPair ps r h)) (scale_zero (covPair ps r h)))
    (normal_same (normal_spans (w := r) (g := r) (d := 0)
      (fun z m => Eq.mpr (congrArg (Integers.Same (covPair ps r z)) (scale_zero (covPair ps r z)))
        (orth z m)) spans))

/-- An amount uniform on the members covaries with nothing. -/
theorem flat_of_uniform {r : α → Nat} (f : α → Nat) :
    ∀ {ps : List α}, (∀ p q, p ∈ ps → q ∈ ps → r p = r q) → covPair ps f r = (0, 0)
  | [], _ => rfl
  | p₀ :: rest, uniform =>
    show (concord (p₀ :: rest) f r, discord (p₀ :: rest) f r) = (0, 0) by
      rw [concord_alike (fun p m => uniform p p₀ m (.head rest)) f,
        discord_alike (fun p m => uniform p p₀ m (.head rest)) f]

/-- An amount with no spread covaries with nothing. -/
theorem flat_of_spread_zero {ps : List α} {r : α → Nat} (zero : concord ps r r = 0)
    (f : α → Nat) : covPair ps f r = (0, 0) :=
  flat_of_uniform f ((concord_self_zero_iff ps r).mp zero)

/-! ## Existence -/

/-- The step of the induction: from a solution for the earlier amounts and the regression of the
new amount on them, a solution for all. -/
theorem solvable_step {ps : List α} {z w : α → Nat} {Z' : List (α → Nat)}
    {d' : Nat} {g' : α → Nat} (dpos : 0 < d') (sg : Spans ps Z' g')
    (ng : ∀ y, y ∈ Z' → Normal ps w g' d' y)
    {e : Nat} {h : α → Nat} (epos : 0 < e) (sh : Spans ps Z' h)
    (nh : ∀ y, y ∈ Z' → Normal ps z h e y) :
    ∃ d g, 0 < d ∧ Spans ps (z :: Z') g ∧ ∀ y, y ∈ z :: Z' → Normal ps w g d y :=
  have tail : ∀ y, y ∈ Z' → y ∈ z :: Z' := fun _ m => .tail z m
  match realize ps (fun p => e * z p) h with
  | ⟨r, _, rel⟩ =>
  have sr : Spans ps (z :: Z') r :=
    spans_rel (spans_smul e (spans_self (.head Z'))) (spans_mono tail sh) rel
  have R1 : ∀ f, Integers.Same (Integers.plus (covPair ps f r) (covPair ps f h))
      (scale e (covPair ps f z)) :=
    fun f => (cov_rel rel f).trans (Integers.Same.of_eq (covPair_mul ps f z e))
  have orthAmt : ∀ y, y ∈ Z' → Integers.Same (covPair ps y r) (0, 0) := fun y m =>
    same_cancel ((R1 y).trans ((normal_turned.mp (nh y m)).symm.trans (same_zero_plus _).symm))
      (Integers.Same.refl _)
  have orthW : ∀ y, y ∈ Z' → Integers.Same (covPair ps r y) (0, 0) := fun y m =>
    Eq.mpr (congrArg (fun x => Integers.Same x (0, 0)) (covPair_symm ps r y)) (orthAmt y m)
  match Nat.eq_zero_or_pos (concord ps r r) with
  | .inl zero =>
    have R1' : ∀ f, Integers.Same (covPair ps f h) (scale e (covPair ps f z)) := fun f =>
      (same_zero_plus _).symm.trans
        (Eq.mp (congrArg (fun x => Integers.Same (Integers.plus x (covPair ps f h))
          (scale e (covPair ps f z))) (flat_of_spread_zero zero f)) (R1 f))
    have nz : Normal ps w g' d' z := same_of_scale epos
      ((R1' g').symm.trans ((normal_same (normal_spans ng sh)).trans
        ((same_scale d' (R1' w)).trans (Integers.Same.of_eq (scale_scale d' e _)))))
    ⟨d', g', dpos, spans_mono tail sg, fun y m => match mem_cons_cases m with
      | .inl same => Eq.mpr (congrArg (Normal ps w g' d') same) nz
      | .inr m' => ng y m'⟩
  | .inr Dpos =>
    match realize ps (fun p => concord ps r r * g' p + d' * concord ps w r * r p)
        (fun p => d' * discord ps w r * r p) with
    | ⟨g, _, rel2⟩ =>
    have sgz : Spans ps (z :: Z') g :=
      spans_rel (spans_add (spans_smul _ (spans_mono tail sg)) (spans_smul _ sr))
        (spans_smul _ sr) rel2
    have R2 : ∀ f, Integers.Same
        (Integers.plus (covPair ps f g) (scale (d' * discord ps w r) (covPair ps f r)))
        (Integers.plus (scale (concord ps r r) (covPair ps f g'))
          (scale (d' * concord ps w r) (covPair ps f r))) := fun f =>
      (Integers.Same.of_eq (congrArg (Integers.plus (covPair ps f g))
          (covPair_mul ps f r (d' * discord ps w r)))).symm.trans
        ((cov_rel rel2 f).trans
          ((covPair_add ps f (fun p => concord ps r r * g' p)
              (fun p => d' * concord ps w r * r p)).trans
            (Integers.Same.of_eq (by rw [covPair_mul, covPair_mul]))))
    have nZ' : ∀ y, y ∈ Z' → Normal ps w g (concord ps r r * d') y := fun y m =>
      have a : Integers.Same (covPair ps y g) (scale (concord ps r r) (covPair ps y g')) :=
        same_cancel (R2 y)
          ((scale_flat _ (orthAmt y m)).trans (scale_flat _ (orthAmt y m)).symm)
      normal_turned.mpr (a.trans ((same_scale _ (normal_turned.mp (ng y m))).trans
        (Integers.Same.of_eq (scale_mul _ _ _))))
    have nr : Normal ps w g (concord ps r r * d') r :=
      have R' : Integers.Same
          (Integers.plus (covPair ps r g) (d' * discord ps w r * concord ps r r, 0))
          (Integers.plus (scale (concord ps r r) (covPair ps r g'))
            (d' * concord ps w r * concord ps r r, 0)) := by
        have h := R2 r
        rw [covPair_self] at h
        exact h
      have dropped : Integers.Same
          (Integers.plus (covPair ps r g) (d' * discord ps w r * concord ps r r, 0))
          (d' * concord ps w r * concord ps r r, 0) :=
        R'.trans ((Integers.Same.add (scale_flat _ (orth_spans orthW sg))
          (Integers.Same.refl _)).trans (same_zero_plus _))
      have moved := same_move_zero dropped
      have eq : ((d' * concord ps w r * concord ps r r, d' * discord ps w r * concord ps r r) :
          Nat × Nat) = scale (concord ps r r * d') (covPair ps r w) := by
        show (d' * concord ps w r * concord ps r r, d' * discord ps w r * concord ps r r) =
          (concord ps r r * d' * concord ps r w, concord ps r r * d' * discord ps r w)
        rw [concord_symm ps r w, discord_symm ps r w,
          Nat.mul_comm (d' * concord ps w r), Nat.mul_comm (d' * discord ps w r),
          ← mul_assoc_nat, ← mul_assoc_nat]
      normal_turned.mpr (moved.trans (Integers.Same.of_eq eq))
    have nhh : Normal ps w g (concord ps r r * d') h := normal_spans nZ' sh
    have nz : Normal ps w g (concord ps r r * d') z := same_of_scale epos
      ((R1 g).symm.trans ((Integers.Same.add (normal_same nr) (normal_same nhh)).trans
        ((Integers.Same.of_eq (scale_plus _ _ _).symm).trans
          ((same_scale _ (R1 w)).trans (Integers.Same.of_eq (scale_scale _ e _))))))
    ⟨concord ps r r * d', g, Nat.mul_pos Dpos dpos, sgz, fun y m => match mem_cons_cases m with
      | .inl same => Eq.mpr (congrArg (Normal ps w g _) same) nz
      | .inr m' => nZ' y m'⟩

/-- **The normal equations always have a solution.** For every list of members, every list of
carried amounts and every weight, there is a positive denominator `d` and an amount `g`, over the
members a two-sided combination of the carried amounts with natural coefficients and a constant on
each side (`Spans`), that meets the normal equation of every carried amount. No premise. -/
theorem solvable (ps : List α) :
    ∀ (Z : List (α → Nat)) (w : α → Nat),
      ∃ d g, 0 < d ∧ Spans ps Z g ∧ ∀ z, z ∈ Z → Normal ps w g d z
  | [], _ => ⟨1, fun _ => 0, Nat.one_pos, spans_const ps [] 0, fun _ m => nomatch m⟩
  | z :: Z', w => match solvable ps Z' w, solvable ps Z' z with
    | ⟨_, _, dpos, sg, ng⟩, ⟨_, _, epos, sh, nh⟩ => solvable_step dpos sg ng epos sh nh

/-- **In the spine's shape: no constant on the left.** For every list of members, carried amounts
and weight there are `0 < d` and an amount `g` with `g` and the combination of `neg` equal at every
member to a constant with the combination of `pos`, both lists over the carried amounts, meeting
every normal equation. From `solvable` with the left constant moved into the amount; the normal
equations do not see it (`SelectionShift.concord_shift`, `discord_shift`). -/
theorem solvable_on (ps : List α) (Z : List (α → Nat)) (w : α → Nat) :
    ∃ (d : Nat) (g : α → Nat) (B : Nat) (pos neg : List ((α → Nat) × Nat)),
      0 < d ∧ Over Z pos ∧ Over Z neg ∧ CombinationOn ps g B 0 pos neg ∧
        ∀ z, z ∈ Z → Normal ps w g d z :=
  match solvable ps Z w with
  | ⟨d, g, dpos, ⟨B, C, pos, neg, ⟨op, on, comb⟩⟩, normal⟩ =>
    ⟨d, fun p => g p + C, B, pos, neg, dpos, op, on,
      fun p m => by
        show g p + C + (0 + combine neg p) = B + combine pos p
        rw [Nat.zero_add, Nat.add_assoc]; exact comb p m,
      fun z m => by
        show concord ps (fun p => g p + C) z + d * discord ps w z =
          d * concord ps w z + discord ps (fun p => g p + C) z
        rw [SelectionShift.concord_shift ps g z C, SelectionShift.discord_shift ps g z C]
        exact normal z m⟩

/-- **The spine's own premise, met.** Where the list holds every element of the type (every finite
listed type, such as the spine's four kinds), there are `0 < d` and an amount `g` that is a
`Breeding.Combination` of the carried amounts, asked at every element, and meets every normal
equation. Argued application: the spine's `Breeding.breeding_balance` and `Breeding.additive_part_le` apply to it,
with the normal equations of `pos ++ neg` read off `Over` (an application, not stated here; the
identity is also `balance` of `solvable`'s solution on every list). -/
theorem solvable_listed {ps : List α} (all : ∀ p, p ∈ ps) (Z : List (α → Nat)) (w : α → Nat) :
    ∃ (d : Nat) (g : α → Nat) (B : Nat) (pos neg : List ((α → Nat) × Nat)),
      0 < d ∧ Over Z pos ∧ Over Z neg ∧ Combination g B pos neg ∧
        ∀ z, z ∈ Z → Normal ps w g d z :=
  match solvable_on ps Z w with
  | ⟨d, g, B, pos, neg, dpos, op, on, comb, normal⟩ =>
    ⟨d, g, B, pos, neg, dpos, op, on,
      fun p => (congrArg (g p + ·) (Nat.zero_add (combine neg p))).symm.trans (comb p (all p)),
      normal⟩

/-! ## Definiteness and uniqueness -/

/-- **A combination of the carried amounts that covaries with none of them does not vary** over
the members. No premise beyond the span. -/
theorem flat_of_orthogonal {ps : List α} {Z : List (α → Nat)} {r : α → Nat}
    (spans : Spans ps Z r) (orth : ∀ z, z ∈ Z → concord ps r z = discord ps r z) :
    ∀ p q, p ∈ ps → q ∈ ps → r p = r q :=
  have rr : concord ps r r = discord ps r r :=
    same_zero_iff.mp (orth_spans (fun z m => same_zero_iff.mpr (orth z m)) spans)
  (concord_self_zero_iff ps r).mp (rr.trans (discord_self ps r))

/-- Two relations to a common amount give the cross relation: the spine's
`PositionTerms.trade_of_balances` with the two balances turned. -/
theorem diff_of_common {r x₁ x₂ K y₁ y₂ : Nat} (h₁ : r + x₁ = K + y₁) (h₂ : r + x₂ = K + y₂) :
    y₁ + x₂ = y₂ + x₁ :=
  PositionTerms.trade_of_balances (x := y₂) (d := K) (t := x₂) (c := r) (x' := y₁) (d' := K)
    (t' := x₁) (c' := r)
    ((Nat.add_comm _ _).trans (h₂.symm.trans (Nat.add_comm _ _)))
    ((Nat.add_comm _ _).trans (h₁.symm.trans (Nat.add_comm _ _))) rfl rfl

/-- `RelativePosition.Keeps` read the other way. -/
theorem keeps_symm {ps : List α} {a b : α → Nat} (keeps : RelativePosition.Keeps ps a b) :
    RelativePosition.Keeps ps b a :=
  RelativePosition.keeps_iff_common.mpr fun p q mp mq =>
    (Nat.add_comm _ _).trans ((RelativePosition.keeps_iff_common.mp keeps q p mq mp).trans
      (Nat.add_comm _ _))

/-- **A residual is flat exactly where the two amounts keep every relative position.** Where, over
the members, `e` is `x − g` with a constant, `e` does not vary exactly where `x` and `g` differ by
a constant (`RelativePosition.Keeps`). -/
theorem rel_flat_iff {ps : List α} {e g x : α → Nat} {K : Nat}
    (rel : ∀ p, p ∈ ps → e p + g p = K + x p) :
    (∀ p q, p ∈ ps → q ∈ ps → e p = e q) ↔ RelativePosition.Keeps ps x g :=
  ⟨fun flat => RelativePosition.keeps_iff_common.mpr fun p q mp mq =>
      diff_of_common (rel p mp) ((congrArg (· + g q) (flat p q mp mq)).trans (rel q mq)),
   fun keeps =>
    have common := RelativePosition.keeps_iff_common.mp keeps
    fun p q mp mq => add_right_cancel (x p + g q) (calc
      e p + (x p + g q) = e p + (x q + g p) := congrArg (e p + ·) (common p q mp mq)
      _ = e p + g p + x q := by rw [Nat.add_comm (x q), Nat.add_assoc]
      _ = K + x p + x q := congrArg (· + x q) (rel p mp)
      _ = K + x q + x p := Nat.add_right_comm _ _ _
      _ = e q + g q + x p := congrArg (· + x p) (rel q mq).symm
      _ = e q + (x p + g q) := by rw [Nat.add_assoc, Nat.add_comm (g q)])⟩

/-- **The breeding value is unique.** Two spanned solutions of the normal equations of every
carried amount, each scaled by the other's denominator, keep every relative position over the
members (`RelativePosition.Keeps`): divided through, one amount up to a constant. No positivity. -/
theorem unique {ps : List α} {w : α → Nat} {Z : List (α → Nat)} {g₁ g₂ : α → Nat}
    {d₁ d₂ : Nat} (s₁ : Spans ps Z g₁) (s₂ : Spans ps Z g₂)
    (n₁ : ∀ z, z ∈ Z → Normal ps w g₁ d₁ z) (n₂ : ∀ z, z ∈ Z → Normal ps w g₂ d₂ z) :
    RelativePosition.Keeps ps (fun p => d₂ * g₁ p) (fun p => d₁ * g₂ p) :=
  match realize ps (fun p => d₂ * g₁ p) (fun p => d₁ * g₂ p) with
  | ⟨r, _, rel⟩ =>
  have sr : Spans ps Z r := spans_rel (spans_smul d₂ s₁) (spans_smul d₁ s₂) rel
  have orth : ∀ z, z ∈ Z → concord ps r z = discord ps r z := fun z m =>
    have a : Integers.Same (Integers.plus (covPair ps z r) (scale d₁ (covPair ps z g₂)))
        (scale d₂ (covPair ps z g₁)) := by
      have h := cov_rel rel z
      rw [covPair_mul, covPair_mul] at h
      exact h
    have b : Integers.Same
        (Integers.plus (covPair ps z r) (scale d₁ (scale d₂ (covPair ps z w))))
        (Integers.plus (0, 0) (scale d₁ (scale d₂ (covPair ps z w)))) :=
      (Integers.Same.add (Integers.Same.refl _)
          (same_scale d₁ (normal_turned.mp (n₂ z m)))).symm.trans
        (a.trans ((same_scale d₂ (normal_turned.mp (n₁ z m))).trans
          ((Integers.Same.of_eq (scale_scale d₂ d₁ _)).trans (same_zero_plus _).symm)))
    same_zero_iff.mp (Eq.mpr (congrArg (fun x => Integers.Same x (0, 0)) (covPair_symm ps r z))
      (same_cancel b (Integers.Same.refl _)))
  (rel_flat_iff rel).mp (flat_of_orthogonal sr orth)

/-- The normal equation reads the value only up to a constant: the spine's
`PositionTerms.same_terms_of_keeps` at the amount. -/
theorem normal_keeps {ps : List α} {w g g' : α → Nat} {d : Nat} {z : α → Nat}
    (keeps : RelativePosition.Keeps ps g g') (n : Normal ps w g d z) : Normal ps w g' d z := by
  have h := PositionTerms.same_terms_of_keeps keeps z
  show concord ps g' z + d * discord ps w z = d * concord ps w z + discord ps g' z
  rw [← h.1, ← h.2]; exact n

/-- At denominator zero the normal equation says that the value does not covary with the amount. -/
theorem normal_zero {ps : List α} {w g z : α → Nat} (n : Normal ps w g 0 z) :
    concord ps g z = discord ps g z :=
  same_zero_iff.mp (Eq.mp (congrArg (Integers.Same (covPair ps g z)) (scale_zero (covPair ps w z)))
    (normal_same n))

/-- Two amounts that do not vary over the members keep every relative position. -/
theorem keeps_of_flat {ps : List α} {a b : α → Nat}
    (fa : ∀ p q, p ∈ ps → q ∈ ps → a p = a q) (fb : ∀ p q, p ∈ ps → q ∈ ps → b p = b q) :
    RelativePosition.Keeps ps a b :=
  RelativePosition.keeps_iff_common.mpr fun p q mp mq => by
    rw [fa p q mp mq, fb q p mq mp]

/-- **The spanned solutions at a denominator are exactly one amount up to a constant.** Let `g` be
a spanned solution of the normal equations of `Z` at `d` and `h` any spanned amount. Then `h` meets
every normal equation of `Z` at `d` exactly where `h` keeps every relative position of `g` over the
members. No positivity: for `0 < d` by `unique` with `d` cancelled; at `d = 0` both are flat
(`flat_of_orthogonal`), and flat amounts keep positions. Backward, `normal_keeps`; with
`spans_keeps`, what keeps the positions of a spanned solution is a spanned solution. -/
theorem solutions_iff {ps : List α} {w g h : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z) (other : Spans ps Z h) :
    (∀ z, z ∈ Z → Normal ps w h d z) ↔ RelativePosition.Keeps ps g h :=
  ⟨fun nh => match d, normal, nh with
    | 0, normal, nh => keeps_of_flat
        (flat_of_orthogonal spans fun z m => normal_zero (normal z m))
        (flat_of_orthogonal other fun z m => normal_zero (nh z m))
    | d' + 1, normal, nh =>
      have k := RelativePosition.keeps_iff_common.mp (unique spans other normal nh)
      RelativePosition.keeps_iff_common.mpr fun p q mp mq =>
        Nat.eq_of_mul_eq_mul_left (Nat.succ_pos d')
          ((Nat.left_distrib (d' + 1) _ _).trans
            ((k p q mp mq).trans (Nat.left_distrib (d' + 1) _ _).symm)),
   fun keeps z m => normal_keeps keeps (normal z m)⟩

/-- The normal equation of an amount read on itself is Fisher's identity for it. An unfolding with
`discord_self`. -/
theorem balance_of_normal {ps : List α} {w g : α → Nat} {d : Nat} (h : Normal ps w g d g) :
    d * concord ps w g = d * discord ps w g + concord ps g g :=
  have h2 : d * concord ps w g + 0 = concord ps g g + d * discord ps w g :=
    (congrArg (d * concord ps w g + ·) (discord_self ps g)).symm.trans
      (h : concord ps g g + d * discord ps w g = d * concord ps w g + discord ps g g).symm
  h2.trans (Nat.add_comm _ _)

/-- **Fisher's identity for every spanned solution.** `d` times the concordance of `w` with `g`
is `d` times their discordance with `g`'s spread. A case of `normal_spans` at `h := g`. -/
theorem balance {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z) :
    d * concord ps w g = d * discord ps w g + concord ps g g :=
  balance_of_normal (normal_spans normal spans)

/-! ## One carried amount in full -/

/-- Over one amount, the combined pairs are the pair times the total coefficient. -/
theorem combined_single (ps : List α) (f : α → Nat) {z : α → Nat} :
    ∀ {L : List ((α → Nat) × Nat)}, Over [z] L →
      combined ps f L = scale (totalCoeff L) (covPair ps f z)
  | [], _ => show ((0 : Nat), (0 : Nat)) = (0 * concord ps f z, 0 * discord ps f z) by
      rw [Nat.zero_mul, Nat.zero_mul]
  | y :: L, o => by
    have e : y.1 = z := ListTests.mem_singleton_iff.mp (o y (.head L))
    have ih := combined_single ps f (L := L) (fun x m => o x (.tail y m))
    have i1 : (total L fun x => x.2 * concord ps f x.1) = totalCoeff L * concord ps f z :=
      congrArg Prod.fst ih
    have i2 : (total L fun x => x.2 * discord ps f x.1) = totalCoeff L * discord ps f z :=
      congrArg Prod.snd ih
    show (y.2 * concord ps f y.1 + total L (fun x => x.2 * concord ps f x.1),
        y.2 * discord ps f y.1 + total L (fun x => x.2 * discord ps f x.1)) =
      ((y.2 + totalCoeff L) * concord ps f z, (y.2 + totalCoeff L) * discord ps f z)
    rw [e, i1, i2, add_mul_split, add_mul_split]

/-- Over one amount, the combination at a member is the total coefficient times the amount. -/
theorem combine_single {z : α → Nat} (p : α) :
    ∀ {L : List ((α → Nat) × Nat)}, Over [z] L → combine L p = totalCoeff L * z p
  | [], _ => (Nat.zero_mul _).symm
  | y :: L, o => by
    have e : y.1 = z := ListTests.mem_singleton_iff.mp (o y (.head L))
    have ih := combine_single p (L := L) (fun x m => o x (.tail y m))
    show y.2 * y.1 p + combine L p = (y.2 + totalCoeff L) * z p
    rw [e, ih, add_mul_split]

/-- **One carried amount: the net coefficient.** A two-sided combination of one amount meets its
normal equation exactly where its net coefficient times the amount's spread is `d` times the
covariance: the total coefficient of `pos` times the spread, with `d` times the discordance, is
that of `neg` times the spread with `d` times the concordance. -/
theorem one_coefficient {ps : List α} {w g z : α → Nat} {B C : Nat}
    {pos neg : List ((α → Nat) × Nat)} (overPos : Over [z] pos) (overNeg : Over [z] neg)
    (comb : CombinationOn ps g B C pos neg) (d : Nat) :
    Normal ps w g d z ↔
      totalCoeff pos * concord ps z z + d * discord ps w z =
        totalCoeff neg * concord ps z z + d * concord ps w z :=
  have b : Integers.Same (Integers.plus (covPair ps z g) (totalCoeff neg * concord ps z z, 0))
      (totalCoeff pos * concord ps z z, 0) := by
    have h := covPair_combination_rel comb z
    rw [combined_single ps z overNeg, combined_single ps z overPos, covPair_self] at h
    exact h
  have c := same_move_zero b
  ⟨fun n => by
      have s : totalCoeff pos * concord ps z z + d * discord ps z w =
          d * concord ps z w + totalCoeff neg * concord ps z z :=
        Integers.Same.trans c.symm (normal_turned.mp n)
      rw [discord_symm ps z w, concord_symm ps z w, Nat.add_comm (d * concord ps w z)] at s
      exact s,
   fun eq => normal_turned.mpr (c.trans (by
      show totalCoeff pos * concord ps z z + d * discord ps z w =
        d * concord ps z w + totalCoeff neg * concord ps z z
      rw [discord_symm ps z w, concord_symm ps z w, Nat.add_comm (d * concord ps w z)]
      exact eq))⟩

/-- A one-entry coefficient list over its own amount. -/
theorem over_single (z : α → Nat) (c : Nat) : Over [z] [(z, c)] :=
  fun y m => by rw [ListTests.mem_singleton_iff.mp m]; exact .head []

/-- The line `c · z − δ · z` with a constant, from its members-only relation, as a combination. -/
theorem line_comb {ps : List α} {g z : α → Nat} {c δ K : Nat}
    (rel : ∀ p, p ∈ ps → g p + δ * z p = K + c * z p) :
    CombinationOn ps g K 0 [(z, c)] [(z, δ)] :=
  fun p m => by
    show g p + (0 + (δ * z p + 0)) = K + (c * z p + 0)
    rw [Nat.add_zero, Nat.add_zero, Nat.zero_add]; exact rel p m

/-- The line through one amount with the covariance's two parts as coefficients meets its normal
equation at the amount's spread as denominator: `one_coefficient` with both totals one entry. -/
theorem line_normal {ps : List α} {w z g : α → Nat} {K : Nat}
    (comb : CombinationOn ps g K 0 [(z, concord ps w z)] [(z, discord ps w z)]) :
    Normal ps w g (concord ps z z) z :=
  (one_coefficient (over_single z _) (over_single z _) comb (concord ps z z)).mpr (by
    show concord ps w z * concord ps z z + concord ps z z * discord ps w z =
      discord ps w z * concord ps z z + concord ps z z * concord ps w z
    rw [Nat.mul_comm (concord ps w z) (concord ps z z),
      Nat.mul_comm (discord ps w z) (concord ps z z)]
    exact Nat.add_comm _ _)

/-- **The regression line.** For one carried amount the normal equation has a solution with the
amount's spread as denominator and the covariance's two parts as the two coefficients (`pos` the
concordance, `neg` the discordance). Where the amount does not vary the denominator is `0` and the
statement says nothing. -/
theorem regression_line (ps : List α) (w z : α → Nat) :
    ∃ (g : α → Nat) (B : Nat), CombinationOn ps g B 0 [(z, concord ps w z)] [(z, discord ps w z)] ∧
      Normal ps w g (concord ps z z) z :=
  match realize ps (fun p => concord ps w z * z p) (fun p => discord ps w z * z p) with
  | ⟨g, K, rel⟩ => ⟨g, K, line_comb rel, line_normal (line_comb rel)⟩

/-! ## Least squares: the division of the spread -/

/-- Every weight and every amount have a residual: over the members, `d · w − g` with a
constant. Near-definitional; it is here so that the residual laws are not vacuous. -/
theorem residual_exists (ps : List α) (w g : α → Nat) (d : Nat) :
    ∃ (e : α → Nat) (K : Nat), ∀ p, p ∈ ps → e p + g p = K + d * w p :=
  realize ps (fun p => d * w p) g

/-- **The residual of a solution covaries with no combination of the carried amounts.** Where `g`
meets the normal equations of `Z` (denominator `d`) and `e` is `d · w − g` over the members with
a constant, `e` covaries with every amount spanned by `Z` not at all. `g` need not be spanned. -/
theorem residual_orthogonal {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (normal : ∀ z, z ∈ Z → Normal ps w g d z)
    {e : α → Nat} {K : Nat} (res : ∀ p, p ∈ ps → e p + g p = K + d * w p)
    {h : α → Nat} (spans : Spans ps Z h) : concord ps e h = discord ps e h :=
  have a : Integers.Same (Integers.plus (covPair ps h e) (covPair ps h g))
      (scale d (covPair ps h w)) :=
    (cov_rel res h).trans (Integers.Same.of_eq (covPair_mul ps h w d))
  have b : Integers.Same (Integers.plus (covPair ps h e) (covPair ps h g))
      (Integers.plus (0, 0) (covPair ps h g)) :=
    a.trans ((normal_turned.mp (normal_spans normal spans)).symm.trans (same_zero_plus _).symm)
  same_zero_iff.mp (Eq.mpr (congrArg (fun x => Integers.Same x (0, 0)) (covPair_symm ps e h))
    (same_cancel b (Integers.Same.refl _)))

/-- Pythagoras on pairs: an amount whose pair with every weight is the sum of those of two
amounts that do not covary has their spreads added. -/
theorem spread_of_split {ps : List α} {u x y : α → Nat}
    (split : ∀ f, Integers.Same (covPair ps f u) (Integers.plus (covPair ps f x) (covPair ps f y)))
    (orth : concord ps x y = discord ps x y) :
    concord ps u u = concord ps x x + concord ps y y :=
  have oxy : Integers.Same (covPair ps x y) (0, 0) := same_zero_iff.mpr orth
  have oyx : Integers.Same (covPair ps y x) (0, 0) :=
    Eq.mpr (congrArg (fun v => Integers.Same v (0, 0)) (covPair_symm ps y x)) oxy
  have ux : Integers.Same (covPair ps u x) (covPair ps x x) :=
    Eq.mpr (congrArg (fun v => Integers.Same v (covPair ps x x)) (covPair_symm ps u x))
      (same_drop (split x) oxy)
  have uy : Integers.Same (covPair ps u y) (covPair ps y y) :=
    Eq.mpr (congrArg (fun v => Integers.Same v (covPair ps y y)) (covPair_symm ps u y))
      (same_drop ((split y).trans (Integers.Same.of_eq (CircleAggregation.plus_comm _ _))) oyx)
  have t : Integers.Same (covPair ps u u) (Integers.plus (covPair ps x x) (covPair ps y y)) :=
    (split u).trans (Integers.Same.add ux uy)
  by
    rw [covPair_self, covPair_self, covPair_self] at t
    have t' : concord ps u u + (0 + 0) = concord ps x x + concord ps y y + 0 := t
    exact t'

/-- **Pythagoras, counted.** Amounts that do not covary add their spreads: where, over the members,
`u` is `x + y` up to constants on both sides and `x` covaries with `y` not at all, the spread of `u`
is the spread of `x` with the spread of `y`. -/
theorem spread_add {ps : List α} {u x y : α → Nat} {c c' : Nat}
    (rel : ∀ p, p ∈ ps → u p + c = c' + (x p + y p))
    (orth : concord ps x y = discord ps x y) :
    concord ps u u = concord ps x x + concord ps y y :=
  spread_of_split (fun f => (Integers.Same.of_eq (covPair_rel (v := fun p => x p + y p) rel f)).trans
    (covPair_add ps f x y)) orth

/-- **Least squares, exactly.** Let `g` be spanned by `Z` and meet the normal equations of `Z`
(denominator `d`), and `h` be any other amount spanned by `Z`. Let `e` be what `g` leaves of
`d · w`, `e'` what `h` leaves of it, and `δ` the difference `g − h`, each over the members up to a
constant. Then the spread of `e'` is the spread of `e` with the spread of `δ`: among all two-sided
combinations of the carried amounts the breeding value leaves the least of `d · w`, and every other
leaves more by the spread of its difference from it. The converse at the same `d` is
`normal_iff_least`: a spanned amount meets the normal equations at `d` exactly where it leaves as
little of `d · w` as a solution does. -/
theorem least_squares {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z)
    {h : α → Nat} (other : Spans ps Z h)
    {e e' δ : α → Nat} {K K' K₁ : Nat}
    (res : ∀ p, p ∈ ps → e p + g p = K + d * w p)
    (res' : ∀ p, p ∈ ps → e' p + h p = K' + d * w p)
    (diff : ∀ p, p ∈ ps → δ p + h p = K₁ + g p) :
    concord ps e' e' = concord ps e e + concord ps δ δ :=
  spread_of_split (fun f =>
      same_cancel ((cov_rel res' f).trans ((cov_rel res f).symm.trans
        ((Integers.Same.add (Integers.Same.refl _) (cov_rel diff f).symm).trans
          (Integers.Same.of_eq (CircleAggregation.plus_assoc _ _ _).symm))))
        (Integers.Same.refl (covPair ps f h)))
    (residual_orthogonal normal res (spans_rel spans other diff))

/-- The spread of `d · w` is `d²` times the spread of `w`. -/
theorem concord_scaled_self (ps : List α) (w : α → Nat) (d : Nat) :
    concord ps (fun p => d * w p) (fun p => d * w p) = d * d * concord ps w w :=
  congrArg Prod.fst (UnitsOfSelection.covPair_affine (ps := ps) (w := w) (a := w)
    (e := d) (d := d) (M := 0) (M' := 0) (fun _ _ => rfl) (fun _ _ => rfl))

/-- **The whole spread divides into the breeding value's and the residual's.** Where `g` is
spanned by `Z` and meets the normal equations of `Z`, and `e` is `d · w − g` over the members with
a constant, the spread of `g` with the spread of `e` is `d²` times the spread of `w`. The case of
`least_squares` against the constant combination. -/
theorem whole_splits {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z)
    {e : α → Nat} {K : Nat} (res : ∀ p, p ∈ ps → e p + g p = K + d * w p) :
    concord ps g g + concord ps e e = d * d * concord ps w w :=
  have ls := least_squares spans normal (spans_const ps Z 0) (e' := fun p => d * w p) (K' := 0)
    (δ := g) (K₁ := 0) res (fun _ _ => (Nat.zero_add _).symm) (fun _ _ => (Nat.zero_add _).symm)
  (Nat.add_comm _ _).trans (ls.symm.trans (concord_scaled_self ps w d))

/-- **Keeping every relative position of `d · w`, an amount has `d²` times its spread.** Any `g`
that differs from `d · w` by a constant over the members; no premise. The direction of `whole_iff`
that needs neither span nor normal equations. -/
theorem keeps_whole {ps : List α} {w g : α → Nat} {d : Nat}
    (keeps : RelativePosition.Keeps ps (fun p => d * w p) g) :
    concord ps g g = d * d * concord ps w w :=
  have h := fun a => PositionTerms.same_terms_of_keeps keeps a
  (h g).1.symm.trans ((concord_symm ps _ g).trans
    ((h fun p => d * w p).1.symm.trans (concord_scaled_self ps w d)))

/-- **The additive part is the whole exactly where `d · w` and the breeding value differ by a
constant over the members.** For a spanned solution `g` of the normal equations of `Z`, the spread
of `g` is `d²` times that of `w` exactly where `d · w` and `g` keep every relative position over the
members. The span and the normal equations are used only from left to right (`keeps_whole`). -/
theorem whole_iff {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z) :
    concord ps g g = d * d * concord ps w w ↔
      RelativePosition.Keeps ps (fun p => d * w p) g :=
  match residual_exists ps w g d with
  | ⟨e, _, res⟩ =>
  have split := whole_splits spans normal res
  ⟨fun eq =>
    have zero : concord ps e e = 0 :=
      Naturals.add_left_cancel (k := concord ps g g)
        (split.trans (eq.symm.trans (Nat.add_zero _).symm))
    (rel_flat_iff res).mp ((concord_self_zero_iff ps e).mp zero),
   keeps_whole⟩

/-- **The additive part is the whole exactly where `d · w` is spanned.** For a spanned solution `g`,
at any denominator: forward by `whole_iff` and `spans_keeps`; backward because `d · w` meets every
normal equation at `d`, so `solutions_iff` makes it keep the positions of `g`. At `d = 0` both sides
hold. -/
theorem whole_iff_spans {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z) :
    concord ps g g = d * d * concord ps w w ↔ Spans ps Z fun p => d * w p :=
  ⟨fun eq => spans_keeps (keeps_symm ((whole_iff spans normal).mp eq)) spans,
   fun sw => (whole_iff spans normal).mpr (keeps_symm ((solutions_iff spans normal sw).mp
     fun z _ => normal_turned.mpr (Integers.Same.of_eq (covPair_mul ps z w d))))⟩

/-- **Least squares, the equality case.** A spanned amount `h` leaves of `d · w` exactly as little as
a spanned solution `g` exactly where `h` keeps every relative position of `g`: the fit is unique up
to a constant. -/
theorem least_iff {ps : List α} {w g : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z)
    {h : α → Nat} (other : Spans ps Z h) {e e' : α → Nat} {K K' : Nat}
    (res : ∀ p, p ∈ ps → e p + g p = K + d * w p)
    (res' : ∀ p, p ∈ ps → e' p + h p = K' + d * w p) :
    concord ps e' e' = concord ps e e ↔ RelativePosition.Keeps ps g h :=
  match realize ps g h with
  | ⟨δ, _, diff⟩ =>
  have ls := least_squares spans normal other res res' diff
  have zero_iff : concord ps e' e' = concord ps e e ↔ concord ps δ δ = 0 :=
    ⟨fun eq => Naturals.add_left_cancel (k := concord ps e e)
        (ls.symm.trans (eq.trans (Nat.add_zero _).symm)),
     fun z => ls.trans ((congrArg (concord ps e e + ·) z).trans (Nat.add_zero _))⟩
  zero_iff.trans ((concord_self_zero_iff ps δ).trans (rel_flat_iff diff))

/-- **The normal equations are the conditions of least squares.** Where a spanned solution `g` of
the normal equations of `Z` at `d` exists (as `solvable` gives at some `0 < d`), a spanned amount
`h` meets every normal equation of `Z` at `d` exactly where it leaves of `d · w` as little as `g`
does (`e`, `e'` what `g`, `h` leave, each up to a constant over the members), that is, by
`least_squares`, the least that any spanned amount leaves. `solutions_iff` with `least_iff`. -/
theorem normal_iff_least {ps : List α} {w g h : α → Nat} {d : Nat} {Z : List (α → Nat)}
    (spans : Spans ps Z g) (normal : ∀ z, z ∈ Z → Normal ps w g d z) (other : Spans ps Z h)
    {e e' : α → Nat} {K K' : Nat}
    (res : ∀ p, p ∈ ps → e p + g p = K + d * w p)
    (res' : ∀ p, p ∈ ps → e' p + h p = K' + d * w p) :
    (∀ z, z ∈ Z → Normal ps w h d z) ↔ concord ps e' e' = concord ps e e :=
  (solutions_iff spans normal other).trans (least_iff spans normal other res res').symm

/-! ## Over generations -/

/-- **The step Fisher's fundamental theorem takes from Fisher's identity.** For exact transmission
across a step, Fisher's identity for the amount at `t` (with offspring number as the weight and
denominator `d`) gives `d` times the size times the next total as `d` times the next size times the
total with the amount's spread. Argued integration: the spine's `Breeding.response` uses this step after
`Breeding.breeding_balance` (`PROPOSED-EDITS.md` 12). -/
theorem response_of_balance {G : Generations α} {t d : Nat}
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (bal : d * G.concordAt t =
      d * G.discordAt t + concord (G.family t) (G.amount t) (G.amount t)) :
    d * (G.size t * G.sum (t + 1)) =
      d * (G.size (t + 1) * G.sum t) + concord (G.family t) (G.amount t) (G.amount t) := by
  have step := G.mean_step t
  unfold SelectionTerm.Generations.raisedAt SelectionTerm.Generations.loweredAt at step
  rw [raised_exact exact, lowered_exact exact, Nat.mul_zero, Nat.zero_add, Nat.add_zero] at step
  exact add_right_cancel _ (calc
    d * (G.size t * G.sum (t + 1)) + d * G.discordAt t
        = d * (G.size (t + 1) * G.sum t + G.concordAt t) :=
          (Nat.left_distrib d _ _).symm.trans
            (congrArg (d * ·) (step.trans
              (congrArg (G.size (t + 1) * G.sum t + ·) (Nat.add_zero (G.concordAt t)))))
    _ = d * (G.size (t + 1) * G.sum t) +
          (d * G.discordAt t + concord (G.family t) (G.amount t) (G.amount t)) := by
        rw [Nat.left_distrib]; exact congrArg (_ + ·) bal
    _ = d * (G.size (t + 1) * G.sum t) + concord (G.family t) (G.amount t) (G.amount t) +
          d * G.discordAt t := by
        rw [Nat.add_assoc, Nat.add_comm (d * G.discordAt t)])

/-- **Fisher's fundamental theorem for a spanned breeding value.** Read the amount at `t` as a
spanned solution of the normal equations against offspring number, transmitted exactly: the spine's
`Breeding.response` with the combination asked over the members only. -/
theorem response_spanned {G : Generations α} {t : Nat} {d : Nat} {Z : List (α → Nat)}
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (spans : Spans (G.family t) Z (G.amount t))
    (normal : ∀ z, z ∈ Z → Normal (G.family t) (G.offspringNumber t) (G.amount t) d z) :
    d * (G.size t * G.sum (t + 1)) =
      d * (G.size (t + 1) * G.sum t) + concord (G.family t) (G.amount t) (G.amount t) :=
  response_of_balance exact (balance spans normal)

/-- The step from the response equation to the direction of the mean, stated once: where `d · X`
is `d · Y` with `s` and `0 < d`, `Y ≤ X`, strictly exactly where `0 < s`. The last four lines of
the spine's `Breeding.response_rises_iff` (`PROPOSED-EDITS.md` item 12). -/
theorem rises_of_response {d X Y s : Nat} (positive : 0 < d) (same : d * X + 0 = d * Y + s) :
    Y ≤ X ∧ (Y < X ↔ 0 < s) :=
  ⟨le_of_mul_le_mul positive (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq same.symm)),
    ⟨fun lt => (lt_iff_of_balance same).mp (Nat.mul_lt_mul_of_pos_left lt positive),
      fun pos => Naturals.lt_of_mul_lt_mul_left ((lt_iff_of_balance same).mpr pos)⟩⟩

/-- Under exact transmission, Fisher's identity implies that the mean never falls and rises
exactly when the amount varies on the members. At denominator zero the identity forces zero spread,
hence zero concordance and discordance with offspring number. The identity then holds at one,
where the response equation determines the direction of the mean. -/
theorem response_rises_of_balance {G : Generations α} {t : Nat} {d : Nat}
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (bal : d * G.concordAt t =
      d * G.discordAt t + concord (G.family t) (G.amount t) (G.amount t)) :
    G.size (t + 1) * G.sum t ≤ G.size t * G.sum (t + 1) ∧
      (G.size (t + 1) * G.sum t < G.size t * G.sum (t + 1) ↔
        0 < concord (G.family t) (G.amount t) (G.amount t)) :=
  match d, bal with
  | d' + 1, bal => rises_of_response (Nat.succ_pos d') (response_of_balance exact bal)
  | 0, bal =>
    have zero : concord (G.family t) (G.amount t) (G.amount t) = 0 := by
      rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add] at bal
      exact bal.symm
    have flat := flat_of_spread_zero zero (G.offspringNumber t)
    have c0 : G.concordAt t = 0 := congrArg Prod.fst flat
    have d0 : G.discordAt t = 0 := congrArg Prod.snd flat
    have bal1 : 1 * G.concordAt t =
        1 * G.discordAt t + concord (G.family t) (G.amount t) (G.amount t) := by
      rw [c0, d0, zero]
    rises_of_response Nat.one_pos (response_of_balance exact bal1)

/-- For an exactly transmitted spanned solution, the mean never falls, and rises precisely
when its spread is positive, at any denominator. -/
theorem response_rises_spanned {G : Generations α} {t : Nat} {d : Nat} {Z : List (α → Nat)}
    (exact : Exact (G.family t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (spans : Spans (G.family t) Z (G.amount t))
    (normal : ∀ z, z ∈ Z → Normal (G.family t) (G.offspringNumber t) (G.amount t) d z) :
    G.size (t + 1) * G.sum t ≤ G.size t * G.sum (t + 1) ∧
      (G.size (t + 1) * G.sum t < G.size t * G.sum (t + 1) ↔
        0 < concord (G.family t) (G.amount t) (G.amount t)) :=
  response_rises_of_balance exact (balance spans normal)

/-! ## Witnesses -/

/-- No four times a natural is two more than four times a natural. -/
theorem not_four (P N : Nat) (h : P * 4 = N * 4 + 2) : False :=
  match Nat.lt_or_ge P (N + 1) with
  | .inl lt => absurd (Nat.le_trans (Nat.le_of_eq h.symm)
      (Nat.mul_le_mul_right 4 (Nat.le_of_lt_succ lt)))
      (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos 1)))
  | .inr ge =>
    have h2 : N * 4 + 4 ≤ N * 4 + 2 := Nat.le_trans (Nat.le_of_eq (Nat.succ_mul N 4).symm)
      (Nat.le_trans (Nat.mul_le_mul_right 4 ge) (Nat.le_of_eq h))
    absurd (Naturals.le_of_add_le_add_left h2) (by decide)

namespace Halved

/-- Two members. -/
def ps : List Bool := [false, true]

/-- Offspring number: one where the amount is held. -/
def w : Bool → Nat := Mutation.holds

/-- The amount, counted in half units: two where held. -/
def z (p : Bool) : Nat := 2 * Mutation.holds p

/-- **A denominator is needed.** With the amount in half units the amount itself is a spanned
solution at denominator two, and no amount spanned by it solves the normal equation at
denominator one: by `one_coefficient`, four times one total coefficient would be two more than
four times another. -/
theorem needs_denominator :
    (Spans ps [z] z ∧ Normal ps w z 2 z) ∧ ¬ ∃ g, Spans ps [z] g ∧ Normal ps w g 1 z :=
  ⟨⟨spans_self (.head []), (rfl : 4 + 2 * 0 = 2 * 2 + 0)⟩,
   fun ⟨_, ⟨_, _, pos, neg, ⟨op, on, comb⟩⟩, n⟩ =>
    have eq : totalCoeff pos * 4 + 1 * 0 = totalCoeff neg * 4 + 1 * 2 :=
      (one_coefficient op on comb 1).mp n
    not_four (totalCoeff pos) (totalCoeff neg) eq⟩

end Halved

namespace Falling

/-- Two members. -/
def ps : List Bool := [false, true]

/-- The amount: one where held. -/
def z : Bool → Nat := Mutation.holds

/-- Offspring number falls with the amount: one where it is not held. -/
def w (p : Bool) : Nat := Mutation.holds (!p)

/-- **Two sides are needed.** Offspring number is itself a combination of the amount with its
coefficient on the `neg` side, normal at denominator one; and no combination with an empty `neg`
side meets the normal equation at a positive denominator (by `one_coefficient`, its total
coefficient with the denominator would be nothing). -/
theorem needs_two_sides :
    (CombinationOn ps w 1 0 [] [(z, 1)] ∧ Normal ps w w 1 z) ∧
      ¬ ∃ (d : Nat) (g : Bool → Nat) (B C : Nat) (pos : List ((Bool → Nat) × Nat)),
        0 < d ∧ Over [z] pos ∧ CombinationOn ps g B C pos [] ∧ Normal ps w g d z :=
  ⟨⟨fun p m => match p, m with
      | _, .head _ => rfl
      | _, .tail _ (.head _) => rfl
      | _, .tail _ (.tail _ m) => (nomatch m),
    normal_self ps w z⟩,
   fun ⟨d, _, _, _, pos, dpos, op, comb, n⟩ =>
    have eq : totalCoeff pos * 1 + d * 1 = 0 * 1 + d * 0 :=
      (one_coefficient (neg := []) op (fun _ m => nomatch m) comb d).mp n
    absurd (Nat.le_trans (Nat.le_of_eq (Nat.mul_one d).symm)
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq))) (Nat.not_le_of_gt dpos)⟩

end Falling

namespace Unbounded

/-- Two members of an infinite type. -/
def ps : List Nat := [0, 1]

/-- The amount: the member itself. -/
def z (p : Nat) : Nat := p

/-- Offspring number: one at `0`, none from `1` on. -/
def w (p : Nat) : Nat := 1 - p

/-- **Asked at every element of an infinite type, a solution need not exist.** No combination of
the amount in the spine's sense (`Breeding.Combination`, asked at every `p : Nat`), with both
coefficient lists over the amount, meets its normal equation at a positive denominator: by
`one_coefficient` the `neg` total is the `pos` total with the denominator, and at `B + 1` the
combination would put `d * (B + 1)` at most `B`. Over the members a solution exists, in the spine's
shape: offspring number itself, the amount on the `neg` side, at denominator one (the first half;
`Falling` is the same numbers). -/
theorem no_everywhere_combination :
    (CombinationOn ps w 1 0 [] [(z, 1)] ∧ Normal ps w w 1 z) ∧
    ¬ ∃ (d : Nat) (g : Nat → Nat) (B : Nat) (pos neg : List ((Nat → Nat) × Nat)),
      0 < d ∧ Over [z] pos ∧ Over [z] neg ∧ Combination g B pos neg ∧ Normal ps w g d z :=
  ⟨⟨fun p m => match p, m with
      | _, .head _ => rfl
      | _, .tail _ (.head _) => rfl
      | _, .tail _ (.tail _ m) => (nomatch m),
    normal_self ps w z⟩,
  fun ⟨d, g, B, pos, neg, dpos, op, on, comb, n⟩ =>
    have eq : totalCoeff pos * 1 + d * 1 = totalCoeff neg * 1 + d * 0 :=
      (one_coefficient (ps := ps) op on (of_combination comb) d).mp n
    have e2 : totalCoeff pos + d = totalCoeff neg := by
      rw [Nat.mul_one, Nat.mul_one, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at eq
      exact eq
    have at0 : g (B + 1) + d * (B + 1) + totalCoeff pos * (B + 1) = B + totalCoeff pos * (B + 1) := by
      have h := comb (B + 1)
      rw [combine_single (B + 1) on, combine_single (B + 1) op, ← e2, add_mul_split,
        Nat.add_comm (totalCoeff pos * z (B + 1)), ← Nat.add_assoc] at h
      exact h
    have core : g (B + 1) + d * (B + 1) = B := add_right_cancel _ at0
    have le : d * (B + 1) ≤ B := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq core)
    match d, dpos, le with
    | d' + 1, _, le => absurd (Nat.le_trans (Nat.le_trans (Nat.le_add_left (B + 1) (d' * (B + 1)))
        (Nat.le_of_eq (Nat.succ_mul d' (B + 1)).symm)) le) (Nat.not_succ_le_self B)⟩

end Unbounded

namespace Collinear

open Additive

/-- The sum of the two carried amounts. -/
def both (p : Bool × Bool) : Nat := first p + second p

/-- Three carried amounts, the third the sum of the other two. -/
def Z : List (Bool × Bool → Nat) := [first, second, both]

/-- **The coefficients need not be unique.** Over the spine's four kinds, the spine's breeding value
`Additive.value` meets the normal equations of all three amounts at denominator one, and is a
combination with no constants both of `first` once and `second` twice and of `second` once and
`both` once: two combinations of one value, the net coefficient of `first` one in the first and
none in the second. -/
theorem two_solutions :
    (∀ z, z ∈ Z → Normal kinds number value 1 z) ∧
      CombinationOn kinds value 0 0 [(first, 1), (second, 2)] [] ∧
      CombinationOn kinds value 0 0 [(second, 1), (both, 1)] [] :=
  ⟨fun z (m : z ∈ [first, second, both]) => match z, m with
      | _, .head _ => (rfl : 5 + 1 * 1 = 1 * 5 + 1)
      | _, .tail _ (.head _) => (rfl : 8 + 1 * 0 = 1 * 8 + 0)
      | _, .tail _ (.tail _ (.head _)) => (rfl : 12 + 1 * 0 = 1 * 12 + 0)
      | _, .tail _ (.tail _ (.tail _ m)) => (nomatch m),
   fun p _ => (Nat.zero_add (value p)).symm,
   fun p (m : p ∈ [(false, false), (false, true), (true, false), (true, true)]) => match p, m with
      | _, .head _ => rfl
      | _, .tail _ (.head _) => rfl
      | _, .tail _ (.tail _ (.head _)) => rfl
      | _, .tail _ (.tail _ (.tail _ (.head _))) => rfl
      | _, .tail _ (.tail _ (.tail _ (.tail _ m))) => nomatch m⟩

end Collinear

namespace SpanNeeded

open Additive

/-- **The premise "spanned" of `unique` is needed.** On the spine's `Interaction`, offspring number
meets both normal equations at denominator one (as every weight does), the spine's value is spanned
and meets them at denominator four, and the two, each scaled by the other's denominator, do not keep
every relative position: at `(true, true)` against `(true, false)`, six against four. -/
theorem span_needed :
    (∀ z, z ∈ [first, second] → Normal kinds Interaction.number Interaction.number 1 z) ∧
      Spans kinds [first, second] Interaction.value ∧
      (∀ z, z ∈ [first, second] → Normal kinds Interaction.number Interaction.value 4 z) ∧
      ¬ RelativePosition.Keeps kinds (fun p => 4 * Interaction.number p)
          (fun p => 1 * Interaction.value p) :=
  ⟨fun z _ => normal_self _ _ z,
   ⟨0, 0, Interaction.amounts, [],
     ⟨fun y (m : y ∈ [(first, 2), (second, 2)]) => match y, m with
        | _, .head _ => .head _
        | _, .tail _ (.head _) => .tail _ (.head _)
        | _, .tail _ (.tail _ m) => (nomatch m),
      (fun _ m => nomatch m), fun p _ => (Nat.zero_add (Interaction.value p)).symm⟩⟩,
   fun z m => match z, m with
     | _, .head _ => (rfl : 8 + 4 * 0 = 4 * 2 + 0)
     | _, .tail _ (.head _) => (rfl : 8 + 4 * 0 = 4 * 2 + 0)
     | _, .tail _ (.tail _ m) => (nomatch m),
   fun keeps => absurd (RelativePosition.keeps_iff_common.mp keeps (true, true) (true, false)
      (show (true, true) ∈ [(false, false), (false, true), (true, false), (true, true)] from
        .tail _ (.tail _ (.tail _ (.head _))))
      (show (true, false) ∈ [(false, false), (false, true), (true, false), (true, true)] from
        .tail _ (.tail _ (.head _)))) (by decide)⟩

/-- So the product of two amounts is not a two-sided combination of them over the four kinds. -/
theorem number_not_spanned : ¬ Spans kinds [first, second] Interaction.number := fun s =>
  span_needed.2.2.2 (unique s span_needed.2.1 span_needed.1 span_needed.2.2.1)

end SpanNeeded

/-! ## One carried amount: equality in the spine's `Reproduction.covariance_sq_le` -/

/-- A step of arithmetic for `covariance_eq_iff`: with two members related to a common constant,
the cross relation of the line is the cross relation of its two terms. -/
theorem line_pos {A B gp gq δp δq cp cq K : Nat} (hp : gp + δp = K + cp)
    (hq : gq + δq = K + cq) : A + gq = B + gp ↔ A + (cq + δp) = B + (cp + δq) :=
  have eqA : A + gq + (δq + δp) = K + (A + (cq + δp)) := by
    rw [← Nat.add_assoc (A + gq) δq δp, Nat.add_assoc A gq δq, hq, Nat.add_left_comm A K cq,
      Nat.add_assoc K (A + cq) δp, Nat.add_assoc A cq δp]
  have eqB : B + gp + (δq + δp) = K + (B + (cp + δq)) := by
    rw [Nat.add_comm δq δp, ← Nat.add_assoc (B + gp) δp δq, Nat.add_assoc B gp δp, hp,
      Nat.add_left_comm B K cp, Nat.add_assoc K (B + cp) δq, Nat.add_assoc B cp δq]
  ⟨fun h => Naturals.add_left_cancel (eqA.symm.trans ((congrArg (· + (δq + δp)) h).trans eqB)),
   fun h => add_right_cancel (δq + δp) (eqA.trans ((congrArg (K + ·) h).trans eqB.symm))⟩

/-- **One carried amount: the squared covariance is the product of the spreads exactly where
offspring number lies on the regression line.** With `c`, `δ` the concordance and discordance of
`w` with `z` and `V`, `W` the spreads of `z` and `w`: `c² + δ² = V · W + 2cδ` (divided through, the
squared covariance is the product of the variances) exactly where `V · w` and `c · z − δ · z`
differ by a constant over the members. No premise. The truncated-difference form in each
direction of the covariance is `covariance_sq_eq_iff`. -/
theorem covariance_eq_iff (ps : List α) (w z : α → Nat) :
    concord ps w z * concord ps w z + discord ps w z * discord ps w z =
        concord ps z z * concord ps w w + 2 * (concord ps w z * discord ps w z) ↔
      ∀ p q, p ∈ ps → q ∈ ps →
        concord ps z z * w p + (concord ps w z * z q + discord ps w z * z p) =
          concord ps z z * w q + (concord ps w z * z p + discord ps w z * z q) :=
  match Nat.eq_zero_or_pos (concord ps z z) with
  | .inl zero =>
    have flat := flat_of_spread_zero zero w
    have c0 : concord ps w z = 0 := congrArg Prod.fst flat
    have d0 : discord ps w z = 0 := congrArg Prod.snd flat
    by
      rw [c0, d0, zero]
      exact ⟨fun _ p q _ _ => by
          rw [Nat.zero_mul (w p), Nat.zero_mul (w q), Nat.zero_mul (z p), Nat.zero_mul (z q)],
        fun _ => by rw [Nat.zero_mul (concord ps w w)]⟩
  | .inr Vpos =>
    match realize ps (fun p => concord ps w z * z p) (fun p => discord ps w z * z p) with
    | ⟨g, K, rel⟩ =>
    have spans : Spans ps [z] g := ⟨K, 0, [(z, concord ps w z)], [(z, discord ps w z)],
      ⟨over_single z _, over_single z _, line_comb rel⟩⟩
    have n := line_normal (line_comb rel)
    have normal : ∀ y, y ∈ [z] → Normal ps w g (concord ps z z) y := fun y m => by
      rw [ListTests.mem_singleton_iff.mp m]; exact n
    have content : concord ps g g + discord ps w z * (concord ps z z * concord ps w z) +
        concord ps w z * (concord ps z z * discord ps w z) =
        concord ps w z * (concord ps z z * concord ps w z) +
          (0 + discord ps w z * (concord ps z z * discord ps w z)) := by
      have h1 := cov_rel rel g
      rw [covPair_mul, covPair_mul, covPair_self] at h1
      exact (Integers.Same.add (Integers.Same.refl _) (same_scale _ (normal_same n))).symm.trans
        (h1.trans (same_scale _ (normal_same n)))
    have cross : concord ps z z * (2 * (concord ps w z * discord ps w z)) =
        discord ps w z * (concord ps z z * concord ps w z) +
          concord ps w z * (concord ps z z * discord ps w z) := by
      rw [Nat.two_mul, Nat.left_distrib, mul_turn (discord ps w z), mul_turn (concord ps w z),
        Nat.mul_comm (discord ps w z) (concord ps w z)]
    have left : concord ps z z * (concord ps w z * concord ps w z + discord ps w z * discord ps w z) =
        concord ps g g + (discord ps w z * (concord ps z z * concord ps w z) +
          concord ps w z * (concord ps z z * discord ps w z)) := by
      rw [Nat.left_distrib, mul_turn (concord ps z z) (concord ps w z),
        mul_turn (concord ps z z) (discord ps w z), ← Nat.add_assoc]
      rw [Nat.zero_add] at content
      exact content.symm
    have right : concord ps z z * (concord ps z z * concord ps w w +
        2 * (concord ps w z * discord ps w z)) =
        concord ps z z * concord ps z z * concord ps w w +
          (discord ps w z * (concord ps z z * concord ps w z) +
            concord ps w z * (concord ps z z * discord ps w z)) := by
      rw [Nat.left_distrib, cross, mul_assoc_nat]
    have whole := whole_iff spans normal
    have scaled : (concord ps w z * concord ps w z + discord ps w z * discord ps w z =
          concord ps z z * concord ps w w + 2 * (concord ps w z * discord ps w z)) ↔
        concord ps z z * (concord ps w z * concord ps w z + discord ps w z * discord ps w z) =
          concord ps z z * (concord ps z z * concord ps w w +
            2 * (concord ps w z * discord ps w z)) :=
      ⟨fun eq => congrArg (concord ps z z * ·) eq, fun eq => Nat.eq_of_mul_eq_mul_left Vpos eq⟩
    have spread : (concord ps z z * (concord ps w z * concord ps w z +
          discord ps w z * discord ps w z) =
          concord ps z z * (concord ps z z * concord ps w w +
            2 * (concord ps w z * discord ps w z))) ↔
        concord ps g g = concord ps z z * concord ps z z * concord ps w w := by
      rw [left, right]
      exact ⟨fun h => add_right_cancel _ h, fun h => congrArg (· + _) h⟩
    scaled.trans (spread.trans (whole.trans (RelativePosition.keeps_iff_common.trans
      ⟨fun h p q mp mq => (line_pos (rel p mp) (rel q mq)).mp (h p q mp mq),
       fun h p q mp mq => (line_pos (rel p mp) (rel q mq)).mpr (h p q mp mq)⟩)))

/-- Arithmetic for `covariance_sq_eq_iff`: `(a + b)² + a² = b² + 2(a + b)a`. -/
theorem sq_split (a b : Nat) : (a + b) * (a + b) + a * a = b * b + 2 * ((a + b) * a) := by
  rw [Nat.two_mul, Nat.left_distrib (a + b) a b, add_mul_split a b a, add_mul_split a b b,
    Nat.mul_comm b a]
  calc a * a + a * b + (a * b + b * b) + a * a
      = (a * a + a * b) + (a * b + b * b + a * a) := Nat.add_assoc _ _ _
    _ = (a * a + a * b) + (b * b + (a * a + a * b)) := by
        rw [Nat.add_comm (a * b) (b * b), Nat.add_assoc (b * b) (a * b) (a * a),
          Nat.add_comm (a * b) (a * a)]
    _ = b * b + ((a * a + a * b) + (a * a + a * b)) := Nat.add_left_comm _ _ _

/-- Arithmetic for `covariance_sq_eq_iff`: where `s` is `e` and `c² + δ² = e² + 2cδ`, `s² = W · V`
exactly where `c² + δ² = V · W + 2cδ`. -/
theorem sq_eq_iff_of_split {s e c δ V W : Nat} (sub : s = e)
    (split : c * c + δ * δ = e * e + 2 * (c * δ)) :
    s * s = W * V ↔ c * c + δ * δ = V * W + 2 * (c * δ) := by
  rw [sub, split, Nat.mul_comm W V]
  exact ⟨fun h => congrArg (· + 2 * (c * δ)) h, fun h => add_right_cancel _ h⟩

/-- **Equality in the spine's `Reproduction.covariance_sq_le`, for one amount: exactly on the
regression line.** Where the concordance `c` of `w` with `z` is at least the discordance `δ`, the
squared covariance `(c − δ)²` is the product `W · V` of the spreads (the first conjunct of
`covariance_sq_le` with equality) exactly where `V · w` and `c · z − δ · z` differ by a constant over
the members; where `δ` is at least `c`, the same of `(δ − c)²` (the second conjunct). Each by
`covariance_eq_iff`, since `c² + δ²` is the square of the difference with `2cδ`. The direction
premise is the one that makes the truncated difference the covariance. -/
theorem covariance_sq_eq_iff (ps : List α) (w z : α → Nat) :
    (discord ps w z ≤ concord ps w z →
      ((concord ps w z - discord ps w z) * (concord ps w z - discord ps w z) =
          concord ps w w * concord ps z z ↔
        ∀ p q, p ∈ ps → q ∈ ps →
          concord ps z z * w p + (concord ps w z * z q + discord ps w z * z p) =
            concord ps z z * w q + (concord ps w z * z p + discord ps w z * z q))) ∧
    (concord ps w z ≤ discord ps w z →
      ((discord ps w z - concord ps w z) * (discord ps w z - concord ps w z) =
          concord ps w w * concord ps z z ↔
        ∀ p q, p ∈ ps → q ∈ ps →
          concord ps z z * w p + (concord ps w z * z q + discord ps w z * z p) =
            concord ps z z * w q + (concord ps w z * z p + discord ps w z * z q))) :=
  ⟨fun le => match le_dest le with
    | ⟨e, ce⟩ =>
      have split : concord ps w z * concord ps w z + discord ps w z * discord ps w z =
          e * e + 2 * (concord ps w z * discord ps w z) := by
        rw [ce]; exact sq_split (discord ps w z) e
      (sq_eq_iff_of_split ((congrArg (· - discord ps w z) ce).trans
        (Naturals.add_sub_cancel_left _ _)) split).trans (covariance_eq_iff ps w z),
   fun le => match le_dest le with
    | ⟨e, de⟩ =>
      have split : concord ps w z * concord ps w z + discord ps w z * discord ps w z =
          e * e + 2 * (concord ps w z * discord ps w z) := by
        rw [de, Nat.mul_comm (concord ps w z) (concord ps w z + e)]
        exact (Nat.add_comm _ _).trans (sq_split (concord ps w z) e)
      (sq_eq_iff_of_split ((congrArg (· - concord ps w z) de).trans
        (Naturals.add_sub_cancel_left _ _)) split).trans (covariance_eq_iff ps w z)⟩

end NormalEquations
end Becoming
