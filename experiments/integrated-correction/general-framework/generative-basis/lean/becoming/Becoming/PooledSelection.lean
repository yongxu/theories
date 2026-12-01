import Becoming.PooledShares
import Becoming.SelectionLevels

/-!
# Pooled selection: the reversal in rates, read through the division of selection

`Becoming.SelectionTerm` states the selection term of a family in counting form (concordance less
discordance of offspring number and amount, `SelectionTerm.covariation`), and
`Becoming.SelectionLevels` divides it, for groups of any sizes, into selection within the groups and
among their means (`SelectionLevels.levels_sized`, `rises_iff_sized`). `Becoming.PooledShares`
states when a comparison of shares made stratum by stratum survives pooling. This module joins the
two by proof term, for an amount that is one at a carrier and nothing at the others.

* **The selection term of a binary amount is a comparison of mean offspring.** Read each member's
  offspring as its weight; the carriers' offspring over their number is the carriers' mean share
  (`meanShare`). Where every member is a carrier or an other (`a p + b p = 1`), the others' number
  times the carriers' offspring, with discordance, is the others' offspring times the carriers'
  number, with concordance (`meanShare_balance`, from `SelectionTerm.covariation`). So the whole
  selects for carrying exactly where the others' mean lies strictly below the carriers'
  (`selects_for_iff_above`), and does not select for it exactly where the carriers' mean is at most
  the others' (`not_for_iff_not_above`). This is the binary form of `SelectionTerm.exceeds_iff`.
* **Selection against within the groups and for in the whole forces selection among the means**,
  for groups of any sizes and any amount (`SelectionLevels.among_for_of_rises_sized`, through
  `SelectionLevels.rises_iff_sized`): with `n` a positive common multiple of the groups' sizes,
  where the groups' own terms, each by its factor, do not go for the amount and the whole selects
  for it, the term of the groups' means selects for it. At factor one with groups of `m` members
  each, the term of the means is `m` times `m` times the term among the groups
  (`SelectionLevels.means_by_one`), so the two select alike (`SelectionLevels.means_lt_iff_among`);
  the stock `SelectionLevels.among_for_of_rises` (equal sizes) is its case at factor one, with
  `SelectionLevels.within_by_one`, the size zero being vacuous. The rate form below calls the
  sized law.
* **Every group not for, the whole for: the means term for.** The whole's mean share is the pool of
  the groups' (`meanShare_whole`). Where in every group the carriers' mean is at most the others',
  and in the whole it lies strictly above (the reversal lies between each group and the whole), the
  term of the groups' means selects for carrying (`reversal_forces_among_means`): the binary rate
  form of `SelectionLevels.among_for_of_rises_sized`, through `not_for_iff_not_above` in each group
  and `selects_for_iff_above` in the whole. The data of the stock witness
  `SelectionLevels.AmongWins` meet its premises, so there the order among the groups, which the
  stock evaluates, is forced (`AmongWinsCase.among_forced`). What is proved is this implication and
  the bridges above, not an identity of the two readings.
* **Groups alike in carrier share keep the groups' verdict.** Where each group's carriers are `d`
  in `n` of its members (Price's premise, `c g · total g a = d` with `g.length · c g = n`, `n`
  positive), and in every group the carriers' mean is at most the others', so it is in the whole
  (`pooled_not_above_of_alike`). The proof is `PooledShares.poolAll_le_of_alike` on the groups'
  mean shares: the alike carrier shares are the alike weights of the two arms, carriers and others
  (`alike_weights`). The covariance form of the same conclusion is
  `SelectionLevels.rises_iff_within_of_alike`, pointed to and not called, which needs
  `0 < n · (whole gs).length`; this needs `0 < n` only. The alike premise cannot be dropped
  (`EveryGroupAgainst.alike_needed`); dropping `0 < n` fails only at the degenerate factor zero,
  which makes the alike premise empty (`EveryGroupAgainst.positive_multiple_needed`, representation
  hygiene).
* **Witness.** Two groups of five (`EveryGroupAgainst`): four carriers leaving two offspring each
  beside one other leaving three, and one carrier leaving none beside four others leaving one each.
  In each group the carriers' mean is strictly below the others' (`2 < 3`, `0 < 1`); in the whole it
  is strictly above (`8/5` against `7/5`), and the term of the means selects for carrying, by
  `reversal_forces_among_means` (`every_group_against_whole_for`). The groups are not alike in
  carrier share (four in five against one in five), and at factor one and multiple five they meet
  every other premise of `pooled_not_above_of_alike` and break its conclusion (`alike_needed`).

**Correspondence (a reading).** With offspring as reproduction and the amount as a trait, the rate
form is the pattern of the experiment read in
`_process/.../RECURSIVE-GENERATIVE-SELECTION-SOURCES.md` (Chuang, Rivoire and Leibler 2009), already
read in covariance form as `SelectionLevels.AmongWins`: a trait that wins in no group can rise in
the whole. Here that is Simpson's reversal of the carriers' and others' mean offspring across
groups, and `reversal_forces_among_means` says that such a reversal forces selection among the
groups' means to go for the trait. A dynamic sibling, not imported: `Becoming.SelectionHorizon`,
whose `own_condition_at_horizon` and `TwoGroups.opposite_at_horizon` state a kind favoured within
its group with the whole against it at a horizon.

What is not shown: which grouping is the right one to read (the stratifier as confounder or as
mediator), or that the counted offspring of an actual population meet the premises; that is a
recognition, and a measured case with alike carrier shares, every group against and the whole for,
refutes the counts or the alikeness, not the theorem. The rate form needs a binary amount;
`SelectionLevels.among_for_of_rises_sized` holds for any amount.
-/

namespace Becoming

namespace PooledSelection

open ConditionalWeights PooledShares SelectionTerm SelectionLevels

variable {α : Type}

/-! ## The mean share -/

/-- **The carriers' mean share**: the offspring of the members carrying the amount, over their
number (with `a` the amount and `w` the offspring). -/
def meanShare (ps : List α) (w a : α → Nat) : Share := ⟨weighted ps w a, total ps a⟩

/-- Where every member is a carrier or an other, the members number the carriers and the others. -/
theorem size_split {ps : List α} {a b : α → Nat} (binary : ∀ p, p ∈ ps → a p + b p = 1) :
    ps.length = total ps a + total ps b :=
  (total_ones ps).symm.trans
    ((total_congr_on fun p mp => (binary p mp).symm).trans (total_add a b ps))

/-- What holds of every member of every group holds of every member of the family listed by
groups (from `Reproduction.mem_flatMap_cases`, the family being `gs.flatMap id`). -/
theorem of_mem_whole {P : α → Prop} {gs : List (List α)}
    (all : ∀ g, g ∈ gs → ∀ p, p ∈ g → P p) : ∀ p, p ∈ whole gs → P p :=
  fun p mem => match Reproduction.mem_flatMap_cases (f := id) (ps := gs) mem with
    | ⟨g, mg, mp⟩ => all g mg p mp

/-- **The balance of a binary amount** (from `SelectionTerm.covariation`). Where every member is a
carrier or an other, the others' number times the carriers' offspring, with the discordance, is the
others' offspring times the carriers' number, with the concordance. -/
theorem meanShare_balance (ps : List α) (w a b : α → Nat)
    (binary : ∀ p, p ∈ ps → a p + b p = 1) :
    total ps b * weighted ps w a + discord ps w a =
      weighted ps w b * total ps a + concord ps w a := by
  have size := size_split binary
  have weights : total ps w = weighted ps w a + weighted ps w b :=
    (total_congr_on fun p mp => (Nat.mul_one (w p)).symm.trans
      ((congrArg (w p * ·) (binary p mp).symm).trans (Nat.left_distrib (w p) (a p) (b p)))).trans
      (total_add (fun p => w p * a p) (fun p => w p * b p) ps)
  have cov := covariation ps w a
  rw [size, weights, add_mul_split (total ps a) (total ps b),
    add_mul_split (weighted ps w a) (weighted ps w b),
    Nat.mul_comm (weighted ps w a) (total ps a),
    Nat.add_assoc (total ps a * weighted ps w a) (total ps b * weighted ps w a),
    Nat.add_assoc (total ps a * weighted ps w a) (weighted ps w b * total ps a)] at cov
  exact Naturals.add_left_cancel cov

/-- The balance with the carriers' offspring first. -/
theorem balance_turned (ps : List α) (w a b : α → Nat) (binary : ∀ p, p ∈ ps → a p + b p = 1) :
    weighted ps w a * total ps b + discord ps w a =
      weighted ps w b * total ps a + concord ps w a :=
  (congrArg (· + discord ps w a) (Nat.mul_comm _ _)).trans (meanShare_balance ps w a b binary)

/-- **The whole selects for carrying exactly where the others' mean offspring lies strictly below
the carriers'.** Every member a carrier or an other. -/
theorem selects_for_iff_above (ps : List α) (w a b : α → Nat)
    (binary : ∀ p, p ∈ ps → a p + b p = 1) :
    discord ps w a < concord ps w a ↔ Below (meanShare ps w b) (meanShare ps w a) :=
  (lt_iff_of_balance (balance_turned ps w a b binary)).symm

/-- **The whole does not select for carrying exactly where the carriers' mean offspring is at most
the others'.** Every member a carrier or an other. The negation of both sides of
`SelectionTerm.lt_iff_of_balance` at the balance. -/
theorem not_for_iff_not_above (ps : List α) (w a b : α → Nat)
    (binary : ∀ p, p ∈ ps → a p + b p = 1) :
    concord ps w a ≤ discord ps w a ↔ (meanShare ps w a).le (meanShare ps w b) :=
  have turned := lt_iff_of_balance (balance_turned ps w a b binary)
  ⟨fun le => Nat.ge_of_not_lt fun above => Nat.not_lt_of_le le (turned.mp above),
   fun le => Nat.ge_of_not_lt fun above => Nat.not_lt_of_le le (turned.mpr above)⟩

/-- **The whole's mean share is the pool of the groups'.** No premise. -/
theorem meanShare_whole (gs : List (List α)) (w a : α → Nat) :
    meanShare (whole gs) w a = poolAll (gs.map fun g => meanShare g w a) :=
  (congr (congrArg Share.mk (whole_weighted gs w a)) (whole_total gs a)).trans
    (poolAll_map (fun g => meanShare g w a) gs).symm

/-! ## Every group not for, the whole for: the means term for -/

/-- **Every group not for, the whole for: the means term for.** For groups of any sizes, `n` a
positive common multiple of their sizes and each group's factor `n` over its size, every member a
carrier or an other: where in every group the carriers' mean offspring is at most the others', and
in the whole the others' lies strictly below the carriers', the term of the groups' means selects
for carrying. The binary rate form of `SelectionLevels.among_for_of_rises_sized`:
`not_for_iff_not_above` in each group gives its premise on the groups' own terms, and
`selects_for_iff_above` on the whole its premise on the whole. -/
theorem reversal_forces_among_means (gs : List (List α)) (w a b : α → Nat) (c : List α → Nat)
    {n : Nat} (common : ∀ g, g ∈ gs → g.length * c g = n) (pos : 0 < n)
    (binary : ∀ g, g ∈ gs → ∀ p, p ∈ g → a p + b p = 1)
    (each : ∀ g, g ∈ gs → (meanShare g w a).le (meanShare g w b))
    (pooled : Below (meanShare (whole gs) w b) (meanShare (whole gs) w a)) :
    discordMeans gs c w a < concordMeans gs c w a :=
  among_for_of_rises_sized gs w a c common pos
    (total_le gs fun g mg => Nat.mul_le_mul_left (c g)
      ((not_for_iff_not_above g w a b (binary g mg)).mpr (each g mg)))
    ((selects_for_iff_above (whole gs) w a b (of_mem_whole binary)).mpr pooled)

/-! ## Groups alike in carrier share keep the groups' verdict -/

/-- With no carrier, the carriers leave no offspring: the mean share is grounded. -/
theorem weighted_zero : ∀ (g : List α) (w a : α → Nat), total g a = 0 → weighted g w a = 0
  | [], _, _, _ => rfl
  | p :: g, w, a, zero =>
    have both := Nat.eq_zero_of_add_eq_zero (n := a p) (m := total g a) zero
    show w p * a p + weighted g w a = 0 from
    (congrArg (· + weighted g w a) ((congrArg (w p * ·) both.1).trans (Nat.mul_zero (w p)))).trans
      ((Nat.zero_add _).trans (weighted_zero g w a both.2))

/-- **Price's alike means are alike weights of the two arms.** With `n` a positive common multiple
of the groups' sizes, each group's factor `n` over its size, and each group's carriers times its
factor the same `d`, every member a carrier or an other: each group's carriers are to the whole's
carriers as its others are to the whole's others. -/
theorem alike_weights {gs : List (List α)} {a b : α → Nat} {c : List α → Nat} {n d : Nat}
    (common : ∀ g, g ∈ gs → g.length * c g = n) (pos : 0 < n)
    (alike : ∀ g, g ∈ gs → c g * total g a = d)
    (binary : ∀ g, g ∈ gs → ∀ p, p ∈ g → a p + b p = 1) :
    ∀ g, g ∈ gs → total g a * total (whole gs) b = total g b * total (whole gs) a := by
  have scaled : ∀ g, g ∈ gs → n * total g a = d * g.length := fun g mg =>
    (congrArg (· * total g a) (common g mg).symm).trans
      ((mul_assoc_nat _ _ _).trans
        ((congrArg (g.length * ·) (alike g mg)).trans (Nat.mul_comm _ _)))
  have summed : n * total (whole gs) a = d * (whole gs).length :=
    (congrArg (n * ·) (whole_total gs a)).trans
      ((total_mul n (fun h => total h a) gs).symm.trans
        ((total_congr_on scaled).trans
          ((total_mul d (fun h => h.length) gs).trans
            (congrArg (d * ·) (whole_length gs).symm))))
  have sizeWhole := size_split (of_mem_whole binary)
  intro g mg
  have sizeG := size_split (binary g mg)
  have cross : total g a * (whole gs).length = g.length * total (whole gs) a :=
    Nat.eq_of_mul_eq_mul_left pos
      (calc n * (total g a * (whole gs).length)
          = n * total g a * (whole gs).length := (mul_assoc_nat _ _ _).symm
        _ = d * g.length * (whole gs).length := congrArg (· * (whole gs).length) (scaled g mg)
        _ = g.length * (d * (whole gs).length) :=
            (mul_assoc_nat _ _ _).trans (mul_turn _ _ _)
        _ = g.length * (n * total (whole gs) a) := congrArg (g.length * ·) summed.symm
        _ = n * (g.length * total (whole gs) a) := mul_turn _ _ _)
  exact Naturals.add_left_cancel
    ((Nat.left_distrib (total g a) (total (whole gs) a) (total (whole gs) b)).symm.trans
      ((congrArg (total g a * ·) sizeWhole.symm).trans
        (cross.trans ((congrArg (· * total (whole gs) a) sizeG).trans
          (add_mul_split (total g a) (total g b) (total (whole gs) a))))))

/-- **Groups alike in carrier share keep the groups' verdict.** For groups of any sizes, `n` a
positive common multiple of their sizes, each group's factor `n` over its size and its carriers
times the factor the same `d` for every group, every member a carrier or an other: where in every
group the carriers' mean offspring is at most the others', so it is in the whole. The proof is
`PooledShares.poolAll_le_of_alike` on the groups' mean shares, through `meanShare_whole` and
`alike_weights`. -/
theorem pooled_not_above_of_alike (gs : List (List α)) (w a b : α → Nat) (c : List α → Nat)
    {n d : Nat} (common : ∀ g, g ∈ gs → g.length * c g = n) (pos : 0 < n)
    (alike : ∀ g, g ∈ gs → c g * total g a = d)
    (binary : ∀ g, g ∈ gs → ∀ p, p ∈ g → a p + b p = 1)
    (each : ∀ g, g ∈ gs → (meanShare g w a).le (meanShare g w b)) :
    (meanShare (whole gs) w a).le (meanShare (whole gs) w b) := by
  have wa : (poolAll (gs.map fun g => meanShare g w a)).whole = total (whole gs) a :=
    congrArg Share.whole (meanShare_whole gs w a).symm
  have wb : (poolAll (gs.map fun g => meanShare g w b)).whole = total (whole gs) b :=
    congrArg Share.whole (meanShare_whole gs w b).symm
  rw [meanShare_whole gs w a, meanShare_whole gs w b]
  exact poolAll_le_of_alike gs (fun g => meanShare g w a) (fun g => meanShare g w b)
    (fun g _ => weighted_zero g w a) each
    (fun g mg => show total g a * _ = total g b * _ by
      rw [wa, wb]; exact alike_weights common pos alike binary g mg)

/-! ## Witnesses -/

/-! ### Every group against, the whole for -/

namespace EveryGroupAgainst

/-- Ten members: in the first group four carriers and one other, in the second one carrier and four
others. -/
inductive Member where
  | carrier₁
  | carrier₂
  | carrier₃
  | carrier₄
  | other₁
  | carrier₅
  | other₂
  | other₃
  | other₄
  | other₅

open Member

/-- One at a carrier, none at an other. -/
def holds : Member → Nat
  | carrier₁ => 1
  | carrier₂ => 1
  | carrier₃ => 1
  | carrier₄ => 1
  | other₁ => 0
  | carrier₅ => 1
  | other₂ => 0
  | other₃ => 0
  | other₄ => 0
  | other₅ => 0

/-- One at an other, none at a carrier. -/
def others : Member → Nat
  | carrier₁ => 0
  | carrier₂ => 0
  | carrier₃ => 0
  | carrier₄ => 0
  | other₁ => 1
  | carrier₅ => 0
  | other₂ => 1
  | other₃ => 1
  | other₄ => 1
  | other₅ => 1

/-- In the first group, each carrier leaves two and the other three; in the second, the carrier
leaves none and each other one. -/
def offspring : Member → Nat
  | carrier₁ => 2
  | carrier₂ => 2
  | carrier₃ => 2
  | carrier₄ => 2
  | other₁ => 3
  | carrier₅ => 0
  | other₂ => 1
  | other₃ => 1
  | other₄ => 1
  | other₅ => 1

/-- The two groups of five. -/
def groups : List (List Member) :=
  [[carrier₁, carrier₂, carrier₃, carrier₄, other₁], [carrier₅, other₂, other₃, other₄, other₅]]

/-- Every member is a carrier or an other. -/
theorem binary : ∀ p, holds p + others p = 1
  | carrier₁ => rfl
  | carrier₂ => rfl
  | carrier₃ => rfl
  | carrier₄ => rfl
  | other₁ => rfl
  | carrier₅ => rfl
  | other₂ => rfl
  | other₃ => rfl
  | other₄ => rfl
  | other₅ => rfl

/-- Both groups have five members: factor one, common multiple five. -/
theorem sized : ∀ g, g ∈ groups → g.length * 1 = 5
  | _, .head _ => rfl
  | _, .tail _ (.head _) => rfl
  | _, .tail _ (.tail _ m) => nomatch m

/-- In each group the carriers' mean offspring lies strictly below the others' (`8/4` below `3/1`,
`0/1` below `4/4`). -/
theorem each_against :
    ∀ g, g ∈ groups → Below (meanShare g offspring holds) (meanShare g offspring others)
  | _, .head _ => below_of_ble rfl
  | _, .tail _ (.head _) => below_of_ble rfl
  | _, .tail _ (.tail _ m) => nomatch m

/-- In the whole the others' mean offspring lies strictly below the carriers' (`7/5` below
`8/5`). -/
theorem whole_for :
    Below (meanShare (whole groups) offspring others) (meanShare (whole groups) offspring holds) :=
  below_of_ble rfl

/-- **Every group against, the whole for, the means for.** The third conjunct is
`reversal_forces_among_means` at factor one and multiple five. -/
theorem every_group_against_whole_for :
    (∀ g, g ∈ groups → Below (meanShare g offspring holds) (meanShare g offspring others)) ∧
      Below (meanShare (whole groups) offspring others) (meanShare (whole groups) offspring holds) ∧
      discordMeans groups (fun _ => 1) offspring holds <
        concordMeans groups (fun _ => 1) offspring holds :=
  ⟨each_against, whole_for,
    reversal_forces_among_means groups offspring holds others (fun _ => 1) sized (Nat.succ_pos 4)
      (fun _ _ p _ => binary p) (fun g mg => Nat.le_of_lt (each_against g mg)) whole_for⟩

/-- **Groups alike in carrier share are needed.** The statement of `pooled_not_above_of_alike`
without its alike premise is false: at factor one and multiple five these groups, whose carriers
are four in five and one in five, meet every other premise, and the whole's carriers' mean lies
above the others'. -/
theorem alike_needed :
    ¬ (∀ (gs : List (List Member)) (w a b : Member → Nat) (c : List Member → Nat) (n : Nat),
        (∀ g, g ∈ gs → g.length * c g = n) → 0 < n →
        (∀ g, g ∈ gs → ∀ p, p ∈ g → a p + b p = 1) →
        (∀ g, g ∈ gs → (meanShare g w a).le (meanShare g w b)) →
        (meanShare (whole gs) w a).le (meanShare (whole gs) w b)) :=
  fun claim => not_le_of_below whole_for
    (claim groups offspring holds others (fun _ => 1) 5 sized (Nat.succ_pos 4)
      (fun _ _ p _ => binary p) (fun g mg => Nat.le_of_lt (each_against g mg)))

/-- **The positive multiple is needed** (representation hygiene). The statement of
`pooled_not_above_of_alike` without `0 < n` is false, but only at the degenerate factor zero, where
the alike premise says nothing: at factor, multiple and `d` zero these groups meet every other
premise, and the whole's carriers' mean lies above the others'. -/
theorem positive_multiple_needed :
    ¬ (∀ (gs : List (List Member)) (w a b : Member → Nat) (c : List Member → Nat) (n d : Nat),
        (∀ g, g ∈ gs → g.length * c g = n) → (∀ g, g ∈ gs → c g * total g a = d) →
        (∀ g, g ∈ gs → ∀ p, p ∈ g → a p + b p = 1) →
        (∀ g, g ∈ gs → (meanShare g w a).le (meanShare g w b)) →
        (meanShare (whole gs) w a).le (meanShare (whole gs) w b)) :=
  fun claim => not_le_of_below whole_for
    (claim groups offspring holds others (fun _ => 0) 0 0 (fun _ _ => rfl)
      (fun g _ => Nat.zero_mul (total g holds)) (fun _ _ p _ => binary p)
      (fun g mg => Nat.le_of_lt (each_against g mg)))

end EveryGroupAgainst

/-! ### The stock witness `SelectionLevels.AmongWins` as a case -/

namespace AmongWinsCase

open SelectionLevels.Member

/-- One at a member not holding back. -/
def others : SelectionLevels.Member → Nat
  | held => 0
  | mate => 1
  | first => 1
  | second => 1

/-- Every member holds back or does not. -/
theorem binary : ∀ p, SelectionLevels.holds p + others p = 1
  | held => rfl
  | mate => rfl
  | first => rfl
  | second => rfl

/-- Both groups have two members (`SelectionLevels.equal`): factor one, common multiple two. -/
theorem sized : ∀ g, g ∈ SelectionLevels.groups → g.length * 1 = 2 :=
  fun g mg => (Nat.mul_one _).trans (SelectionLevels.equal g mg)

/-- In each group the holder's mean offspring is at most the others': `2/1` against `3/1` in the
first; in the second no member holds back (`⟨0, 0⟩` against `⟨0, 2⟩`). -/
theorem each_not_for : ∀ g, g ∈ SelectionLevels.groups →
    (meanShare g SelectionLevels.AmongWins.offspring SelectionLevels.holds).le
      (meanShare g SelectionLevels.AmongWins.offspring others)
  | _, .head _ => le_of_ble rfl
  | _, .tail _ (.head _) => le_of_ble rfl
  | _, .tail _ (.tail _ m) => nomatch m

/-- **The order among the groups in `SelectionLevels.AmongWins` is forced.** The stock witness
evaluates the term among its groups (`concordAmong` five, `discordAmong` none). Here the order
follows from holding back not winning in any group (it loses in the first, and no member holds back
in the second) and winning in the whole (`2/1` against `3/3`):
`reversal_forces_among_means` at factor one makes the term of the groups' means select for it, and
`SelectionLevels.means_lt_iff_among` carries that to the term among the groups. -/
theorem among_forced :
    SelectionLevels.discordAmong SelectionLevels.groups SelectionLevels.AmongWins.offspring
        SelectionLevels.holds <
      SelectionLevels.concordAmong SelectionLevels.groups SelectionLevels.AmongWins.offspring
        SelectionLevels.holds :=
  (means_lt_iff_among SelectionLevels.equal (Nat.succ_pos 1) _ _).mp
    (reversal_forces_among_means SelectionLevels.groups SelectionLevels.AmongWins.offspring
      SelectionLevels.holds others (fun _ => 1) sized (Nat.succ_pos 1) (fun _ _ p _ => binary p)
      each_not_for (below_of_ble rfl))

end AmongWinsCase

end PooledSelection

end Becoming
