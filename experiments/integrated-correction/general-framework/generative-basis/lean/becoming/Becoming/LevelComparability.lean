import Becoming.EvaluativeIndependence
import Becoming.ScaleTypes
import Becoming.Learning

/-!
# What the comparability of two people's values admits (`Becoming.LevelComparability`)

AI-written (row MP, lane measurement, 30 November 2026). `Init` and the core's own modules only,
with no axiom in any declaration.

**The question.** Evaluation is with respect to something: here, with respect to what the values of
two people's outcomes are taken to mean. Rank two-person outcome pairs (`TwoOutcomePair`, the
carrier of `Becoming.EvaluativeIndependence`). Ask that the ranking ignore who is who
(`SwapInvariant`) and rank a pair above any pair it dominates componentwise (`StrongPareto`,
`ParetoFor`). Which rankings are left depends on which changes of the values the ranking must
ignore, that is, on the scale family of `Becoming.ScaleTypes` the values are read in.

**What is proved.**
* Ordinal level comparability. A weak order `R` (`Kernel.Enriched.TotalPreorder`; `R.le a b` reads
  "`a` is at most as good as `b`") that is anonymous, strongly Paretian and ignores every common
  ordinal move of both people's values (`InvariantUnder OrdinalMove`) ranks strictly exactly as
  leximin or exactly as leximax (`leximin_or_leximax`). Pushed to its end: the weak orders meeting
  the three premises are exactly those equal, pair by pair, to leximin's weak order or to leximax's
  (`ordinal_admissible_iff`). Indifference holds only between a pair and its swap, for every
  transitive relation meeting the three premises (`only_permutations_indifferent`), derived, not
  assumed. The proof carries every nested configuration to one of two canonical ones, `(0, 3)`
  against `(1, 2)` and `(0, 2)` against `(1, 1)`, by an explicit order embedding (`embed4`); the
  totality of `R` decides each; two mixed decisions are refuted by cycles (`no_min_four_max_three`,
  `no_max_four_min_three`). The invariance of the two rules goes through
  `UnreadStandings.lt_relabelled` and `eq_relabelled`.
* Each of the five premises does work. Each wall meets the other premises, fails the one, and
  coincides with neither rule: weak sorted dominance, not total (`totality_needed`); the
  pattern-split rule, leximin on four-valued nested pairs and leximax on three-valued ones, total
  but not transitive (`transitivity_needed`); reversed leximin, not Paretian (`pareto_needed`);
  leximin refined by the first person's value, not anonymous (`anonymity_needed`); the sum order
  itself, not ordinally invariant (`invariance_needed`). Strong Pareto cannot be weakened to weak
  Pareto: maximin, whose strict part is the stock `FloorBetter`, is a weak order, anonymous,
  ordinally invariant and weakly Paretian, and is neither rule (`weak_pareto_not_enough`).
* The sum is excluded at the ordinal rung: a common order embedding reverses it at
  `courseA = (4, 0)`, `courseB = (2, 1)` (`sumBetter_reversed`). It is meaningful at the interval
  rung (`sumBetter_interval`).
* Unit comparability forces the sum. A relation, with no order axiom assumed beyond reflexivity,
  that is anonymous, strongly Paretian and ignores every separate shift of each person's values
  (`TranslationInvariant`) is represented by the sum (`sum_of_unit_comparability`), and conversely
  (`unit_admissible_iff`). So at this rung totality and transitivity are consequences
  (`unit_rung_total_preorder`), while at the ordinal rung each has a wall. The invariance asked is
  the translation-scale form of unit comparability: the unit is common and fixed, each person's
  origin is free. Invariance under the common-unit moves `u ↦ c_i + k · u` (cardinal unit
  comparability) includes it at `k = 1`, so the theorem holds there a fortiori (argued, not built
  as a theorem). The proof:
  translation and one swap carry `a` against `b` to `(sum a, t)` against `(sum b, t)` (`sum_key`);
  on one level of the second value, translation, strong Pareto and reflexivity at `(0, 0)` order
  pairs by the first value (`unit_key`). Walls: the strict sum order is not reflexive
  (`unit_reflexivity_needed`), `2 · first + second` is not anonymous (`unit_anonymity_needed`),
  total indifference is not Paretian (`unit_pareto_needed`), leximin is not translation invariant
  (`unit_invariance_needed`). The sum meets every premise (`sum_meets_unit`). So the sum and leximin
  are each other's invariance walls.
* What fixes the verdict between `courseA` and `courseB` (`comparability_fixes_verdict`). At the
  ordinal rung every admissible order is strict between them, and its verdict is the one it gives
  at `(0, 3)` against `(1, 2)` (`ordinal_rung_verdict`); both verdicts occur, leximax ranking
  `courseA` first and leximin `courseB` (`ordinal_rung_both_verdicts`). At the unit rung every
  admissible relation ranks `courseA` first. So what the reference's values admit decides whether
  the verdict is fixed: at the unit rung it is; at the ordinal rung only its strictness is, and the
  verdict is left to the reference's own choice between leximin and leximax. In the stock
  idiom, no satisfiable dynamics-only law entails either verdict at the ordinal rung
  (`ordinal_level_not_entails_either`, through `Kernel.Modal.ParamIndep.entails_iff_universal`).
  There the law cannot mention the order, so it is idle, and the content is
  `ordinal_rung_both_verdicts`; it is a sibling of `pairOrder_not_entails_both`, whose rivals are the
  sum and leximin.
* Whole-number scores. Leximin on whole-number pairs has none (`leximin_no_whole_score`): `(0, n)`
  ascends below `(1, 1)`, a case of `ScaleTypes.no_representation_above_ascent`. Leximax has one,
  `tri (pairMax a) + pairMin a` (`leximax_whole_score`), with `Learning.tri` and
  `Learning.tri_mono`; the score of `a` is the place at which `Learning.pairAt`'s walk through all
  pairs lists the pair (spread, `pairMin a`) (`leximax_score_place`, through
  `Learning.pairAt_place`). The asymmetry comes from the whole numbers being bounded below.

The two-person characterizations are of the kind the welfarist social-choice literature states
under ordinal level comparability and under unit comparability (d'Aspremont and Gevers 1977,
Gevers 1979, Deschamps and Gevers 1978); that attribution has not been checked against the sources
here, so the names say only what is proved. Arrow's setting (ordinal values with no comparability
between people, row WD's `ArrowAggregation`) is the rung below these.
-/

namespace Becoming

namespace LevelComparability

open EvaluativeIndependence ScaleTypes Kernel.Enriched

universe u w

/-! ## 0. Small helpers -/

theorem trich (x y : Nat) : x < y ∨ x = y ∨ y < x :=
  match Nat.lt_or_ge x y with
  | .inl lt => .inl lt
  | .inr ge => match Nat.eq_or_lt_of_le ge with
    | .inl e => .inr (.inl e.symm)
    | .inr lt => .inr (.inr lt)

theorem lexTrich (x1 y1 x2 y2 : Nat) :
    (x2 < x1 ∨ (x2 = x1 ∧ y2 < y1)) ∨ (x1 < x2 ∨ (x1 = x2 ∧ y1 < y2)) ∨ (x1 = x2 ∧ y1 = y2) :=
  match trich x1 x2 with
  | .inl lt => .inr (.inl (.inl lt))
  | .inr (.inr lt) => .inl (.inl lt)
  | .inr (.inl e) => match trich y1 y2 with
    | .inl lt => .inr (.inl (.inr ⟨e, lt⟩))
    | .inr (.inr lt) => .inl (.inr ⟨e.symm, lt⟩)
    | .inr (.inl e') => .inr (.inr ⟨e, e'⟩)

theorem nlt_le {x y : Nat} (h : x ≤ y) (h' : y < x) : False :=
  Nat.lt_irrefl y (Nat.lt_of_lt_of_le h' h)

theorem nlt_lt {x y : Nat} (h : x < y) (h' : y < x) : False :=
  Nat.lt_irrefl x (Nat.lt_trans h h')

theorem lt_ne {x y : Nat} (h : x < y) (e : x = y) : False :=
  Nat.lt_irrefl x (Nat.lt_of_lt_of_le h (Nat.le_of_eq e.symm))

theorem lt_of_add_lt_add_right' {x y m : Nat} (h : x + m < y + m) : x < y :=
  match Nat.lt_or_ge x y with
  | .inl lt => lt
  | .inr ge => absurd h (Nat.not_lt_of_le (Nat.add_le_add_right ge m))

/-! ## 1. Pairs, common moves, weak orders -/

/-- One map of values applied to both people's outcomes: a common move. -/
def mapBoth (g : Nat → Nat) (a : TwoOutcomePair) : TwoOutcomePair :=
  ⟨g a.first, g a.second⟩

/-- The relation ignores every common move of the family. -/
def InvariantUnder (moves : (Nat → Nat) → Prop) (R : TwoOutcomePair → TwoOutcomePair → Prop) :
    Prop :=
  ∀ g, moves g → ∀ a b, R (mapBoth g a) (mapBoth g b) ↔ R a b

/-- The strict part of a weak relation: `a` ranked strictly above `b`. -/
abbrev StrictAbove {α : Type u} (le : α → α → Prop) (a b : α) : Prop :=
  le b a ∧ ¬ le a b

/-- `R` ranks `a` strictly above `b`. -/
abbrev Better (R : TotalPreorder TwoOutcomePair) (a b : TwoOutcomePair) : Prop :=
  StrictAbove R.le a b

/-- `a` dominates `b` componentwise, strictly in one component. -/
abbrev Dominates (a b : TwoOutcomePair) : Prop :=
  b.first ≤ a.first ∧ b.second ≤ a.second ∧ (b.first < a.first ∨ b.second < a.second)

/-- Strong Pareto for a relation: a dominating pair is ranked strictly above. -/
def ParetoFor (le : TwoOutcomePair → TwoOutcomePair → Prop) : Prop :=
  ∀ a b, Dominates a b → StrictAbove le a b

/-- Strong Pareto for a weak order. -/
def StrongPareto (R : TotalPreorder TwoOutcomePair) : Prop :=
  ParetoFor R.le

/-- Weak Pareto: a pair better for both people is ranked strictly above. -/
def WeakPareto (le : TwoOutcomePair → TwoOutcomePair → Prop) : Prop :=
  ∀ a b, b.first < a.first → b.second < a.second → StrictAbove le a b

/-- Strong Pareto gives weak Pareto. -/
theorem WeakPareto.of_strong {le : TwoOutcomePair → TwoOutcomePair → Prop} (pareto : ParetoFor le) :
    WeakPareto le :=
  fun a b h1 h2 => pareto a b ⟨Nat.le_of_lt h1, Nat.le_of_lt h2, .inl h1⟩

/-- The three premises of the ordinal rung. -/
abbrev OrdinalAdmissible (R : TotalPreorder TwoOutcomePair) : Prop :=
  SwapInvariant R.le ∧ StrongPareto R ∧ InvariantUnder OrdinalMove R.le

/-- Leximax: higher sorted maximum, or tied maximum and higher sorted minimum. -/
def LexiMaxBetter (a b : TwoOutcomePair) : Prop :=
  pairMax b < pairMax a ∨ (pairMax b = pairMax a ∧ pairMin b < pairMin a)

instance lexiMinBetter_decidable (a b : TwoOutcomePair) : Decidable (LexiMinBetter a b) :=
  inferInstanceAs (Decidable (pairMin b < pairMin a ∨ (pairMin b = pairMin a ∧ pairMax b < pairMax a)))

instance lexiMaxBetter_decidable (a b : TwoOutcomePair) : Decidable (LexiMaxBetter a b) :=
  inferInstanceAs (Decidable (pairMax b < pairMax a ∨ (pairMax b = pairMax a ∧ pairMin b < pairMin a)))

instance sumBetter_decidable (a b : TwoOutcomePair) : Decidable (SumBetter a b) :=
  inferInstanceAs (Decidable (pairMin b + pairMax b < pairMin a + pairMax a))

theorem lexiMaxBetter_sortedMonotone : SortedMonotone LexiMaxBetter :=
  fun _ _ ⟨_, h2, strict⟩ => match Nat.eq_or_lt_of_le h2 with
    | .inr lt => .inl lt
    | .inl eq => match strict with
      | .inl lt => .inr ⟨eq, lt⟩
      | .inr lt => absurd (Nat.lt_of_lt_of_le lt (Nat.le_of_eq eq.symm)) (Nat.lt_irrefl _)

/-- First by a whole-number key, ties broken by a weak order. -/
@[reducible] def lexPre {α : Type u} (k : α → Nat) (Q : TotalPreorder α) : TotalPreorder α where
  le a b := k a < k b ∨ (k a = k b ∧ Q.le a b)
  refl a := .inr ⟨rfl, Q.refl a⟩
  trans := fun ab bc => match ab, bc with
    | .inl ab, .inl bc => .inl (Nat.lt_trans ab bc)
    | .inl ab, .inr ⟨bc, _⟩ => .inl (Nat.lt_of_lt_of_le ab (Nat.le_of_eq bc))
    | .inr ⟨ab, _⟩, .inl bc => .inl (Nat.lt_of_le_of_lt (Nat.le_of_eq ab) bc)
    | .inr ⟨ab, qab⟩, .inr ⟨bc, qbc⟩ => .inr ⟨ab.trans bc, Q.trans qab qbc⟩
  total a b := match trich (k a) (k b) with
    | .inl lt => .inl (.inl lt)
    | .inr (.inr lt) => .inr (.inl lt)
    | .inr (.inl eq) => match Q.total a b with
      | .inl q => .inl (.inr ⟨eq, q⟩)
      | .inr q => .inr (.inr ⟨eq.symm, q⟩)

/-- The reverse of a weak order. -/
@[reducible] def reversePre {α : Type u} (P : TotalPreorder α) : TotalPreorder α where
  le a b := P.le b a
  refl := P.refl
  trans := fun ab bc => P.trans bc ab
  total a b := P.total b a

/-- Total indifference. -/
@[reducible] def indifferent : TotalPreorder TwoOutcomePair where
  le _ _ := True
  refl _ := trivial
  trans := fun _ _ => trivial
  total _ _ := .inl trivial

theorem natPre_strict {α : Type u} {k : α → Nat} {a b : α} :
    StrictAbove (natPre k).le a b ↔ k b < k a :=
  ⟨fun ⟨_, nab⟩ => Nat.gt_of_not_le nab, fun lt => ⟨Nat.le_of_lt lt, Nat.not_le_of_gt lt⟩⟩

theorem lexPre_strict {α : Type u} {k : α → Nat} {Q : TotalPreorder α} {a b : α} :
    StrictAbove (lexPre k Q).le a b ↔ k b < k a ∨ (k b = k a ∧ StrictAbove Q.le a b) :=
  ⟨fun ⟨ba, nab⟩ => match ba with
     | .inl lt => .inl lt
     | .inr ⟨eq, q⟩ => .inr ⟨eq, q, fun qab => nab (.inr ⟨eq.symm, qab⟩)⟩,
   fun h => match h with
     | .inl lt => ⟨.inl lt, fun ab => match ab with
         | .inl lt' => Nat.lt_irrefl _ (Nat.lt_trans lt lt')
         | .inr ⟨eq, _⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt (Nat.le_of_eq eq))⟩
     | .inr ⟨eq, q, nq⟩ => ⟨.inr ⟨eq, q⟩, fun ab => match ab with
         | .inl lt' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le lt' (Nat.le_of_eq eq))
         | .inr ⟨_, qab⟩ => nq qab⟩⟩

/-! ### The premises move along a pointwise equivalence of relations (no `funext`) -/

theorem swapInvariant_of_iff {le le' : TwoOutcomePair → TwoOutcomePair → Prop}
    (same : ∀ a b, le a b ↔ le' a b) (sw : SwapInvariant le') : SwapInvariant le :=
  fun a b => ⟨(same _ _).trans ((sw a b).1.trans (same a b).symm),
    (same _ _).trans ((sw a b).2.trans (same a b).symm)⟩

theorem paretoFor_of_iff {le le' : TwoOutcomePair → TwoOutcomePair → Prop}
    (same : ∀ a b, le a b ↔ le' a b) (pareto : ParetoFor le') : ParetoFor le :=
  fun a b dom => match pareto a b dom with
    | ⟨ba, nab⟩ => ⟨(same b a).mpr ba, fun ab => nab ((same a b).mp ab)⟩

theorem invariantUnder_of_iff {moves : (Nat → Nat) → Prop}
    {le le' : TwoOutcomePair → TwoOutcomePair → Prop}
    (same : ∀ a b, le a b ↔ le' a b) (inv : InvariantUnder moves le') : InvariantUnder moves le :=
  fun g mv a b => (same _ _).trans ((inv g mv a b).trans (same a b).symm)

/-! ### The sum -/

/-- The sum of the two values. -/
def pairSum (a : TwoOutcomePair) : Nat :=
  a.first + a.second

/-- The sum as a weak order. -/
abbrev sumOrder : TotalPreorder TwoOutcomePair := natPre pairSum

theorem pairSum_lt_of_dominates {a b : TwoOutcomePair} (dom : Dominates a b) :
    pairSum b < pairSum a :=
  match dom with
  | ⟨_, h2, .inl lt⟩ => Nat.add_lt_add_of_lt_of_le lt h2
  | ⟨h1, _, .inr lt⟩ => Nat.add_lt_add_of_le_of_lt h1 lt

theorem pairSum_swap (a : TwoOutcomePair) : pairSum a.swap = pairSum a :=
  Nat.add_comm a.second a.first

/-! ### Keys that commute with moves or ignore the swap -/

theorem pairMin_map {g : Nat → Nat} (move : OrdinalMove g) (a : TwoOutcomePair) :
    pairMin (mapBoth g a) = g (pairMin a) :=
  match Nat.decLe a.first a.second with
  | isTrue h => (if_pos ((move a.first a.second).mpr h) : pairMin (mapBoth g a) = g a.first).trans
      (congrArg g (if_pos h : pairMin a = a.first).symm)
  | isFalse h => (if_neg (fun h' => h ((move a.first a.second).mp h')) :
        pairMin (mapBoth g a) = g a.second).trans
      (congrArg g (if_neg h : pairMin a = a.second).symm)

theorem pairMax_map {g : Nat → Nat} (move : OrdinalMove g) (a : TwoOutcomePair) :
    pairMax (mapBoth g a) = g (pairMax a) :=
  match Nat.decLe a.first a.second with
  | isTrue h => (if_pos ((move a.first a.second).mpr h) : pairMax (mapBoth g a) = g a.second).trans
      (congrArg g (if_pos h : pairMax a = a.second).symm)
  | isFalse h => (if_neg (fun h' => h ((move a.first a.second).mp h')) :
        pairMax (mapBoth g a) = g a.first).trans
      (congrArg g (if_neg h : pairMax a = a.first).symm)

/-- A key commuting with every ordinal move. -/
def Commutes (k : TwoOutcomePair → Nat) : Prop :=
  ∀ g, OrdinalMove g → ∀ a, k (mapBoth g a) = g (k a)

theorem pairMin_commutes : Commutes pairMin := fun _ move a => pairMin_map move a
theorem pairMax_commutes : Commutes pairMax := fun _ move a => pairMax_map move a
theorem first_commutes : Commutes TwoOutcomePair.first := fun _ _ _ => rfl

theorem natPre_invariant {k : TwoOutcomePair → Nat} (comm : Commutes k) :
    InvariantUnder OrdinalMove (natPre k).le :=
  fun g move a b => by
    show k (mapBoth g a) ≤ k (mapBoth g b) ↔ k a ≤ k b
    rw [comm g move a, comm g move b]
    exact move (k a) (k b)

theorem lexPre_invariant {k : TwoOutcomePair → Nat} {Q : TotalPreorder TwoOutcomePair}
    (comm : Commutes k) (inv : InvariantUnder OrdinalMove Q.le) :
    InvariantUnder OrdinalMove (lexPre k Q).le :=
  fun g move a b => by
    show k (mapBoth g a) < k (mapBoth g b) ∨
        (k (mapBoth g a) = k (mapBoth g b) ∧ Q.le (mapBoth g a) (mapBoth g b)) ↔
      k a < k b ∨ (k a = k b ∧ Q.le a b)
    rw [comm g move a, comm g move b]
    exact or_congr (UnreadStandings.lt_relabelled move _ _)
      (and_congr (UnreadStandings.eq_relabelled move _ _) (inv g move a b))

theorem reversePre_invariant {P : TotalPreorder TwoOutcomePair}
    (inv : InvariantUnder OrdinalMove P.le) : InvariantUnder OrdinalMove (reversePre P).le :=
  fun g move a b => inv g move b a

/-- A key the swap leaves fixed. -/
def SwapFixed (k : TwoOutcomePair → Nat) : Prop :=
  ∀ a, k a.swap = k a

theorem natPre_swap {k : TwoOutcomePair → Nat} (fix : SwapFixed k) :
    SwapInvariant (natPre k).le :=
  fun a b => by
    show (k a.swap ≤ k b ↔ k a ≤ k b) ∧ (k a ≤ k b.swap ↔ k a ≤ k b)
    rw [fix a, fix b]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem lexPre_swap {k : TwoOutcomePair → Nat} {Q : TotalPreorder TwoOutcomePair}
    (fix : SwapFixed k) (sw : SwapInvariant Q.le) : SwapInvariant (lexPre k Q).le :=
  fun a b => by
    show ((k a.swap < k b ∨ (k a.swap = k b ∧ Q.le a.swap b)) ↔
        (k a < k b ∨ (k a = k b ∧ Q.le a b))) ∧
      ((k a < k b.swap ∨ (k a = k b.swap ∧ Q.le a b.swap)) ↔
        (k a < k b ∨ (k a = k b ∧ Q.le a b)))
    rw [fix a, fix b]
    exact ⟨or_congr Iff.rfl (and_congr Iff.rfl (sw a b).1),
      or_congr Iff.rfl (and_congr Iff.rfl (sw a b).2)⟩

theorem reversePre_swap {P : TotalPreorder TwoOutcomePair} (sw : SwapInvariant P.le) :
    SwapInvariant (reversePre P).le :=
  fun a b => ⟨(sw b a).2, (sw b a).1⟩

/-! ### The two rules -/

/-- Leximin as a weak order. -/
abbrev leximin : TotalPreorder TwoOutcomePair := lexPre pairMin (natPre pairMax)

/-- Leximax as a weak order. -/
abbrev leximax : TotalPreorder TwoOutcomePair := lexPre pairMax (natPre pairMin)

theorem leximin_better {a b : TwoOutcomePair} : Better leximin a b ↔ LexiMinBetter a b :=
  (lexPre_strict (k := pairMin) (Q := natPre pairMax)).trans
    (or_congr Iff.rfl (and_congr Iff.rfl (natPre_strict (k := pairMax))))

theorem leximax_better {a b : TwoOutcomePair} : Better leximax a b ↔ LexiMaxBetter a b :=
  (lexPre_strict (k := pairMax) (Q := natPre pairMin)).trans
    (or_congr Iff.rfl (and_congr Iff.rfl (natPre_strict (k := pairMin))))

/-- Leximin meets anonymity, strong Pareto (through the stock `lexiMinBetter_sortedMonotone`) and
ordinal invariance. -/
theorem leximin_meets : OrdinalAdmissible leximin :=
  ⟨lexPre_swap pairMin_swap (natPre_swap pairMax_swap),
   fun a b dom => leximin_better.mpr
     (componentMonotone_of_sortedMonotone lexiMinBetter_sortedMonotone a b dom),
   lexPre_invariant pairMin_commutes (natPre_invariant pairMax_commutes)⟩

/-- Leximax meets anonymity, strong Pareto and ordinal invariance. -/
theorem leximax_meets : OrdinalAdmissible leximax :=
  ⟨lexPre_swap pairMax_swap (natPre_swap pairMin_swap),
   fun a b dom => leximax_better.mpr
     (componentMonotone_of_sortedMonotone lexiMaxBetter_sortedMonotone a b dom),
   lexPre_invariant pairMax_commutes (natPre_invariant pairMin_commutes)⟩

/-- **Leximin ignores every common ordinal move** (through `UnreadStandings.lt_relabelled` and
`eq_relabelled`). -/
theorem lexiMinBetter_ordinal : InvariantUnder OrdinalMove LexiMinBetter :=
  fun g move a b => by
    show pairMin (mapBoth g b) < pairMin (mapBoth g a) ∨
        (pairMin (mapBoth g b) = pairMin (mapBoth g a) ∧ pairMax (mapBoth g b) < pairMax (mapBoth g a)) ↔
      pairMin b < pairMin a ∨ (pairMin b = pairMin a ∧ pairMax b < pairMax a)
    rw [pairMin_map move a, pairMin_map move b, pairMax_map move a, pairMax_map move b]
    exact or_congr (UnreadStandings.lt_relabelled move _ _)
      (and_congr (UnreadStandings.eq_relabelled move _ _) (UnreadStandings.lt_relabelled move _ _))

/-- **Leximax ignores every common ordinal move.** -/
theorem lexiMaxBetter_ordinal : InvariantUnder OrdinalMove LexiMaxBetter :=
  fun g move a b => by
    show pairMax (mapBoth g b) < pairMax (mapBoth g a) ∨
        (pairMax (mapBoth g b) = pairMax (mapBoth g a) ∧ pairMin (mapBoth g b) < pairMin (mapBoth g a)) ↔
      pairMax b < pairMax a ∨ (pairMax b = pairMax a ∧ pairMin b < pairMin a)
    rw [pairMin_map move a, pairMin_map move b, pairMax_map move a, pairMax_map move b]
    exact or_congr (UnreadStandings.lt_relabelled move _ _)
      (and_congr (UnreadStandings.eq_relabelled move _ _) (UnreadStandings.lt_relabelled move _ _))

/-- **A common order embedding reverses the sum** at `courseA = (4, 0)`, `courseB = (2, 1)`: under
`ScaleTypes.lift` they become `(8, 0)` and `(6, 5)`, and the sums go from `4 > 3` to `8 < 11`. -/
theorem sumBetter_reversed :
    ∃ g, OrdinalMove g ∧ SumBetter courseA courseB ∧ SumBetter (mapBoth g courseB) (mapBoth g courseA) :=
  ⟨lift, lift_ordinal, by decide, by decide⟩

/-- **The sum ignores every common interval move** (through `UnreadStandings.lt_scaled`). -/
theorem sumBetter_interval : InvariantUnder IntervalMove SumBetter :=
  fun g ⟨k, c, pos, eq⟩ a b => by
    show pairMin (mapBoth g b) + pairMax (mapBoth g b) < pairMin (mapBoth g a) + pairMax (mapBoth g a) ↔
      pairMin b + pairMax b < pairMin a + pairMax a
    rw [pairMin_add_pairMax (mapBoth g b), pairMin_add_pairMax (mapBoth g a), pairMin_add_pairMax b,
      pairMin_add_pairMax a]
    show g b.first + g b.second < g a.first + g a.second ↔ b.first + b.second < a.first + a.second
    rw [eq b.first, eq b.second, eq a.first, eq a.second, affine_pair k c b.first b.second,
      affine_pair k c a.first a.second]
    exact ⟨fun h => (UnreadStandings.lt_scaled pos _ _).mp (lt_of_add_lt_add_right' h),
      fun h => Nat.add_lt_add_right ((UnreadStandings.lt_scaled pos _ _).mpr h) _⟩

/-! ## 2. Ordinal level comparability: leximin or leximax -/

/-- A pair with its values sorted. -/
def sorted (a : TwoOutcomePair) : TwoOutcomePair :=
  ⟨pairMin a, pairMax a⟩

theorem sorted_eq_self {a : TwoOutcomePair} (h : a.first ≤ a.second) : sorted a = a :=
  show (⟨pairMin a, pairMax a⟩ : TwoOutcomePair) = a from
    (congrArg (fun x => (⟨x, pairMax a⟩ : TwoOutcomePair)) (if_pos h : pairMin a = a.first)).trans
      (congrArg (fun y => (⟨a.first, y⟩ : TwoOutcomePair)) (if_pos h : pairMax a = a.second))

theorem sorted_eq_swap {a : TwoOutcomePair} (h : ¬ a.first ≤ a.second) : sorted a = a.swap :=
  show (⟨pairMin a, pairMax a⟩ : TwoOutcomePair) = ⟨a.second, a.first⟩ from
    (congrArg (fun x => (⟨x, pairMax a⟩ : TwoOutcomePair)) (if_neg h : pairMin a = a.second)).trans
      (congrArg (fun y => (⟨a.second, y⟩ : TwoOutcomePair)) (if_neg h : pairMax a = a.first))

theorem sorted_congr {a b : TwoOutcomePair} (e1 : pairMin a = pairMin b)
    (e2 : pairMax a = pairMax b) : sorted a = sorted b :=
  show (⟨pairMin a, pairMax a⟩ : TwoOutcomePair) = ⟨pairMin b, pairMax b⟩ from
    (congrArg (fun x => (⟨x, pairMax a⟩ : TwoOutcomePair)) e1).trans
      (congrArg (fun y => (⟨pairMin b, y⟩ : TwoOutcomePair)) e2)

/-- Values sorted strictly: `a`'s spread strictly contains `b`'s, and `b` has two values. -/
abbrev NestedFour (a b : TwoOutcomePair) : Prop :=
  pairMin a < pairMin b ∧ pairMin b < pairMax b ∧ pairMax b < pairMax a

/-- `a`'s spread strictly contains `b`'s, and `b` has one value. -/
abbrev NestedThree (a b : TwoOutcomePair) : Prop :=
  pairMin a < pairMin b ∧ pairMin b = pairMax b ∧ pairMax b < pairMax a

/-- `a` dominates `b` after sorting. -/
abbrev SortedDom (a b : TwoOutcomePair) : Prop :=
  pairMin b ≤ pairMin a ∧ pairMax b ≤ pairMax a ∧ (pairMin b < pairMin a ∨ pairMax b < pairMax a)

/-- Componentwise dominance gives sorted dominance (the stock `componentMonotone_of_sortedMonotone`
at sorted dominance itself). -/
theorem sortedDom_of_dominates : ∀ a b, Dominates a b → SortedDom a b :=
  componentMonotone_of_sortedMonotone (ord := SortedDom) fun _ _ h => h

/-- **Every two pairs are sorted-equal, one dominates, or one's spread nests the other's.** -/
theorem classify (a b : TwoOutcomePair) :
    (pairMin a = pairMin b ∧ pairMax a = pairMax b) ∨ SortedDom a b ∨ SortedDom b a ∨
      NestedFour a b ∨ NestedThree a b ∨ NestedFour b a ∨ NestedThree b a :=
  match trich (pairMin a) (pairMin b), trich (pairMax a) (pairMax b) with
  | .inr (.inl e1), .inr (.inl e2) => .inl ⟨e1, e2⟩
  | .inr (.inl e1), .inl l2 => .inr (.inr (.inl ⟨Nat.le_of_eq e1, Nat.le_of_lt l2, .inr l2⟩))
  | .inr (.inl e1), .inr (.inr g2) => .inr (.inl ⟨Nat.le_of_eq e1.symm, Nat.le_of_lt g2, .inr g2⟩)
  | .inl l1, .inl l2 => .inr (.inr (.inl ⟨Nat.le_of_lt l1, Nat.le_of_lt l2, .inl l1⟩))
  | .inl l1, .inr (.inl e2) => .inr (.inr (.inl ⟨Nat.le_of_lt l1, Nat.le_of_eq e2, .inl l1⟩))
  | .inl l1, .inr (.inr g2) =>
    match Nat.eq_or_lt_of_le (Nat.le_trans (pairMin_le_left b) (pairMax_ge_left b)) with
    | .inl e => .inr (.inr (.inr (.inr (.inl ⟨l1, e, g2⟩))))
    | .inr l => .inr (.inr (.inr (.inl ⟨l1, l, g2⟩)))
  | .inr (.inr g1), .inl l2 =>
    match Nat.eq_or_lt_of_le (Nat.le_trans (pairMin_le_left a) (pairMax_ge_left a)) with
    | .inl e => .inr (.inr (.inr (.inr (.inr (.inr ⟨g1, e, l2⟩)))))
    | .inr l => .inr (.inr (.inr (.inr (.inr (.inl ⟨g1, l, l2⟩)))))
  | .inr (.inr g1), .inr (.inl e2) => .inr (.inl ⟨Nat.le_of_lt g1, Nat.le_of_eq e2.symm, .inl g1⟩)
  | .inr (.inr g1), .inr (.inr g2) => .inr (.inl ⟨Nat.le_of_lt g1, Nat.le_of_lt g2, .inl g1⟩)

/-- The order embedding `0 ↦ v0`, `1 ↦ v1`, `2 ↦ v2`, `n + 3 ↦ v3 + n`. -/
def embed4 (v0 v1 v2 v3 : Nat) : Nat → Nat
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | n + 3 => v3 + n

theorem embed4_move (v0 v1 v2 v3 : Nat) (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3) :
    OrdinalMove (embed4 v0 v1 v2 v3) :=
  ordinalMove_of_step fun n => match n with
    | 0 => h01
    | 1 => h12
    | 2 => h23
    | n + 3 => Nat.lt_succ_self (v3 + n)

section Characterization

variable {le : TwoOutcomePair → TwoOutcomePair → Prop}

theorem sorted_left (anon : SwapInvariant le) (a b : TwoOutcomePair) : le (sorted a) b ↔ le a b :=
  match Nat.decLe a.first a.second with
  | isTrue h => Iff.of_eq (congrArg (fun x => le x b) (sorted_eq_self h))
  | isFalse h => (Iff.of_eq (congrArg (fun x => le x b) (sorted_eq_swap h))).trans (anon a b).1

theorem sorted_right (anon : SwapInvariant le) (a b : TwoOutcomePair) : le a (sorted b) ↔ le a b :=
  match Nat.decLe b.first b.second with
  | isTrue h => Iff.of_eq (congrArg (fun x => le a x) (sorted_eq_self h))
  | isFalse h => (Iff.of_eq (congrArg (fun x => le a x) (sorted_eq_swap h))).trans (anon a b).2

theorem le_sorted (anon : SwapInvariant le) {a b : TwoOutcomePair} :
    le (sorted a) (sorted b) ↔ le a b :=
  (sorted_left anon a (sorted b)).trans (sorted_right anon a b)

theorem strict_sorted (anon : SwapInvariant le) {a b : TwoOutcomePair} :
    StrictAbove le (sorted a) (sorted b) ↔ StrictAbove le a b :=
  and_congr (le_sorted anon) (not_congr (le_sorted anon))

theorem same_sorted_le (anon : SwapInvariant le) (refl : ∀ a, le a a) {a b : TwoOutcomePair}
    (e1 : pairMin a = pairMin b) (e2 : pairMax a = pairMax b) : le a b :=
  (le_sorted anon).mp (Eq.subst (motive := fun x => le (sorted a) x) (sorted_congr e1 e2) (refl (sorted a)))

theorem pareto_sorted (anon : SwapInvariant le) (pareto : ParetoFor le) {a b : TwoOutcomePair}
    (dom : SortedDom a b) : StrictAbove le a b :=
  (strict_sorted anon).mp (pareto (sorted a) (sorted b) dom)

theorem strict_of_le_iff {x y u v : TwoOutcomePair} (h : (le x y ↔ le u v) ∧ (le y x ↔ le v u)) :
    (StrictAbove le x y ↔ StrictAbove le u v) ∧ (StrictAbove le y x ↔ StrictAbove le v u) :=
  ⟨and_congr h.2 (not_congr h.1), and_congr h.1 (not_congr h.2)⟩

/-- A four-valued nested configuration is carried to `(0, 3)` against `(1, 2)`. -/
theorem nestedFour_le (inv : InvariantUnder OrdinalMove le) {a b : TwoOutcomePair}
    (h : NestedFour a b) :
    (le (sorted a) (sorted b) ↔ le ⟨0, 3⟩ ⟨1, 2⟩) ∧ (le (sorted b) (sorted a) ↔ le ⟨1, 2⟩ ⟨0, 3⟩) :=
  match h with
  | ⟨h1, h2, h3⟩ =>
    have m := embed4_move _ _ _ _ h1 h2 h3
    ⟨inv _ m ⟨0, 3⟩ ⟨1, 2⟩, inv _ m ⟨1, 2⟩ ⟨0, 3⟩⟩

/-- A three-valued nested configuration is carried to `(0, 2)` against `(1, 1)`. -/
theorem nestedThree_le (inv : InvariantUnder OrdinalMove le) {a b : TwoOutcomePair}
    (h : NestedThree a b) :
    (le (sorted a) (sorted b) ↔ le ⟨0, 2⟩ ⟨1, 1⟩) ∧ (le (sorted b) (sorted a) ↔ le ⟨1, 1⟩ ⟨0, 2⟩) :=
  match h with
  | ⟨h1, e, h3⟩ =>
    have m := embed4_move _ _ _ (pairMax a + 1) h1 (Nat.lt_of_le_of_lt (Nat.le_of_eq e) h3)
      (Nat.lt_succ_self _)
    have sb : sorted b = ⟨pairMin b, pairMin b⟩ :=
      congrArg (fun y => (⟨pairMin b, y⟩ : TwoOutcomePair)) e.symm
    Eq.subst (motive := fun y => (le (sorted a) y ↔ le ⟨0, 2⟩ ⟨1, 1⟩) ∧
        (le y (sorted a) ↔ le ⟨1, 1⟩ ⟨0, 2⟩)) sb.symm
      ⟨inv _ m ⟨0, 2⟩ ⟨1, 1⟩, inv _ m ⟨1, 1⟩ ⟨0, 2⟩⟩

variable (trans : ∀ {a b c}, le a b → le b c → le a c) (pareto : ParetoFor le)
  (inv : InvariantUnder OrdinalMove le)

include trans pareto inv in
/-- `(0, 3)` and `(1, 2)` are not indifferent: else `(1, 3)` would be indifferent to `(1, 2)`. -/
theorem no_tie_four : ¬ (le ⟨0, 3⟩ ⟨1, 2⟩ ∧ le ⟨1, 2⟩ ⟨0, 3⟩) := fun ⟨h1, h2⟩ =>
  have m1 := embed4_move 0 1 2 4 (by decide) (by decide) (by decide)
  have m2 := embed4_move 0 1 3 4 (by decide) (by decide) (by decide)
  have x : le ⟨0, 4⟩ ⟨1, 2⟩ := (inv _ m1 ⟨0, 3⟩ ⟨1, 2⟩).mpr h1
  have y : le ⟨1, 3⟩ ⟨0, 4⟩ := (inv _ m2 ⟨1, 2⟩ ⟨0, 3⟩).mpr h2
  (pareto ⟨1, 3⟩ ⟨1, 2⟩ (by decide)).2 (trans y x)

include trans pareto inv in
/-- `(0, 2)` and `(1, 1)` are not indifferent: else `(2, 2)` would be indifferent to `(1, 1)`. -/
theorem no_tie_three : ¬ (le ⟨0, 2⟩ ⟨1, 1⟩ ∧ le ⟨1, 1⟩ ⟨0, 2⟩) := fun ⟨h1, h2⟩ =>
  have m1 := embed4_move 0 1 3 4 (by decide) (by decide) (by decide)
  have m2 := embed4_move 0 2 3 4 (by decide) (by decide) (by decide)
  have x : le ⟨0, 3⟩ ⟨1, 1⟩ := (inv _ m1 ⟨0, 2⟩ ⟨1, 1⟩).mpr h1
  have y : le ⟨2, 2⟩ ⟨0, 3⟩ := (inv _ m2 ⟨1, 1⟩ ⟨0, 2⟩).mpr h2
  (pareto ⟨2, 2⟩ ⟨1, 1⟩ (by decide)).2 (trans y x)

include trans pareto inv in
/-- Leximin on four values with leximax on three is refuted by the cycle
`(1, 2) > (0, 3) > (2, 2) > (1, 2)`. -/
theorem no_min_four_max_three (c4 : StrictAbove le ⟨1, 2⟩ ⟨0, 3⟩)
    (c3 : StrictAbove le ⟨0, 2⟩ ⟨1, 1⟩) : False :=
  have m := embed4_move 0 2 3 4 (by decide) (by decide) (by decide)
  have y : le ⟨2, 2⟩ ⟨0, 3⟩ := (inv _ m ⟨1, 1⟩ ⟨0, 2⟩).mpr c3.1
  (pareto ⟨2, 2⟩ ⟨1, 2⟩ (by decide)).2 (trans y c4.1)

include trans pareto inv in
/-- Leximax on four values with leximin on three is refuted by the cycle
`(0, 3) > (1, 2) > (1, 1) > (0, 3)`. -/
theorem no_max_four_min_three (c4 : StrictAbove le ⟨0, 3⟩ ⟨1, 2⟩)
    (c3 : StrictAbove le ⟨1, 1⟩ ⟨0, 2⟩) : False :=
  have m := embed4_move 0 1 3 4 (by decide) (by decide) (by decide)
  have z : le ⟨1, 1⟩ ⟨0, 3⟩ := trans (pareto ⟨1, 2⟩ ⟨1, 1⟩ (by decide)).1 c4.1
  c3.2 ((inv _ m ⟨1, 1⟩ ⟨0, 2⟩).mp z)

omit trans

theorem lexMin_not_of_lt {a b : TwoOutcomePair} (h : pairMin a < pairMin b) : ¬ LexiMinBetter a b :=
  fun lex => match lex with
    | .inl lt => nlt_lt h lt
    | .inr ⟨e, _⟩ => lt_ne h e.symm

theorem lexMax_not_of_lt {a b : TwoOutcomePair} (h : pairMax a < pairMax b) : ¬ LexiMaxBetter a b :=
  fun lex => match lex with
    | .inl lt => nlt_lt h lt
    | .inr ⟨e, _⟩ => lt_ne h e.symm

include pareto inv in
/-- Given the canonical leximin verdicts, every leximin preference is a strict preference. -/
theorem leximin_forward (anon : SwapInvariant le) (c4 : StrictAbove le ⟨1, 2⟩ ⟨0, 3⟩)
    (c3 : StrictAbove le ⟨1, 1⟩ ⟨0, 2⟩) (a b : TwoOutcomePair) (lex : LexiMinBetter a b) :
    StrictAbove le a b :=
  match classify a b with
  | .inl ⟨e1, e2⟩ => absurd lex fun lex => match lex with
    | .inl lt => lt_ne lt e1.symm
    | .inr ⟨_, lt⟩ => lt_ne lt e2.symm
  | .inr (.inl dom) => pareto_sorted anon pareto dom
  | .inr (.inr (.inl ⟨h1, h2, _⟩)) => absurd lex fun lex => match lex with
    | .inl lt => nlt_le h1 lt
    | .inr ⟨_, lt⟩ => nlt_le h2 lt
  | .inr (.inr (.inr (.inl n4))) => absurd lex (lexMin_not_of_lt n4.1)
  | .inr (.inr (.inr (.inr (.inl n3)))) => absurd lex (lexMin_not_of_lt n3.1)
  | .inr (.inr (.inr (.inr (.inr (.inl n4))))) =>
    (strict_sorted anon).mp ((strict_of_le_iff (nestedFour_le inv n4)).2.mpr c4)
  | .inr (.inr (.inr (.inr (.inr (.inr n3))))) =>
    (strict_sorted anon).mp ((strict_of_le_iff (nestedThree_le inv n3)).2.mpr c3)

include pareto inv in
/-- Given the canonical leximax verdicts, every leximax preference is a strict preference. -/
theorem leximax_forward (anon : SwapInvariant le) (c4 : StrictAbove le ⟨0, 3⟩ ⟨1, 2⟩)
    (c3 : StrictAbove le ⟨0, 2⟩ ⟨1, 1⟩) (a b : TwoOutcomePair) (lex : LexiMaxBetter a b) :
    StrictAbove le a b :=
  match classify a b with
  | .inl ⟨e1, e2⟩ => absurd lex fun lex => match lex with
    | .inl lt => lt_ne lt e2.symm
    | .inr ⟨_, lt⟩ => lt_ne lt e1.symm
  | .inr (.inl dom) => pareto_sorted anon pareto dom
  | .inr (.inr (.inl ⟨h1, h2, _⟩)) => absurd lex fun lex => match lex with
    | .inl lt => nlt_le h2 lt
    | .inr ⟨_, lt⟩ => nlt_le h1 lt
  | .inr (.inr (.inr (.inl n4))) =>
    (strict_sorted anon).mp ((strict_of_le_iff (nestedFour_le inv n4)).1.mpr c4)
  | .inr (.inr (.inr (.inr (.inl n3)))) =>
    (strict_sorted anon).mp ((strict_of_le_iff (nestedThree_le inv n3)).1.mpr c3)
  | .inr (.inr (.inr (.inr (.inr (.inl n4))))) => absurd lex (lexMax_not_of_lt n4.2.2)
  | .inr (.inr (.inr (.inr (.inr (.inr n3))))) => absurd lex (lexMax_not_of_lt n3.2.2)

omit pareto inv

/-- A rule's strict preferences are exactly a lexicographic rule's, once every lexicographic
preference is strict. -/
theorem iff_of_forward (anon : SwapInvariant le) (refl : ∀ a, le a a)
    {Lex : TwoOutcomePair → TwoOutcomePair → Prop}
    (trich : ∀ a b, Lex a b ∨ Lex b a ∨ (pairMin a = pairMin b ∧ pairMax a = pairMax b))
    (fwd : ∀ a b, Lex a b → StrictAbove le a b) : ∀ a b, StrictAbove le a b ↔ Lex a b :=
  fun a b => ⟨fun s => match trich a b with
      | .inl h => h
      | .inr (.inl h) => absurd s.1 (fwd b a h).2
      | .inr (.inr ⟨e1, e2⟩) => absurd (same_sorted_le anon refl e1 e2) s.2,
    fwd a b⟩

/-- A reflexive anonymous relation whose strict part is a lexicographic rule is, as a weak
relation, "not strictly below by that rule". -/
theorem weak_iff_not_lex (anon : SwapInvariant le) (refl : ∀ a, le a a)
    {Lex : TwoOutcomePair → TwoOutcomePair → Prop}
    (trich : ∀ a b, Lex a b ∨ Lex b a ∨ (pairMin a = pairMin b ∧ pairMax a = pairMax b))
    (strict : ∀ a b, StrictAbove le a b ↔ Lex a b) : ∀ a b, le a b ↔ ¬ Lex a b :=
  fun a b => ⟨fun h lex => ((strict a b).mpr lex).2 h,
    fun nl => match trich a b with
      | .inl h => absurd h nl
      | .inr (.inl h) => ((strict b a).mpr h).1
      | .inr (.inr ⟨e1, e2⟩) => same_sorted_le anon refl e1 e2⟩

end Characterization

theorem minTrich (a b : TwoOutcomePair) :
    LexiMinBetter a b ∨ LexiMinBetter b a ∨ (pairMin a = pairMin b ∧ pairMax a = pairMax b) :=
  lexTrich (pairMin a) (pairMax a) (pairMin b) (pairMax b)

theorem maxTrich (a b : TwoOutcomePair) :
    LexiMaxBetter a b ∨ LexiMaxBetter b a ∨ (pairMin a = pairMin b ∧ pairMax a = pairMax b) :=
  match lexTrich (pairMax a) (pairMin a) (pairMax b) (pairMin b) with
  | .inl h => .inl h
  | .inr (.inl h) => .inr (.inl h)
  | .inr (.inr ⟨e1, e2⟩) => .inr (.inr ⟨e2, e1⟩)

/-- **Indifference only between a pair and its swap.** Under anonymity, strong Pareto and ordinal
invariance, a transitive relation (no reflexivity or totality needed) holds both ways between two
pairs only when their sorted values agree. Derived, not assumed. -/
theorem only_permutations_indifferent {le : TwoOutcomePair → TwoOutcomePair → Prop}
    (trans : ∀ {a b c}, le a b → le b c → le a c) (anon : SwapInvariant le)
    (pareto : ParetoFor le) (inv : InvariantUnder OrdinalMove le) :
    ∀ a b, le a b → le b a → pairMin a = pairMin b ∧ pairMax a = pairMax b :=
  fun a b ab ba =>
    have nt4 := no_tie_four (le := le) trans pareto inv
    have nt3 := no_tie_three (le := le) trans pareto inv
    have sab : le (sorted a) (sorted b) := (le_sorted anon).mpr ab
    have sba : le (sorted b) (sorted a) := (le_sorted anon).mpr ba
    match classify a b with
    | .inl e => e
    | .inr (.inl dom) => absurd ab (pareto_sorted anon pareto dom).2
    | .inr (.inr (.inl dom)) => absurd ba (pareto_sorted anon pareto dom).2
    | .inr (.inr (.inr (.inl n4))) =>
      (nt4 ⟨(nestedFour_le inv n4).1.mp sab, (nestedFour_le inv n4).2.mp sba⟩).elim
    | .inr (.inr (.inr (.inr (.inl n3)))) =>
      (nt3 ⟨(nestedThree_le inv n3).1.mp sab, (nestedThree_le inv n3).2.mp sba⟩).elim
    | .inr (.inr (.inr (.inr (.inr (.inl n4))))) =>
      (nt4 ⟨(nestedFour_le inv n4).1.mp sba, (nestedFour_le inv n4).2.mp sab⟩).elim
    | .inr (.inr (.inr (.inr (.inr (.inr n3))))) =>
      (nt3 ⟨(nestedThree_le inv n3).1.mp sba, (nestedThree_le inv n3).2.mp sab⟩).elim

/-- **Under ordinal level comparability the rule is leximin or leximax.** A weak order on
two-person pairs that is anonymous, strongly Paretian and invariant under every common ordinal move
ranks strictly exactly as leximin, or exactly as leximax. Which one is decided by `R` at `(0, 3)`
against `(1, 2)`. -/
theorem leximin_or_leximax (R : TotalPreorder TwoOutcomePair) (anon : SwapInvariant R.le)
    (pareto : StrongPareto R) (inv : InvariantUnder OrdinalMove R.le) :
    (∀ a b, Better R a b ↔ LexiMinBetter a b) ∨ (∀ a b, Better R a b ↔ LexiMaxBetter a b) :=
  have nt4 := no_tie_four (le := R.le) R.trans pareto inv
  have nt3 := no_tie_three (le := R.le) R.trans pareto inv
  match R.total ⟨0, 3⟩ ⟨1, 2⟩, R.total ⟨0, 2⟩ ⟨1, 1⟩ with
  | .inl h4, .inl h3 =>
    .inl (iff_of_forward anon R.refl minTrich
      (leximin_forward pareto inv anon ⟨h4, fun h => nt4 ⟨h4, h⟩⟩ ⟨h3, fun h => nt3 ⟨h3, h⟩⟩))
  | .inr h4, .inr h3 =>
    .inr (iff_of_forward anon R.refl maxTrich
      (leximax_forward pareto inv anon ⟨h4, fun h => nt4 ⟨h, h4⟩⟩ ⟨h3, fun h => nt3 ⟨h, h3⟩⟩))
  | .inl h4, .inr h3 =>
    (no_min_four_max_three (le := R.le) R.trans pareto inv ⟨h4, fun h => nt4 ⟨h4, h⟩⟩
      ⟨h3, fun h => nt3 ⟨h, h3⟩⟩).elim
  | .inr h4, .inl h3 =>
    (no_max_four_min_three (le := R.le) R.trans pareto inv ⟨h4, fun h => nt4 ⟨h, h4⟩⟩
      ⟨h3, fun h => nt3 ⟨h3, h⟩⟩).elim

/-- **The ordinal rung, as a characterization.** A weak order on two-person pairs meets anonymity,
strong Pareto and ordinal invariance exactly when it equals, pair by pair, leximin's weak order or
leximax's. The forward direction is `leximin_or_leximax` with `weak_iff_not_lex`; the reverse
moves `leximin_meets` or `leximax_meets` along the pointwise equivalence. -/
theorem ordinal_admissible_iff (R : TotalPreorder TwoOutcomePair) :
    OrdinalAdmissible R ↔
      (∀ a b, R.le a b ↔ leximin.le a b) ∨ (∀ a b, R.le a b ↔ leximax.le a b) :=
  ⟨fun ⟨anon, pareto, inv⟩ => match leximin_or_leximax R anon pareto inv with
    | .inl h => .inl fun a b =>
        (weak_iff_not_lex anon R.refl minTrich h a b).trans
          (weak_iff_not_lex leximin_meets.1 leximin.refl minTrich (fun _ _ => leximin_better) a b).symm
    | .inr h => .inr fun a b =>
        (weak_iff_not_lex anon R.refl maxTrich h a b).trans
          (weak_iff_not_lex leximax_meets.1 leximax.refl maxTrich (fun _ _ => leximax_better) a b).symm,
   fun h => match h with
    | .inl same => ⟨swapInvariant_of_iff same leximin_meets.1, paretoFor_of_iff same leximin_meets.2.1,
        invariantUnder_of_iff same leximin_meets.2.2⟩
    | .inr same => ⟨swapInvariant_of_iff same leximax_meets.1, paretoFor_of_iff same leximax_meets.2.1,
        invariantUnder_of_iff same leximax_meets.2.2⟩⟩

/-- **At the ordinal rung the verdict between `courseA` and `courseB` is always strict**, and it is
the verdict the order gives at `(0, 3)` against `(1, 2)`: `courseA = (4, 0)` against
`courseB = (2, 1)` is a four-valued nested configuration, carried there by an order embedding. -/
theorem ordinal_rung_verdict (R : TotalPreorder TwoOutcomePair) (adm : OrdinalAdmissible R) :
    (Better R courseA courseB ↔ Better R ⟨0, 3⟩ ⟨1, 2⟩) ∧
    (Better R courseB courseA ↔ Better R ⟨1, 2⟩ ⟨0, 3⟩) ∧
    (Better R courseA courseB ∨ Better R courseB courseA) :=
  match adm with
  | ⟨anon, pareto, inv⟩ =>
    have n4 : NestedFour courseA courseB := by decide
    have tr := strict_of_le_iff (nestedFour_le inv n4)
    have ab : Better R courseA courseB ↔ Better R ⟨0, 3⟩ ⟨1, 2⟩ := (strict_sorted anon).symm.trans tr.1
    have ba : Better R courseB courseA ↔ Better R ⟨1, 2⟩ ⟨0, 3⟩ := (strict_sorted anon).symm.trans tr.2
    have nt4 := no_tie_four (le := R.le) R.trans pareto inv
    ⟨ab, ba, match R.total ⟨0, 3⟩ ⟨1, 2⟩ with
      | .inl h => .inr (ba.mpr ⟨h, fun h' => nt4 ⟨h, h'⟩⟩)
      | .inr h => .inl (ab.mpr ⟨h, fun h' => nt4 ⟨h', h⟩⟩)⟩

/-- **Both verdicts occur at the ordinal rung**: leximax ranks `courseA` above `courseB`, leximin
`courseB` above `courseA`, and both are admissible. -/
theorem ordinal_rung_both_verdicts :
    (∃ R, OrdinalAdmissible R ∧ Better R courseA courseB) ∧
    (∃ R, OrdinalAdmissible R ∧ Better R courseB courseA) :=
  ⟨⟨leximax, leximax_meets, leximax_better.mpr (by decide)⟩,
   ⟨leximin, leximin_meets, leximin_better.mpr (by decide)⟩⟩

/-! ### Each premise does work -/

/-- Weak sorted dominance: a preorder, not total. -/
@[reducible] def weakSortedDominance : Preorder TwoOutcomePair where
  le a b := pairMin a ≤ pairMin b ∧ pairMax a ≤ pairMax b
  refl _ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  trans := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨Nat.le_trans h1 h3, Nat.le_trans h2 h4⟩

/-- **Totality is needed.** Weak sorted dominance is anonymous, strongly Paretian and ordinally
invariant, is not total at `(1, 2)`, `(0, 3)`, and its strict part is neither rule there. -/
theorem totality_needed :
    SwapInvariant weakSortedDominance.le ∧ ParetoFor weakSortedDominance.le ∧
    InvariantUnder OrdinalMove weakSortedDominance.le ∧
    ¬ (∀ a b, weakSortedDominance.le a b ∨ weakSortedDominance.le b a) ∧
    ¬ (∀ a b, StrictAbove weakSortedDominance.le a b ↔ LexiMinBetter a b) ∧
    ¬ (∀ a b, StrictAbove weakSortedDominance.le a b ↔ LexiMaxBetter a b) :=
  ⟨fun a b => by
      show ((pairMin a.swap ≤ pairMin b ∧ pairMax a.swap ≤ pairMax b) ↔
          (pairMin a ≤ pairMin b ∧ pairMax a ≤ pairMax b)) ∧
        ((pairMin a ≤ pairMin b.swap ∧ pairMax a ≤ pairMax b.swap) ↔
          (pairMin a ≤ pairMin b ∧ pairMax a ≤ pairMax b))
      rw [pairMin_swap a, pairMax_swap a, pairMin_swap b, pairMax_swap b]
      exact ⟨Iff.rfl, Iff.rfl⟩,
   fun a b dom => match sortedDom_of_dominates a b dom with
     | ⟨h1, h2, strict⟩ => ⟨⟨h1, h2⟩, fun ⟨h3, h4⟩ => match strict with
         | .inl lt => nlt_le h3 lt
         | .inr lt => nlt_le h4 lt⟩,
   fun g move a b => by
      show (pairMin (mapBoth g a) ≤ pairMin (mapBoth g b) ∧ pairMax (mapBoth g a) ≤ pairMax (mapBoth g b)) ↔
        (pairMin a ≤ pairMin b ∧ pairMax a ≤ pairMax b)
      rw [pairMin_map move a, pairMin_map move b, pairMax_map move a, pairMax_map move b]
      exact and_congr (move _ _) (move _ _),
   fun tot => match tot ⟨1, 2⟩ ⟨0, 3⟩ with
     | .inl h => absurd h (by decide)
     | .inr h => absurd h (by decide),
   fun h => absurd ((h ⟨1, 2⟩ ⟨0, 3⟩).mpr (by decide)) (by decide),
   fun h => absurd ((h ⟨0, 3⟩ ⟨1, 2⟩).mpr (by decide)) (by decide)⟩

/-- The pattern-split rule's strict part on sorted values: dominance, or leximin's verdict on a
four-valued nested pair, or leximax's verdict on a three-valued one. -/
abbrev splitQ (m1 M1 m2 M2 : Nat) : Prop :=
  (m2 ≤ m1 ∧ M2 ≤ M1 ∧ (m2 < m1 ∨ M2 < M1)) ∨ (m2 < m1 ∧ m1 < M1 ∧ M1 < M2) ∨
    (m1 < m2 ∧ m2 = M2 ∧ M2 < M1)

/-- The pattern-split rule's weak part. -/
abbrev splitLe (a b : TwoOutcomePair) : Prop :=
  ¬ splitQ (pairMin a) (pairMax a) (pairMin b) (pairMax b)

theorem splitQ_asymm {m1 M1 m2 M2 : Nat} (h : splitQ m1 M1 m2 M2) (h' : splitQ m2 M2 m1 M1) :
    False :=
  match h, h' with
  | .inl ⟨_, _, s⟩, .inl ⟨y1, y2, _⟩ => match s with
    | .inl lt => nlt_le y1 lt
    | .inr lt => nlt_le y2 lt
  | .inl ⟨x1, _, _⟩, .inr (.inl ⟨c1, _, _⟩) => nlt_le x1 c1
  | .inl ⟨_, x2, _⟩, .inr (.inr ⟨_, _, d3⟩) => nlt_le x2 d3
  | .inr (.inl ⟨p1, _, _⟩), .inl ⟨y1, _, _⟩ => nlt_le y1 p1
  | .inr (.inl ⟨p1, _, _⟩), .inr (.inl ⟨c1, _, _⟩) => nlt_lt c1 p1
  | .inr (.inl ⟨_, p2, _⟩), .inr (.inr ⟨_, e, _⟩) => lt_ne p2 e
  | .inr (.inr ⟨_, _, q3⟩), .inl ⟨_, y2, _⟩ => nlt_le y2 q3
  | .inr (.inr ⟨_, q2, _⟩), .inr (.inl ⟨_, c2, _⟩) => lt_ne c2 q2
  | .inr (.inr ⟨q1, _, _⟩), .inr (.inr ⟨d1, _, _⟩) => nlt_lt q1 d1

theorem splitQ_invariant {g : Nat → Nat} (move : OrdinalMove g) (m1 M1 m2 M2 : Nat) :
    splitQ (g m1) (g M1) (g m2) (g M2) ↔ splitQ m1 M1 m2 M2 :=
  have lt := UnreadStandings.lt_relabelled move
  have eq := UnreadStandings.eq_relabelled move
  or_congr (and_congr (move _ _) (and_congr (move _ _) (or_congr (lt _ _) (lt _ _))))
    (or_congr (and_congr (lt _ _) (and_congr (lt _ _) (lt _ _)))
      (and_congr (lt _ _) (and_congr (eq _ _) (lt _ _))))

/-- **Transitivity is needed.** The pattern-split rule is reflexive, total, anonymous, strongly
Paretian and ordinally invariant; it is not transitive (`(1, 2)` is at most `(2, 2)`, which is at
most `(0, 3)`, yet `(1, 2)` is strictly above `(0, 3)`); and its strict part differs from
leximax at `(1, 2)` against `(0, 3)` and from leximin at `(0, 2)` against `(1, 1)`. -/
theorem transitivity_needed :
    (∀ a, splitLe a a) ∧ (∀ a b, splitLe a b ∨ splitLe b a) ∧ SwapInvariant splitLe ∧
    ParetoFor splitLe ∧ InvariantUnder OrdinalMove splitLe ∧
    (splitLe ⟨1, 2⟩ ⟨2, 2⟩ ∧ splitLe ⟨2, 2⟩ ⟨0, 3⟩ ∧ ¬ splitLe ⟨1, 2⟩ ⟨0, 3⟩) ∧
    ¬ (∀ a b, StrictAbove splitLe a b ↔ LexiMinBetter a b) ∧
    ¬ (∀ a b, StrictAbove splitLe a b ↔ LexiMaxBetter a b) :=
  ⟨fun _ h => splitQ_asymm h h,
   fun a b => match (inferInstance : Decidable (splitQ (pairMin a) (pairMax a) (pairMin b) (pairMax b))) with
     | isTrue h => .inr fun h' => splitQ_asymm h h'
     | isFalse h => .inl h,
   fun a b => by
     show (¬ splitQ (pairMin a.swap) (pairMax a.swap) (pairMin b) (pairMax b) ↔
         ¬ splitQ (pairMin a) (pairMax a) (pairMin b) (pairMax b)) ∧
       (¬ splitQ (pairMin a) (pairMax a) (pairMin b.swap) (pairMax b.swap) ↔
         ¬ splitQ (pairMin a) (pairMax a) (pairMin b) (pairMax b))
     rw [pairMin_swap a, pairMax_swap a, pairMin_swap b, pairMax_swap b]
     exact ⟨Iff.rfl, Iff.rfl⟩,
   fun a b dom => ⟨fun h' => splitQ_asymm (.inl (sortedDom_of_dominates a b dom)) h',
     fun n => n (.inl (sortedDom_of_dominates a b dom))⟩,
   fun g move a b => by
     show ¬ splitQ (pairMin (mapBoth g a)) (pairMax (mapBoth g a)) (pairMin (mapBoth g b))
         (pairMax (mapBoth g b)) ↔ ¬ splitQ (pairMin a) (pairMax a) (pairMin b) (pairMax b)
     rw [pairMin_map move a, pairMax_map move a, pairMin_map move b, pairMax_map move b]
     exact not_congr (splitQ_invariant move _ _ _ _),
   by decide,
   fun h => absurd ((h ⟨0, 2⟩ ⟨1, 1⟩).mp (by decide)) (by decide),
   fun h => absurd ((h ⟨1, 2⟩ ⟨0, 3⟩).mp (by decide)) (by decide)⟩

/-- Leximin reversed. -/
abbrev reversedLeximin : TotalPreorder TwoOutcomePair := reversePre leximin

/-- **Strong Pareto is needed.** Reversed leximin is anonymous and ordinally invariant, not
Paretian at `(1, 1)` over `(0, 0)`, and ranks `(0, 0)` above `(1, 1)`, against both rules. -/
theorem pareto_needed :
    SwapInvariant reversedLeximin.le ∧ InvariantUnder OrdinalMove reversedLeximin.le ∧
    ¬ StrongPareto reversedLeximin ∧
    ¬ (∀ a b, Better reversedLeximin a b ↔ LexiMinBetter a b) ∧
    ¬ (∀ a b, Better reversedLeximin a b ↔ LexiMaxBetter a b) :=
  ⟨reversePre_swap leximin_meets.1, reversePre_invariant leximin_meets.2.2,
   fun p => absurd (p ⟨1, 1⟩ ⟨0, 0⟩ (by decide)) (by decide),
   fun h => absurd ((h ⟨0, 0⟩ ⟨1, 1⟩).mp (by decide)) (by decide),
   fun h => absurd ((h ⟨0, 0⟩ ⟨1, 1⟩).mp (by decide)) (by decide)⟩

/-- Maximin: the weak order by the smaller value alone. -/
abbrev maximin : TotalPreorder TwoOutcomePair := natPre pairMin

/-- **Strong Pareto, not weak Pareto, is needed.** Maximin is a weak order, anonymous, ordinally
invariant and weakly Paretian; its strict part is the stock `FloorBetter`; it is not strongly
Paretian (`(0, 3)` is not above `(0, 2)`); and its strict part is neither rule: it does not rank
`(0, 3)` above `(0, 2)` as leximin does, and it ranks `(1, 2)` above `(0, 3)`, which leximax does
not. -/
theorem weak_pareto_not_enough :
    SwapInvariant maximin.le ∧ InvariantUnder OrdinalMove maximin.le ∧ WeakPareto maximin.le ∧
    (∀ a b, Better maximin a b ↔ FloorBetter a b) ∧ ¬ StrongPareto maximin ∧
    ¬ (∀ a b, Better maximin a b ↔ LexiMinBetter a b) ∧
    ¬ (∀ a b, Better maximin a b ↔ LexiMaxBetter a b) :=
  ⟨natPre_swap pairMin_swap, natPre_invariant pairMin_commutes,
   fun a b h1 h2 => natPre_strict.mpr (le_pairMin (m := pairMin b + 1)
     (Nat.lt_of_le_of_lt (pairMin_le_left b) h1) (Nat.lt_of_le_of_lt (pairMin_le_right b) h2)),
   fun _ _ => natPre_strict,
   fun p => absurd (p ⟨0, 3⟩ ⟨0, 2⟩ (by decide)) (by decide),
   fun h => absurd ((h ⟨0, 3⟩ ⟨0, 2⟩).mpr (by decide)) (by decide),
   fun h => absurd ((h ⟨1, 2⟩ ⟨0, 3⟩).mp (by decide)) (by decide)⟩

/-- Leximin with ties broken by the first person's value. -/
abbrev refinedLeximin : TotalPreorder TwoOutcomePair :=
  lexPre pairMin (lexPre pairMax (natPre TwoOutcomePair.first))

/-- **Anonymity is needed.** Leximin refined by the first person's value is strongly Paretian and
ordinally invariant, not anonymous, and ranks `(1, 0)` above `(0, 1)`, against both rules. -/
theorem anonymity_needed :
    StrongPareto refinedLeximin ∧ InvariantUnder OrdinalMove refinedLeximin.le ∧
    ¬ SwapInvariant refinedLeximin.le ∧
    ¬ (∀ a b, Better refinedLeximin a b ↔ LexiMinBetter a b) ∧
    ¬ (∀ a b, Better refinedLeximin a b ↔ LexiMaxBetter a b) :=
  ⟨fun a b dom => match componentMonotone_of_sortedMonotone lexiMinBetter_sortedMonotone a b dom with
     | .inl lt => (lexPre_strict (k := pairMin) (Q := lexPre pairMax (natPre TwoOutcomePair.first))).mpr
         (.inl lt)
     | .inr ⟨e, lt⟩ => (lexPre_strict (k := pairMin) (Q := lexPre pairMax (natPre TwoOutcomePair.first))).mpr
         (.inr ⟨e, (lexPre_strict (k := pairMax) (Q := natPre TwoOutcomePair.first)).mpr (.inl lt)⟩),
   lexPre_invariant pairMin_commutes (lexPre_invariant pairMax_commutes (natPre_invariant first_commutes)),
   fun sw => absurd ((sw ⟨1, 0⟩ ⟨0, 1⟩).1.mp (by decide)) (by decide),
   fun h => absurd ((h ⟨1, 0⟩ ⟨0, 1⟩).mp (by decide)) (by decide),
   fun h => absurd ((h ⟨1, 0⟩ ⟨0, 1⟩).mp (by decide)) (by decide)⟩

/-- **Ordinal invariance is needed.** The sum order is a weak order, anonymous and strongly
Paretian, is not ordinally invariant (`lift` reverses it at `courseA`, `courseB`), and differs from
leximin at `courseA`, `courseB` and from leximax at `(2, 2)`, `(0, 3)`. In this weak-order form the
sum's ties are indifference, so no tie-break is needed. -/
theorem invariance_needed :
    SwapInvariant sumOrder.le ∧ StrongPareto sumOrder ∧
    ¬ InvariantUnder OrdinalMove sumOrder.le ∧
    ¬ (∀ a b, Better sumOrder a b ↔ LexiMinBetter a b) ∧
    ¬ (∀ a b, Better sumOrder a b ↔ LexiMaxBetter a b) :=
  ⟨natPre_swap pairSum_swap,
   fun _ _ dom => natPre_strict.mpr (pairSum_lt_of_dominates dom),
   fun inv => absurd ((inv lift lift_ordinal courseA courseB).mp (by decide)) (by decide),
   fun h => absurd ((h courseA courseB).mp (by decide)) (by decide),
   fun h => absurd ((h ⟨2, 2⟩ ⟨0, 3⟩).mp (by decide)) (by decide)⟩

/-- **No dynamics-only law entails either verdict at the ordinal rung.** The stock idiom: by
`Kernel.Modal.ParamIndep.entails_iff_universal` at a law of the dynamics alone, entailment is the
claim for every admissible order, which leximin refutes for one verdict and leximax for the other
(`ordinal_rung_both_verdicts`). The law cannot mention the order, so it is idle here; the content
is `ordinal_rung_both_verdicts`. -/
theorem ordinal_level_not_entails_either {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (R : TotalPreorder TwoOutcomePair), law d' → SwapInvariant R.le → StrongPareto R →
        InvariantUnder OrdinalMove R.le → Better R courseA courseB) ∧
    ¬ (∀ d' (R : TotalPreorder TwoOutcomePair), law d' → SwapInvariant R.le → StrongPareto R →
        InvariantUnder OrdinalMove R.le → Better R courseB courseA) :=
  have ind := Kernel.Modal.paramIndep_of_dynamics (V := TotalPreorder TwoOutcomePair) law
  ⟨fun entails => match ordinal_rung_both_verdicts.2 with
     | ⟨R, ⟨sw, p, iv⟩, ba⟩ =>
       ba.2 (((Kernel.Modal.ParamIndep.entails_iff_universal ind (v := R) holds
         (Target := fun R => SwapInvariant R.le → StrongPareto R → InvariantUnder OrdinalMove R.le →
           Better R courseA courseB)).mp fun d' R' h => entails d' R' h) R sw p iv).1,
   fun entails => match ordinal_rung_both_verdicts.1 with
     | ⟨R, ⟨sw, p, iv⟩, ab⟩ =>
       ab.2 (((Kernel.Modal.ParamIndep.entails_iff_universal ind (v := R) holds
         (Target := fun R => SwapInvariant R.le → StrongPareto R → InvariantUnder OrdinalMove R.le →
           Better R courseB courseA)).mp fun d' R' h => entails d' R' h) R sw p iv).1⟩

/-! ### Whole-number scores of the two rules -/

/-- **Leximin on whole-number pairs has no whole-number representation**: `(0, n)` rises without
end below `(1, 1)`. A case of `ScaleTypes.no_representation_above_ascent`. -/
theorem leximin_no_whole_score : ¬ ∃ φ : TwoOutcomePair → Nat, Represents leximin.le φ :=
  fun ⟨_, rep⟩ =>
    have zmin : ∀ n, pairMin ⟨0, n⟩ = 0 := fun n => if_pos (Nat.zero_le n)
    have zmax : ∀ n, pairMax ⟨0, n⟩ = n := fun n => if_pos (Nat.zero_le n)
    no_representation_above_ascent rep (f := fun n => ⟨0, n⟩) (x := ⟨1, 1⟩)
      (fun n h => match h with
        | .inl lt => Nat.lt_irrefl 0 (Eq.subst (motive := fun y => y < 0) (zmin (n + 1))
            (Eq.subst (motive := fun y => pairMin ⟨0, n + 1⟩ < y) (zmin n) lt))
        | .inr ⟨_, le⟩ => Nat.not_succ_le_self n
            (Eq.subst (motive := fun y => n + 1 ≤ y) (zmax n)
              (Eq.subst (motive := fun y => y ≤ pairMax ⟨0, n⟩) (zmax (n + 1)) le)))
      (fun n => .inl (Eq.subst (motive := fun y => y < pairMin ⟨1, 1⟩) (zmin n).symm (by decide)))

/-- Across two diagonals of `Learning`'s walk: a place on diagonal `M` comes before every place on
a later diagonal (through `Learning.place_lt` and `Learning.tri_mono`). -/
theorem tri_cross {x y M M' : Nat} (h : x ≤ M) (lt : M < M') :
    Learning.tri M + x < Learning.tri M' + y :=
  match le_dest h, le_dest (lt : M + 1 ≤ M') with
  | ⟨i, hM⟩, ⟨d, hM'⟩ =>
    have hM2 : M = i + x := hM.trans (Nat.add_comm x i)
    have place : Learning.tri M + x < Learning.tri (M + 1) :=
      Eq.subst (motive := fun z => Learning.tri z + x < Learning.tri (z + 1)) hM2.symm
        (Learning.place_lt i x)
    Nat.lt_of_lt_of_le place
      (Nat.le_trans
        (Eq.subst (motive := fun z => Learning.tri (M + 1) ≤ Learning.tri z) hM'.symm
          (Learning.tri_mono (M + 1) d))
        (Nat.le_add_right _ y))

/-- **Leximax on whole-number pairs has a whole-number representation**,
`Learning.tri (pairMax a) + pairMin a`. With `leximin_no_whole_score` this is the asymmetry of the
two rules on the whole numbers: under leximax only finitely many sorted pairs lie below any pair,
under leximin the pairs `(0, n)` all lie below `(1, 1)`. It comes from the values being bounded
below. (That the sorted pairs have order type `ω` under leximax and `ω²` under leximin is argued,
not proved.) -/
theorem leximax_whole_score : Represents leximax.le fun a => Learning.tri (pairMax a) + pairMin a :=
  fun a b =>
    have ha : pairMin a ≤ pairMax a := Nat.le_trans (pairMin_le_left a) (pairMax_ge_left a)
    have hb : pairMin b ≤ pairMax b := Nat.le_trans (pairMin_le_left b) (pairMax_ge_left b)
    ⟨fun h => match h with
      | .inl lt => Nat.le_of_lt (tri_cross ha lt)
      | .inr ⟨e, le⟩ =>
        Eq.subst (motive := fun y => Learning.tri (pairMax a) + pairMin a ≤ Learning.tri y + pairMin b) e
          (Nat.add_le_add_left le _),
     fun h => match trich (pairMax a) (pairMax b) with
      | .inl lt => .inl lt
      | .inr (.inl e) => .inr ⟨e, Naturals.le_of_add_le_add_left
          (Eq.subst (motive := fun y => Learning.tri (pairMax a) + pairMin a ≤ Learning.tri y + pairMin b)
            e.symm h)⟩
      | .inr (.inr lt) => absurd h (Nat.not_le_of_gt (tri_cross hb lt))⟩

/-- **Leximax's score is a place in `Learning`'s walk through all pairs.** The score
`tri (pairMax a) + pairMin a` is the place at which `Learning.pairAt` lists the pair
`(spread, pairMin a)`, where `pairMax a = spread + pairMin a` (through `Learning.pairAt_place`). So
leximax ranks sorted pairs in the order that walk lists them. -/
theorem leximax_score_place (a : TwoOutcomePair) :
    ∃ spread, pairMax a = spread + pairMin a ∧
      Learning.pairAt (Learning.tri (pairMax a) + pairMin a) = (spread, pairMin a) :=
  match le_dest (Nat.le_trans (pairMin_le_left a) (pairMax_ge_left a)) with
  | ⟨spread, e⟩ =>
    have e' : pairMax a = spread + pairMin a := e.trans (Nat.add_comm _ _)
    ⟨spread, e', Eq.subst
      (motive := fun x => Learning.pairAt (Learning.tri x + pairMin a) = (spread, pairMin a))
      e'.symm (Learning.pairAt_place spread (pairMin a))⟩

/-! ## 3. Unit comparability: the sum -/

/-- Add `c` to each person's value. -/
def shift (c a : TwoOutcomePair) : TwoOutcomePair :=
  ⟨c.first + a.first, c.second + a.second⟩

/-- The relation ignores every separate shift of each person's values. -/
def TranslationInvariant (R : TwoOutcomePair → TwoOutcomePair → Prop) : Prop :=
  ∀ c a b, R (shift c a) (shift c b) ↔ R a b

theorem translationInvariant_of_iff {le le' : TwoOutcomePair → TwoOutcomePair → Prop}
    (same : ∀ a b, le a b ↔ le' a b) (inv : TranslationInvariant le') : TranslationInvariant le :=
  fun c a b => (same _ _).trans ((inv c a b).trans (same a b).symm)

theorem pairSum_shift (c a : TwoOutcomePair) : pairSum (shift c a) = pairSum c + pairSum a :=
  add_swap_middle c.first a.first c.second a.second

section UnitRung

variable {le : TwoOutcomePair → TwoOutcomePair → Prop}

theorem unit_shift_down (inv : TranslationInvariant le) (v k t : Nat) :
    le ⟨v + t, k⟩ ⟨v, k⟩ ↔ le ⟨t, 0⟩ ⟨0, 0⟩ :=
  inv ⟨v, k⟩ ⟨t, 0⟩ ⟨0, 0⟩

theorem unit_shift_up (inv : TranslationInvariant le) (v k t : Nat) :
    le ⟨v, k⟩ ⟨v + t, k⟩ ↔ le ⟨0, 0⟩ ⟨t, 0⟩ :=
  inv ⟨v, k⟩ ⟨0, 0⟩ ⟨t, 0⟩

/-- **On one level of the second value, pairs go by the first.** Under translation invariance,
strong Pareto and reflexivity (used at `(0, 0)` only), `(u, k)` is at most `(v, k)` exactly when
`u ≤ v`. -/
theorem unit_key (refl : ∀ a, le a a) (pareto : ParetoFor le) (inv : TranslationInvariant le)
    (u v k : Nat) : le ⟨u, k⟩ ⟨v, k⟩ ↔ u ≤ v :=
  match Nat.lt_or_ge v u with
  | .inl lt => match le_dest (lt : v + 1 ≤ u) with
    | ⟨t, e⟩ =>
      have pos : 0 < 1 + t := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right 1 t)
      have e' : u = v + (1 + t) := e.trans (Nat.add_assoc v 1 t)
      have down : ¬ le ⟨1 + t, 0⟩ ⟨0, 0⟩ :=
        (pareto ⟨1 + t, 0⟩ ⟨0, 0⟩ ⟨Nat.zero_le _, Nat.le_refl 0, .inl pos⟩).2
      have shifted : le ⟨u, k⟩ ⟨v, k⟩ ↔ le ⟨1 + t, 0⟩ ⟨0, 0⟩ :=
        Eq.subst (motive := fun x => le ⟨x, k⟩ ⟨v, k⟩ ↔ le ⟨1 + t, 0⟩ ⟨0, 0⟩) e'.symm
          (unit_shift_down inv v k (1 + t))
      ⟨fun h => absurd (shifted.mp h) down, fun h => absurd h (Nat.not_le_of_gt lt)⟩
  | .inr ge => match le_dest ge with
    | ⟨t, e⟩ =>
      have shifted : le ⟨u, k⟩ ⟨v, k⟩ ↔ le ⟨0, 0⟩ ⟨t, 0⟩ :=
        Eq.subst (motive := fun x => le ⟨u, k⟩ ⟨x, k⟩ ↔ le ⟨0, 0⟩ ⟨t, 0⟩) e.symm
          (unit_shift_up inv u k t)
      have up : le ⟨0, 0⟩ ⟨t, 0⟩ := match t with
        | 0 => refl ⟨0, 0⟩
        | s + 1 => (pareto ⟨s + 1, 0⟩ ⟨0, 0⟩
            ⟨Nat.zero_le _, Nat.le_refl 0, .inl (Nat.zero_lt_succ s)⟩).1
      shifted.trans ⟨fun _ => ge, fun _ => up⟩

/-- **Translation and one swap reduce every comparison to one level.** Shift `a` and `b` by
`(b.second, a.first)` and swap the first: `a` against `b` becomes `(sum a, t)` against `(sum b, t)`
with `t = a.first + b.second`. -/
theorem sum_key (anon : SwapInvariant le) (inv : TranslationInvariant le) (a b : TwoOutcomePair) :
    le a b ↔ le ⟨pairSum a, a.first + b.second⟩ ⟨pairSum b, a.first + b.second⟩ :=
  have e1 : b.second + a.first = a.first + b.second := Nat.add_comm _ _
  have e2 : b.second + b.first = pairSum b := Nat.add_comm _ _
  (inv ⟨b.second, a.first⟩ a b).symm.trans
    ((anon ⟨pairSum a, b.second + a.first⟩ ⟨b.second + b.first, a.first + b.second⟩).1.trans
      (Iff.of_eq ((congrArg (fun z => le ⟨pairSum a, z⟩ ⟨b.second + b.first, a.first + b.second⟩) e1).trans
        (congrArg (fun z => le ⟨pairSum a, a.first + b.second⟩ ⟨z, a.first + b.second⟩) e2))))

/-- **Under unit comparability the rule is the sum.** A relation on two-person pairs that is
reflexive, anonymous, strongly Paretian and invariant under every separate shift of each person's
values is represented by the sum of the two values. No totality or transitivity is assumed: both
follow (`unit_rung_total_preorder`). The invariance is the translation-scale form of unit
comparability (common fixed unit, free origins); invariance under the common-unit moves
`u ↦ c_i + k · u` includes it at `k = 1` (argued, not built as a theorem). -/
theorem sum_of_unit_comparability (refl : ∀ a, le a a) (anon : SwapInvariant le)
    (pareto : ParetoFor le) (inv : TranslationInvariant le) : Represents le pairSum :=
  fun a b => (sum_key anon inv a b).trans (unit_key refl pareto inv _ _ _)

/-- At the unit rung the order axioms are consequences: a reflexive, anonymous, strongly Paretian,
translation-invariant relation is transitive and total. -/
theorem unit_rung_total_preorder (refl : ∀ a, le a a) (anon : SwapInvariant le)
    (pareto : ParetoFor le) (inv : TranslationInvariant le) :
    (∀ a b c, le a b → le b c → le a c) ∧ (∀ a b, le a b ∨ le b a) :=
  (sum_of_unit_comparability refl anon pareto inv).total_preorder.2

end UnitRung

/-- The sum meets every premise of the unit rung. -/
theorem sum_meets_unit :
    SwapInvariant sumOrder.le ∧ StrongPareto sumOrder ∧ TranslationInvariant sumOrder.le :=
  ⟨natPre_swap pairSum_swap,
   fun _ _ dom => natPre_strict.mpr (pairSum_lt_of_dominates dom),
   fun c a b => by
     show pairSum (shift c a) ≤ pairSum (shift c b) ↔ pairSum a ≤ pairSum b
     rw [pairSum_shift c a, pairSum_shift c b]
     exact ⟨Naturals.le_of_add_le_add_left, fun h => Nat.add_le_add_left h _⟩⟩

/-- **The unit rung, as a characterization.** A relation on two-person pairs is reflexive,
anonymous, strongly Paretian and translation invariant exactly when the sum represents it. -/
theorem unit_admissible_iff {le : TwoOutcomePair → TwoOutcomePair → Prop} :
    ((∀ a, le a a) ∧ SwapInvariant le ∧ ParetoFor le ∧ TranslationInvariant le) ↔
      Represents le pairSum :=
  ⟨fun ⟨refl, anon, pareto, inv⟩ => sum_of_unit_comparability refl anon pareto inv,
   fun rep => ⟨rep.total_preorder.1, swapInvariant_of_iff (le' := sumOrder.le) rep sum_meets_unit.1,
     paretoFor_of_iff (le' := sumOrder.le) rep sum_meets_unit.2.1,
     translationInvariant_of_iff (le' := sumOrder.le) rep sum_meets_unit.2.2⟩⟩

/-- The strict sum order: `a` has the smaller sum. -/
abbrev strictSum (a b : TwoOutcomePair) : Prop :=
  pairSum a < pairSum b

/-- **Reflexivity is needed at the unit rung.** The strict sum order is anonymous, strongly
Paretian (in the strict-part sense of `ParetoFor`) and translation invariant, is not reflexive,
and is not represented by the sum. -/
theorem unit_reflexivity_needed :
    SwapInvariant strictSum ∧ ParetoFor strictSum ∧ TranslationInvariant strictSum ∧
    ¬ (∀ a, strictSum a a) ∧ ¬ Represents strictSum pairSum :=
  ⟨fun a b => ⟨Iff.of_eq (congrArg (· < pairSum b) (pairSum_swap a)),
     Iff.of_eq (congrArg (pairSum a < ·) (pairSum_swap b))⟩,
   fun _ _ dom => have lt := pairSum_lt_of_dominates dom
     ⟨lt, fun h => Nat.lt_irrefl _ (Nat.lt_trans h lt)⟩,
   fun c a b => by
     show pairSum (shift c a) < pairSum (shift c b) ↔ pairSum a < pairSum b
     rw [pairSum_shift c a, pairSum_shift c b]
     exact ⟨Naturals.lt_of_add_lt_add_left, fun h => Nat.add_lt_add_left h _⟩,
   fun refl => Nat.lt_irrefl _ (refl ⟨0, 0⟩),
   fun rep => Nat.lt_irrefl _ ((rep ⟨0, 0⟩ ⟨0, 0⟩).mpr (Nat.le_refl _))⟩

/-- Twice the first person's value plus the second's. -/
abbrev firstWeighted : TotalPreorder TwoOutcomePair :=
  natPre fun a => a.first + a.first + a.second

theorem shift_firstWeighted (c a : TwoOutcomePair) :
    (shift c a).first + (shift c a).first + (shift c a).second =
      (c.first + c.first + c.second) + (a.first + a.first + a.second) :=
  (congrArg (· + (c.second + a.second)) (add_swap_middle c.first a.first c.first a.first)).trans
    (add_swap_middle (c.first + c.first) (a.first + a.first) c.second a.second)

/-- **Anonymity is needed at the unit rung.** `2 · first + second` is a weak order (so reflexive),
strongly Paretian and translation invariant, not anonymous, and not the sum. -/
theorem unit_anonymity_needed :
    StrongPareto firstWeighted ∧ TranslationInvariant firstWeighted.le ∧
    ¬ SwapInvariant firstWeighted.le ∧ ¬ Represents firstWeighted.le pairSum :=
  ⟨fun a b ⟨h1, h2, strict⟩ =>
     (natPre_strict (k := fun a : TwoOutcomePair => a.first + a.first + a.second)).mpr
       (match strict with
        | .inl lt => Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add lt lt) h2
        | .inr lt => Nat.add_lt_add_of_le_of_lt (Nat.add_le_add h1 h1) lt),
   fun c a b => by
     show (shift c a).first + (shift c a).first + (shift c a).second ≤
         (shift c b).first + (shift c b).first + (shift c b).second ↔
       a.first + a.first + a.second ≤ b.first + b.first + b.second
     rw [shift_firstWeighted c a, shift_firstWeighted c b]
     exact ⟨Naturals.le_of_add_le_add_left, fun h => Nat.add_le_add_left h _⟩,
   fun sw => absurd ((sw ⟨0, 1⟩ ⟨0, 1⟩).1.mpr (by decide)) (by decide),
   fun rep => absurd ((rep ⟨1, 0⟩ ⟨0, 1⟩).mpr (by decide)) (by decide)⟩

/-- **Strong Pareto is needed at the unit rung.** Total indifference is a weak order, anonymous and
translation invariant, not Paretian, and not the sum. -/
theorem unit_pareto_needed :
    SwapInvariant indifferent.le ∧ TranslationInvariant indifferent.le ∧
    ¬ StrongPareto indifferent ∧ ¬ Represents indifferent.le pairSum :=
  ⟨fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ => Iff.rfl,
   fun p => (p ⟨1, 0⟩ ⟨0, 0⟩ (by decide)).2 trivial,
   fun rep => absurd ((rep ⟨1, 0⟩ ⟨0, 0⟩).mp trivial) (by decide)⟩

/-- **Translation invariance is needed.** Leximin is a weak order, anonymous and strongly Paretian,
not translation invariant (it ranks `(1, 1)` above `(0, 4)` and, after adding `2` to the first
person, `(2, 4)` above `(3, 1)`), and not the sum. -/
theorem unit_invariance_needed :
    SwapInvariant leximin.le ∧ StrongPareto leximin ∧ ¬ TranslationInvariant leximin.le ∧
    ¬ Represents leximin.le pairSum :=
  ⟨leximin_meets.1, leximin_meets.2.1,
   fun inv => absurd ((inv ⟨2, 0⟩ ⟨1, 1⟩ ⟨0, 4⟩).mp (by decide)) (by decide),
   fun rep => absurd ((rep ⟨1, 1⟩ ⟨0, 4⟩).mpr (by decide)) (by decide)⟩

/-! ## 4. What fixes the verdict -/

/-- **What the reference's values admit decides whether the verdict between `courseA` and
`courseB` is fixed.** At the unit rung it is: every admissible relation ranks `courseA` above
`courseB`. At the ordinal rung it is not: every admissible weak order is strict between them, and
both verdicts occur (leximax ranks `courseA` first, leximin `courseB`), so the verdict is left to
the reference's own choice between the two rules. (The name is kept from the frozen brief; the
statement is this contrast, not a fixed verdict at both rungs.) -/
theorem comparability_fixes_verdict :
    (∀ R : TotalPreorder TwoOutcomePair, OrdinalAdmissible R →
        Better R courseA courseB ∨ Better R courseB courseA) ∧
    (∃ R, OrdinalAdmissible R ∧ Better R courseA courseB) ∧
    (∃ R, OrdinalAdmissible R ∧ Better R courseB courseA) ∧
    (∀ le : TwoOutcomePair → TwoOutcomePair → Prop, (∀ a, le a a) → SwapInvariant le →
        ParetoFor le → TranslationInvariant le → StrictAbove le courseA courseB) :=
  ⟨fun R adm => (ordinal_rung_verdict R adm).2.2, ordinal_rung_both_verdicts.1,
   ordinal_rung_both_verdicts.2,
   fun _ refl anon pareto inv =>
     have rep := sum_of_unit_comparability refl anon pareto inv
     ⟨(rep courseB courseA).mpr (by decide), fun h => absurd ((rep courseA courseB).mp h) (by decide)⟩⟩

end LevelComparability

end Becoming
