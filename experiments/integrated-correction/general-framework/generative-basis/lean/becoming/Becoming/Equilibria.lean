import Becoming.Training
import Becoming.Kernel.Enriched
import Becoming.LastChange
import Becoming.Frontier
import Becoming.EndogenousOrder
import Becoming.Gluing
import Becoming.CircleAggregation

/-!
# Equilibria: where unilateral improvement comes to rest, and where it cannot

A game here is read relationally: a set of profiles `P`, members `I`, for each member the profiles it
can reach from a profile by changing only its own part (`dev i p q`), and for each member its own
order (`better i q p`: `q` is better for `i` than `p`). A profile is an **equilibrium** where no member
can move alone to something better for it. Each member's alternatives and order are with respect to
that member; nothing here ranks profiles from outside.

The stock had three notions of a mutual best response (`EndogenousOrder.PureNash`,
`Weighting.MutualBest`, and the one-step `Optimum.MutualBest`) and no theorem that one exists or that
one fails to exist (chapter 05's "Not shown"). This module answers that for the classes proved
below, in `PureNash` or `Weighting.MutualBest` form. It gives no existence for `Optimum.MutualBest`.

* **One notion.** `Equilibrium`, `Improves`, a better-response rule (`BetterResponse`: it stays or
  improves, and moves wherever an improvement exists), Monderer and Shapley's generalized ordinal
  potential (`GenOrdinalPotential`, credited by content: the finite improvement property) and an
  exact potential in `Nat` form (`ExactPotential`). A rule rests exactly at equilibria, with no
  potential needed (`rests_iff_equilibrium`). `Improves`, `Equilibrium`, `byUtility`, `BetterResponse`
  and `rests_iff_equilibrium` stand below `Becoming.Training`, in `Becoming.Unilateral`, so that
  Training's local search is a better-response rule with one member
  (`Training.LocalSearch.betterResponse`; both ways, `localSearch_iff_betterResponse`) and
  `Training.LocalSearch.rests_iff` is proved as the one-member case of `rests_iff_equilibrium`.
* **Finite improvement, by the stock's laws.** A quantity rising at every improving step of a course
  marks it (`marks_of_rising_steps`), so a potential marks every better-response course
  (`potential_marks`, the bridge to `Becoming.Marks`). A course with a mark at most `B` along it is at
  an equilibrium within `B - Φ p` steps and stays there (`comes_to_equilibrium_within_slack`, through
  the kernel's `BoundedRankChain.stabilizes_within_slack` and `LastChange.still_of_fixed_at`; with
  decidable profiles the stock law is `LastChange.still_within`, `potential_still_within`). A path of
  `L` improving steps under a potential bounded by `B` has `Φ (path 0) + L ≤ B`, the kernel's
  `BoundedRankChain.strict_ascent_lower_bound` on the path's chain clamped at `L`
  (`improvements_le`). On listed profiles a potential gives an equilibrium through
  `Requirement.frontier_exists` (`exists_equilibrium_of_listed`).
* **Cycles, and finite games with none.** An order that every improvement climbs excludes an
  improvement cycle (`acyclic_of_order`); a potential is the case of `Nat`'s order
  (`no_potential_of_cycle`), and change recurring among finitely many profiles excludes a potential
  through `Becoming.not_marks` (`no_potential_of_recurring`). A finite game with no improvement cycle
  needs no potential: every better-response course is at an equilibrium at the step one less than the
  number of profiles listed (`acyclic_comes_to_equilibrium`, through `LastChange.changes_lt`), and,
  with no rule given, an equilibrium exists where each improvement is weakly decided
  (`exists_equilibrium_of_acyclic`, through the Prelude pigeonhole `revisits_within`). Where
  improvement is decided, a finite game has a generalized ordinal potential exactly where it has no
  improvement cycle (`potential_iff_acyclic`, Monderer and Shapley's characterization, credited by
  content; the potential is built in `potential_of_acyclic` from the longest improving paths).
* **Two choosers.** The pair game of two menus (`twoDev`, `twoUtility`) has `EndogenousOrder.PureNash`
  and `Weighting.MutualBest` as its equilibria (adapters). Courses from an on-menu start stay on the
  menus (`twoDev_orbit_on_menu`), so a potential on the menus, bounded there, gives a `PureNash`
  within the slack that the course keeps (`two_comes_to_pureNash`).
* **Exact potentials on a grid.** Two choosers each on `0, …, N`, each free to move its own
  coordinate anywhere on the grid (`gridDev`), with utilities in `Nat`, have an exact potential in `Nat`
  exactly where every cell is flat for the first's gain along a row and the second's up a column
  (`exact_potential_iff_flat`), equivalently where every four-cycle of unilateral moves gains
  nothing (`exact_potential_iff_cycles`; Monderer and Shapley's four-cycle criterion, credited by
  content). The half from flat cells to a potential is a case of `CircleAggregation`'s grid law
  over edge labels, `CircleAggregation.flat_iff_potential` (`exact_of_flat`); the potential it
  gives in difference pairs is spread from steps to all moves along a line (`line_differences`) and
  lifted into `Nat` (`shift_exact`).
* **Witnesses.** The restraint dilemma locks at both taking from step two on under every
  better-response rule, two being attained; every exact potential is the number taking up to a
  constant and every improving move adds one taker, while a generalized ordinal potential need not
  count takers (`Restraint`). In the stag hunt the rule decides which equilibrium is reached; every exact
  potential is `huntPot` up to a constant, so hare-hare is its strict maximum, one above stag-stag,
  while a generalized ordinal potential ranks stag-stag on top (`StagHunt`). Matching pennies has no
  pure equilibrium and no potential while a better-response rule cycles with period four; it has a
  fully mixed equilibrium by `two_by_two_equilibrium`, and the half-half mix is one on the weights of
  each even total (`MatchingPennies`). In a coordination game simultaneous revision cycles although an
  exact potential exists (`Coordination`).
* **Mixed weights.** A mix is a pair of `Nat` weights of one total (`ofTotal n` admits the pairs of
  total `n`): the menu of a mixed extension is the weights of that total. Every symmetric two-act
  game has a pure `Weighting.MutualBest`, possibly asymmetric (`symmetric_two_act_pure`), and a
  symmetric one, pure or mixed (`symmetric_two_act_equilibrium`); hawk-dove needs the mix for a
  symmetric profile (`HawkDove.mixed_only`). Every two-by-two game with utilities in `Nat` has a pure
  equilibrium or a fully mixed one read off the gaps of a strict cycle of best replies
  (`two_by_two_equilibrium`, through `mixed_nash_of_indifferent`, of which the symmetric
  `mutualBest_of_indifferent` and `MatchingPennies.half_mix` are cases). Rock-paper-scissors has no
  pure `Weighting.MutualBest`, and its uniform mix is one of the mixed extension (`RPS`).
* **The classical remainder.** Over profiles enumerated by `Nat` with a bounded generalized ordinal
  potential, the limited principle of omniscience gives an equilibrium (`equilibrium_of_lpo`), and
  asked of every such game that is exactly LPO (`bounded_existence_iff_lpo`); already the one-player
  games of Boolean sequences need it (`best_choice_iff_lpo`), and so does having a better-response
  rule (`rule_iff_lpo`): the course under a given rule needs no omniscience; the rule's seeing does.
  `LastChange.lpo_iff_settles` and its section on a law's run with a bounded mark state the same
  divide for runs. Without the bound no omniscience helps (`unbounded_no_equilibrium`). Asked of every
  finite game with no improvement cycle, that an equilibrium exists is exactly weak excluded middle
  (`acyclic_existence_iff_weakly`, with the stock's witness `Opposed`), as for undominated members of
  a listed menu (`exists_undominated_iff_weakly`).
* **One dimension of Sperner.** Along a line of `n + 1` labelled points the parity of the edges whose
  ends differ is the parity of the two ends (`parity_telescope`, a double count that calls
  `Gluing.Cycle.telescope` for each label through `oddOver_swap` and `Gluing.Cycle.value_pair`); with
  the ends labelled differently it is odd (`sperner_one`). One such edge rising from `false` to
  `true` is `Hexagram.rises_between`, which is not restated here.

Existence with no fixed point also comes by backward induction on a sequential model: for the
stock's drawers in turn, a perfect profile exists exactly where every floor is at most what is given
(`Optimum.InTurn.perfect_exists_iff`, in `Becoming.PerfectInTurn`), cited here, not called.

Not here: mixed existence beyond two acts each (Nash) and the matrix-game minimax (von Neumann),
which in the pinned Mathlib would go through `Sion.exists_isSaddlePointOn`; Sperner beyond one
dimension (one case in two dimensions is in `Becoming.GridSperner`: on the standard triangulation
of the right triangle `x + y ≤ N`, with labels in three values, the three corners labelled
differently and each side carrying only its two corners' labels, the number of small triangles
carrying all three labels is odd, `triangle_sperner`); and any claim about what actual players do.
-/

namespace Becoming.Equilibria

section Games

variable {I P : Type}

/-- A generalized ordinal potential (Monderer and Shapley 1996): every improving unilateral move
raises `Φ`. -/
def GenOrdinalPotential (dev : I → P → P → Prop) (better : I → P → P → Prop) (Φ : P → Nat) : Prop :=
  ∀ p q, Improves dev better p q → Φ p < Φ q

/-- An exact potential, in `Nat`: each unilateral move changes the mover's utility exactly as it changes
`Φ`. -/
def ExactPotential (dev : I → P → P → Prop) (pay : I → P → Nat) (Φ : P → Nat) : Prop :=
  ∀ i p q, dev i p q → pay i q + Φ p = pay i p + Φ q

variable {dev : I → P → P → Prop} {better : I → P → P → Prop}

/-- An exact potential is a generalized ordinal potential of the order read from utility. -/
theorem ExactPotential.genOrdinal {pay : I → P → Nat} {Φ : P → Nat}
    (exact : ExactPotential dev pay Φ) : GenOrdinalPotential dev (byUtility pay) Φ :=
  fun p q ⟨i, d, up⟩ => Naturals.lt_of_add_lt_add_left (k := pay i p)
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_right up (Φ p)) (Nat.le_of_eq (exact i p q d)))

/-- **Training's local search is exactly a better-response rule with one member**: its
neighbourhood is the member's moves and its reward the member's utility. The forward half is
`Training.LocalSearch.betterResponse`, through which `Training.LocalSearch.rests_iff` is proved as the
one-member case of `rests_iff_equilibrium`. -/
theorem localSearch_iff_betterResponse {near : P → P → Prop} {reward : P → Nat} {next : P → P} :
    Training.LocalSearch near reward next ↔
      BetterResponse (fun (_ : Unit) => near) (byUtility (fun _ => reward)) next :=
  ⟨Training.LocalSearch.betterResponse,
   fun br => ⟨fun p => match br.1 p with
      | .inl same => .inl same
      | .inr ⟨_, n, up⟩ => .inr ⟨n, up⟩,
    fun p q n up => br.2 p q ⟨(), n, up⟩⟩⟩

/-- Under a generalized ordinal potential, a better-response rule is a local search of the
improvements, rewarded by the potential: Training's theorems on improving searches apply to it. -/
theorem BetterResponse.localSearch {Φ : P → Nat} {next : P → P}
    (pot : GenOrdinalPotential dev better Φ) (br : BetterResponse dev better next) :
    Training.LocalSearch (Improves dev better) Φ next :=
  ⟨fun p => match br.1 p with
    | .inl same => .inl same
    | .inr imp => .inr ⟨imp, pot p (next p) imp⟩,
   fun p q imp _ => br.2 p q imp⟩

/-- Where each member can stay, an equilibrium is each member at the frontier
(`Requirement.Frontier`) of its own alternatives in its own order. This unfolds the frontier. -/
theorem equilibrium_iff_frontier (refl : ∀ i p, dev i p p) {p : P} :
    Equilibrium dev better p ↔ ∀ i, Requirement.Frontier (dev i p) (better i) p :=
  ⟨fun eq i => ⟨refl i p, eq i⟩, fun front i => (front i).2⟩

/-- A profile at which a generalized ordinal potential is greatest is an equilibrium. -/
theorem equilibrium_of_max {Φ : P → Nat} (pot : GenOrdinalPotential dev better Φ) {p : P}
    (top : ∀ q, Φ q ≤ Φ p) : Equilibrium dev better p :=
  fun i q d up => Nat.not_le_of_gt (pot p q ⟨i, d, up⟩) (top q)

/-! ## Finite improvement, through the stock's laws of runs -/

/-- **A quantity rising at every improving step marks a better-response course** (`Becoming.Marks`):
it never falls along the course and rises at every step that changes the profile, since the rule
changes the profile only by an improvement. Only the course's own steps are asked of it. -/
theorem marks_of_rising_steps {Φ : P → Nat} {next : P → P} (br : BetterResponse dev better next)
    {p : P} (rises : ∀ n, Improves dev better (Law.orbit next p n) (next (Law.orbit next p n)) →
      Φ (Law.orbit next p n) < Φ (next (Law.orbit next p n))) : Marks Φ (Law.orbit next p) :=
  fun n => match br.1 (Law.orbit next p n) with
    | .inl same => ⟨Nat.le_of_eq (congrArg Φ same.symm), fun moves => absurd same moves⟩
    | .inr imp => ⟨Nat.le_of_lt (rises n imp), fun _ => rises n imp⟩

/-- **A potential marks every better-response course** (`Becoming.Marks`), the case of
`marks_of_rising_steps` where every improvement raises the quantity. With it every theorem on marked
runs (`Marks.change_not_recurring`, `not_marks`, `LastChange.still_within`) applies to these
courses. -/
theorem potential_marks {Φ : P → Nat} {next : P → P} (pot : GenOrdinalPotential dev better Φ)
    (br : BetterResponse dev better next) (p : P) : Marks Φ (Law.orbit next p) :=
  marks_of_rising_steps br fun _ imp => pot _ _ imp

/-- **Finite improvement with its slack.** Where a quantity marks a better-response course from `p`
and stays at most `B` along it, the course is at an equilibrium at some step `k ≤ B - Φ p` and stays
there. Nothing is asked off the course: a generalized ordinal potential gives the mark
(`potential_marks`) and a bound on every profile gives the bound along the course.

The proof reads the mark along the course as a bounded weakly ascending chain and calls the kernel's
`BoundedRankChain.stabilizes_within_slack`; where the mark does not rise the rule rests, and
`LastChange.still_of_fixed_at` keeps it there. With decidable equality of profiles the same bound is
the stock law of marked runs, `LastChange.still_within` (`potential_still_within`); the kernel's
chain is used here so that no decidable equality of profiles is assumed. -/
theorem comes_to_equilibrium_within_slack {Φ : P → Nat} {next : P → P}
    (br : BetterResponse dev better next) {p : P} (marks : Marks Φ (Law.orbit next p)) {B : Nat}
    (bounded : ∀ n, Φ (Law.orbit next p n) ≤ B) :
    ∃ k, k ≤ B - Φ p ∧ Equilibrium dev better (Law.orbit next p k) ∧
      ∀ j, Law.orbit next p (k + j) = Law.orbit next p k :=
  let chain : Kernel.Enriched.BoundedRankChain B :=
    ⟨fun n => Φ (Law.orbit next p n), fun n => (marks n).1, bounded⟩
  match chain.stabilizes_within_slack with
  | ⟨k, within, flat⟩ =>
    have rests : next (Law.orbit next p k) = Law.orbit next p k :=
      match br.1 (Law.orbit next p k) with
      | .inl same => same
      | .inr imp => absurd flat (Naturals.ne_of_lt ((marks k).2 (br.2 _ _ imp)))
    ⟨k, within, (rests_iff_equilibrium br).mp rests,
     LastChange.still_stays (LastChange.still_of_fixed_at rests)⟩

/-- **With decidable profiles, finite improvement is the law of marked runs.** Under a generalized
ordinal potential bounded by `B`, a better-response course from `p` is still from some step at most
`B - Φ p`. An instance, not a further result: `LastChange.still_within` at the mark
`potential_marks`, shown by proof term to apply; its conclusion is the run's stillness, which
`rests_iff_equilibrium` reads as an equilibrium. -/
theorem potential_still_within [DecidableEq P] {Φ : P → Nat} {next : P → P}
    (pot : GenOrdinalPotential dev better Φ) (br : BetterResponse dev better next) {B : Nat}
    (bounded : ∀ p, Φ p ≤ B) (p : P) :
    ∃ N, N ≤ B - Φ p ∧ LastChange.StillFrom (Law.run next p) N :=
  LastChange.still_within (B - Φ p) p (Nat.le_of_eq (Naturals.sub_add_cancel (bounded p)).symm)
    (potential_marks pot br p) (fun _ => bounded _)

/-- Under a potential bounded by `B`, every better-response course is at an equilibrium at step
`B + 1`: `Training.comes_to_rest` on the rule as a local search (`BetterResponse.localSearch`). It
says less than the slack form; it is Training's law read on a game, used by `rule_iff_lpo`. -/
theorem comes_to_equilibrium {Φ : P → Nat} {next : P → P} (pot : GenOrdinalPotential dev better Φ)
    (br : BetterResponse dev better next) {B : Nat} (bounded : ∀ p, Φ p ≤ B) (p : P) :
    Equilibrium dev better (Law.orbit next p (B + 1)) :=
  (rests_iff_equilibrium br).mp (Training.comes_to_rest (br.localSearch pot).improving bounded p)

/-- **The finite improvement property, counted.** Under a generalized ordinal potential bounded by
`B`, a path of `L` improving steps from `path 0` has `Φ (path 0) + L ≤ B`, whatever moves it takes.
The count is the kernel's `BoundedRankChain.strict_ascent_lower_bound`, called on the potential along
the path clamped at step `L` (`Settling.extend`), which is weakly ascending and bounded by `B`. -/
theorem improvements_le {Φ : P → Nat} (pot : GenOrdinalPotential dev better Φ) {B : Nat}
    (bounded : ∀ p, Φ p ≤ B) (path : Nat → P) {L : Nat}
    (strict : ∀ k, k < L → Improves dev better (path k) (path (k + 1))) : Φ (path 0) + L ≤ B :=
  let rank : Nat → Nat := Settling.extend (fun n => Φ (path n)) L (Φ (path L))
  have atLe : ∀ {j}, j ≤ L → rank j = Φ (path j) := fun {j} le =>
    Settling.extend_le (f := fun n => Φ (path n)) (m := L) (k := Φ (path L)) (n := j) le
  have atGt : ∀ {j}, ¬ j ≤ L → rank j = Φ (path L) := fun {j} gt =>
    Settling.extend_gt (f := fun n => Φ (path n)) (m := L) (k := Φ (path L)) (n := j) gt
  have up : ∀ j, j < L → rank j < rank (j + 1) := fun j lt =>
    Eq.subst (motive := fun z => z < rank (j + 1)) (atLe (Nat.le_of_lt lt)).symm
      (Eq.subst (motive := fun z => Φ (path j) < z) (atLe (j := j + 1) lt).symm
        (pot _ _ (strict j lt)))
  have late : ∀ j, ¬ j < L → rank j = Φ (path L) := fun j nlt =>
    match Decidable.em (j ≤ L) with
    | .inl le => (atLe le).trans
        (congrArg (fun n => Φ (path n)) (Nat.le_antisymm le (Nat.ge_of_not_lt nlt)))
    | .inr gt => atGt gt
  let chain : Kernel.Enriched.BoundedRankChain B :=
    ⟨rank, fun j => match Decidable.em (j < L) with
      | .inl lt => Nat.le_of_lt (up j lt)
      | .inr nlt => Nat.le_of_eq ((late j nlt).trans (atGt (j := j + 1) nlt).symm),
     fun j => match Decidable.em (j ≤ L) with
      | .inl le => Eq.subst (motive := fun z => z ≤ B) (atLe le).symm (bounded _)
      | .inr gt => Eq.subst (motive := fun z => z ≤ B) (atGt gt).symm (bounded _)⟩
  Nat.le_trans
    (Eq.subst (motive := fun z => z + L ≤ Φ (path L)) (atLe (Nat.zero_le L))
      (Eq.subst (motive := fun z => rank 0 + L ≤ z) (atLe (Nat.le_refl L))
        (chain.strict_ascent_lower_bound L up)))
    (bounded _)

/-- **On listed profiles a generalized ordinal potential gives an equilibrium.** The profile is a
frontier point of the listed profiles ordered by the potential, by `Requirement.frontier_exists`: the
potential's order on `Nat` is decided, irreflexive and transitive. -/
theorem exists_equilibrium_of_listed {Φ : P → Nat} (pot : GenOrdinalPotential dev better Φ)
    (x : P) (rest : List P) (every : ∀ p, p ∈ x :: rest) : ∃ p, Equilibrium dev better p :=
  match Requirement.frontier_exists (eligible := fun _ => True) (better := fun a b => Φ b < Φ a)
      x rest (fun a => ⟨fun _ => every a, fun _ => trivial⟩)
      (fun a b _ _ => match Nat.decLt (Φ b) (Φ a) with
        | isTrue up => .inr fun no => no up
        | isFalse no => .inl no)
      (fun a => Naturals.lt_irrefl (Φ a))
      (fun ab bc => Nat.lt_trans bc ab) with
  | ⟨p, front⟩ => ⟨p, equilibrium_of_max pot fun q => Nat.le_of_not_lt (front.2 q trivial)⟩

/-! ## Cycles, and finite games with none -/

/-- An improvement cycle: `L > 0` improving steps that come back to where they started. -/
def ImprovementCycle (dev : I → P → P → Prop) (better : I → P → P → Prop) : Prop :=
  ∃ (path : Nat → P) (L : Nat), 0 < L ∧ path L = path 0 ∧
    ∀ k, k < L → Improves dev better (path k) (path (k + 1))

/-- Along improving steps, an order that every improvement climbs puts each later point above the
start. -/
theorem above_start {R : P → P → Prop} (transitive : ∀ a b c, R a b → R b c → R a c)
    (rises : ∀ p q, Improves dev better p q → R q p) (path : Nat → P) {L : Nat}
    (strict : ∀ k, k < L → Improves dev better (path k) (path (k + 1))) :
    ∀ n, n < L → R (path (n + 1)) (path 0)
  | 0, lt => rises (path 0) (path 1) (strict 0 lt)
  | n + 1, lt => transitive (path (n + 2)) (path (n + 1)) (path 0)
      (rises (path (n + 1)) (path (n + 2)) (strict (n + 1) lt))
      (above_start transitive rises path strict n (Nat.lt_of_succ_lt lt))

/-- **An order that every improvement climbs excludes an improvement cycle**: where an irreflexive,
transitive `R` has `R q p` whenever `q` improves on `p`, no improving steps come back. -/
theorem acyclic_of_order {R : P → P → Prop} (irreflexive : ∀ a, ¬ R a a)
    (transitive : ∀ a b c, R a b → R b c → R a c)
    (rises : ∀ p q, Improves dev better p q → R q p) : ¬ ImprovementCycle dev better :=
  fun ⟨path, L, pos, back, strict⟩ => match L, pos, back, strict with
    | 0, pos, _, _ => absurd pos (Naturals.lt_irrefl 0)
    | m + 1, _, back, strict => irreflexive (path 0)
        (Eq.subst (motive := fun z => R z (path 0)) back
          (above_start transitive rises path strict m (Nat.lt_succ_self m)))

/-- **An improvement cycle excludes every generalized ordinal potential**: the case of
`acyclic_of_order` at the order of the potential's values. -/
theorem no_potential_of_cycle (cyc : ImprovementCycle dev better) (Φ : P → Nat) :
    ¬ GenOrdinalPotential dev better Φ := fun pot =>
  acyclic_of_order (R := fun a b => Φ b < Φ a) (fun a => Naturals.lt_irrefl (Φ a))
    (fun _ _ _ ab bc => Nat.lt_trans bc ab) pot cyc

/-- **Where a better-response course keeps changing among finitely many profiles, no potential
exists.** A potential would mark the course (`potential_marks`), and while change recurs within
finitely many configurations no quantity marks it (`Becoming.not_marks`). -/
theorem no_potential_of_recurring {next : P → P} (br : BetterResponse dev better next) {p : P}
    {l : List P} (held : ∀ n, Law.orbit next p n ∈ l)
    (recurs : ∀ T, ∃ k, T ≤ k ∧ Law.orbit next p (k + 1) ≠ Law.orbit next p k) (Φ : P → Nat) :
    ¬ GenOrdinalPotential dev better Φ :=
  fun pot => not_marks held recurs Φ (potential_marks pot br p)

/-- A law's course that comes back to its configuration at step `i` and rests at a step on the way
round is, from step `i` on, at the configuration where it rests. -/
theorem rest_in_loop {next : P → P} {p : P} {i k m : Nat}
    (back : Law.orbit next p (i + (k + m + 1)) = Law.orbit next p i)
    (rests : next (Law.orbit next p (i + k)) = Law.orbit next p (i + k)) :
    ∀ d, Law.orbit next p (i + d) = Law.orbit next p (i + k) :=
  have stays : ∀ d, Law.orbit next p (i + k + d) = Law.orbit next p (i + k) :=
    LastChange.still_stays (LastChange.still_of_fixed_at rests)
  have start : Law.orbit next p i = Law.orbit next p (i + k) :=
    back.symm.trans ((congrArg (Law.orbit next p) (Nat.add_assoc i k (m + 1)).symm).trans
      (stays (m + 1)))
  fun d => (Law.orbit_add next p i d).trans
    ((congrArg (fun z => Law.orbit next z d) start).trans
      ((Law.orbit_add next p (i + k) d).symm.trans (stays d)))

/-- **With no improvement cycle, a better-response course changes within no loop**
(`Settling.ChangesInLoop`): on a loop with a change every step is a change, so every step improves. -/
theorem acyclic_no_loop {next : P → P} (acyclic : ¬ ImprovementCycle dev better)
    (br : BetterResponse dev better next) (p : P) : ¬ Settling.ChangesInLoop (Law.run next p) :=
  fun ⟨i, q, c, back, _, change⟩ => acyclic ⟨fun k => Law.orbit next p (i + k), q + 1,
    Nat.succ_pos q, back, fun k lt => match br.1 (Law.orbit next p (i + k)) with
    | .inr imp => imp
    | .inl rests => match le_dest (Nat.le_of_lt_succ lt) with
      | ⟨m, gap⟩ =>
        have all := rest_in_loop (m := m)
          (Eq.subst (motive := fun z => Law.orbit next p (i + (z + 1)) = Law.orbit next p i) gap back)
          rests
        absurd ((all (c + 1)).trans (all c).symm) change⟩

/-- **A finite game with no improvement cycle needs no potential.** Where the list `x :: rest` holds
every profile and there is no improvement cycle, every better-response course is at an equilibrium at
step `rest.length`, one less than the number listed. The count is `LastChange.changes_lt` on the
course's run: with no change within a loop, the changes of a run a list holds are fewer than the list
is long. -/
theorem acyclic_comes_to_equilibrium {next : P → P} (x : P) (rest : List P)
    (every : ∀ p, p ∈ x :: rest) (acyclic : ¬ ImprovementCycle dev better)
    (br : BetterResponse dev better next) (p : P) :
    Equilibrium dev better (Law.orbit next p rest.length) :=
  (rests_iff_equilibrium br).mp (match br.1 (Law.orbit next p rest.length) with
    | .inl rests => rests
    | .inr imp =>
      have moves : next (Law.orbit next p rest.length) ≠ Law.orbit next p rest.length := br.2 _ _ imp
      have changes : LastChange.Changes (Law.run next p) (fun n => n) rest.length :=
        ⟨fun n _ => Nat.lt_succ_self n, fun n le still => match le_dest le with
          | ⟨d, gap⟩ =>
            have stays := LastChange.still_stays (LastChange.still_of_fixed_at (s := p) (N := n) still)
            moves (Eq.subst (motive := fun z => next (Law.orbit next p z) = Law.orbit next p z)
              gap.symm ((stays (d + 1)).trans (stays d).symm))⟩
      absurd (LastChange.changes_lt (fun _ => every _) (acyclic_no_loop acyclic br p) changes)
        (Naturals.lt_irrefl _))

/-- Where a list holds every profile and there is no improvement cycle, no path of as many improving
steps as the list is long exists: its points would revisit one (`revisits_within`, the Prelude
pigeonhole `LastChange.changes_lt` is built on), and the steps between would be a cycle.
`LastChange.changes_lt` bounds a run's selected changes when the list holds every state of the run
and no loop contains a change, as in `acyclic_comes_to_equilibrium`. Here only the first
`l.length` steps of `path` are assumed improving, so the proof applies `revisits_within` to that
prefix. -/
theorem no_long_path {l : List P} (every : ∀ p, p ∈ l) (acyclic : ¬ ImprovementCycle dev better)
    (path : Nat → P) : ¬ ∀ k, k < l.length → Improves dev better (path k) (path (k + 1)) :=
  fun strict => match revisits_within l path (fun _ _ => every _) with
  | ⟨i, _, lt, le, same⟩ => match gap_of_lt lt with
    | ⟨d, gap⟩ => acyclic ⟨fun k => path (i + k), d + 1, Nat.succ_pos d,
        (congrArg path gap.symm).trans same.symm,
        fun k lt' => strict (i + k) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt' i)
          (Eq.subst (motive := fun z => z ≤ l.length) gap le))⟩

/-- Over a list, either no member improves on `p`, or some member is not refuted to improve on it,
where whether each improves on `p` is weakly decided. -/
theorem settle_on_list {p : P} (weakly : ∀ q, WeaklyDecided (Improves dev better p q)) :
    ∀ l : List P, (∀ q, q ∈ l → ¬ Improves dev better p q) ∨ ∃ q, ¬ ¬ Improves dev better p q
  | [] => .inl fun _ mem => nomatch mem
  | q :: l => match weakly q with
    | .inr unrefuted => .inr ⟨q, unrefuted⟩
    | .inl no => match settle_on_list weakly l with
      | .inl noneOn => .inl fun q' mem => match mem_cons_cases mem with
        | .inl same => Eq.subst (motive := fun z => ¬ Improves dev better p z) same.symm no
        | .inr mem' => noneOn q' mem'
      | .inr found => .inr found

/-- A step that improves on `p` and a path of `k` improving steps from where it leads make a path of
`k + 1` improving steps from `p`. -/
theorem prepend {p q : P} (step : Improves dev better p q) {k : Nat} :
    (∃ path : Nat → P, path 0 = q ∧ ∀ j, j < k → Improves dev better (path j) (path (j + 1))) →
      ∃ path : Nat → P, path 0 = p ∧ ∀ j, j < k + 1 → Improves dev better (path j) (path (j + 1))
  | ⟨path, start, strict⟩ => ⟨fun j => match j with
      | 0 => p
      | j + 1 => path j, rfl, fun j lt => match j, lt with
      | 0, _ => Eq.subst (motive := fun z => Improves dev better p z) start.symm step
      | j + 1, lt => strict j (Nat.lt_of_succ_lt_succ lt)⟩

/-- From a profile at which no path of `n` improving steps starts, an equilibrium is found, where a
list holds every profile and each improvement is weakly decided: stay where no member improves, or
step to a profile not refuted to improve, from which no path of `n - 1` steps starts. -/
theorem equilibrium_of_no_path {l : List P} (every : ∀ p, p ∈ l)
    (weakly : ∀ p q, WeaklyDecided (Improves dev better p q)) :
    ∀ (n : Nat) (p : P), (¬ ∃ path : Nat → P, path 0 = p ∧
      ∀ k, k < n → Improves dev better (path k) (path (k + 1))) → ∃ e, Equilibrium dev better e
  | 0, p, noPath => absurd ⟨fun _ => p, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩ noPath
  | n + 1, p, noPath => match settle_on_list (weakly p) l with
    | .inl all => ⟨p, fun i q d up => all q (every q) ⟨i, d, up⟩⟩
    | .inr ⟨q, unrefuted⟩ => equilibrium_of_no_path every weakly n q fun found =>
        unrefuted fun step => noPath (prepend step found)

/-- **A finite game with no improvement cycle has an equilibrium** where whether one profile
improves on another is weakly decided, with no rule and no potential given: from any profile no
path of as many improving steps as there are listed profiles starts (`no_long_path`), and
`equilibrium_of_no_path` finds the equilibrium. The premise is weak decidedness, which
`Requirement.frontier_exists` asks of its order; asked of every finite acyclic game the existence is
exactly weak excluded middle (`acyclic_existence_iff_weakly`). -/
theorem exists_equilibrium_of_acyclic (x : P) (rest : List P) (every : ∀ p, p ∈ x :: rest)
    (weakly : ∀ p q, WeaklyDecided (Improves dev better p q))
    (acyclic : ¬ ImprovementCycle dev better) : ∃ p, Equilibrium dev better p :=
  equilibrium_of_no_path every weakly (x :: rest).length x fun ⟨path, _, strict⟩ =>
    no_long_path every acyclic path strict

/-! ### The converse: a finite game with no improvement cycle has a potential -/

/-- What is at most the greater of two numbers is at most one of them. -/
theorem le_natMax_cases {k a b : Nat} (le : k ≤ CoreHelpers.natMax a b) : k ≤ a ∨ k ≤ b :=
  match Nat.decLe a b with
  | isTrue ab => .inr (Nat.le_trans le (Nat.le_of_eq (if_pos ab : CoreHelpers.natMax a b = _)))
  | isFalse nab => .inl (Nat.le_trans le (Nat.le_of_eq (if_neg nab : CoreHelpers.natMax a b = _)))

/-- A positive number at most the greatest value over a list is at most the value at a member. -/
theorem exists_of_le_foldNatMax {f : P → Nat} {k : Nat} (pos : 0 < k) :
    ∀ {l : List P}, k ≤ CoreHelpers.foldNatMax l f → ∃ i, i ∈ l ∧ k ≤ f i
  | [], le => absurd (Nat.lt_of_lt_of_le pos le) (Naturals.lt_irrefl 0)
  | a :: l, le => match le_natMax_cases (a := f a) (b := CoreHelpers.foldNatMax l f) le with
    | .inl here => ⟨a, .head _, here⟩
    | .inr there => match exists_of_le_foldNatMax pos there with
      | ⟨i, mem, at_i⟩ => ⟨i, .tail _ mem, at_i⟩

/-- The most improving steps a path from `p` of at most `n` steps takes, searched over the listed
profiles with `imp` deciding improvement. -/
def longest (l : List P) (imp : P → P → Bool) : Nat → P → Nat
  | 0, _ => 0
  | n + 1, p => CoreHelpers.foldNatMax l fun q => cond (imp p q) (longest l imp n q + 1) 0

/-- A path of `k ≤ n` improving steps from `path 0` makes `longest` at least `k` there. -/
theorem le_longest {l : List P} (every : ∀ p, p ∈ l) {imp : P → P → Bool}
    (complete : ∀ p q, Improves dev better p q → imp p q = true) :
    ∀ (n k : Nat) (path : Nat → P), k ≤ n →
      (∀ j, j < k → Improves dev better (path j) (path (j + 1))) → k ≤ longest l imp n (path 0)
  | _, 0, _, _, _ => Nat.zero_le _
  | 0, k + 1, _, le, _ => absurd le (Nat.not_succ_le_zero k)
  | n + 1, k + 1, path, le, strict =>
    Nat.le_trans
      (Nat.succ_le_succ (le_longest every complete n k (fun j => path (j + 1))
        (Nat.le_of_succ_le_succ le) fun j lt => strict (j + 1) (Nat.succ_lt_succ lt)))
      (Nat.le_trans
        (Nat.le_of_eq (Eq.subst
          (motive := fun c => cond c (longest l imp n (path 1) + 1) 0 = longest l imp n (path 1) + 1)
          (complete _ _ (strict 0 (Nat.succ_pos k))).symm rfl).symm)
        (CoreHelpers.le_foldNatMax_of_mem
          (f := fun q => cond (imp (path 0) q) (longest l imp n q + 1) 0) (every (path 1))))

/-- Where `longest` is at least `k` at `p`, a path of `k` improving steps from `p` exists. -/
theorem path_of_le_longest {l : List P} {imp : P → P → Bool}
    (sound : ∀ p q, imp p q = true → Improves dev better p q) :
    ∀ (n : Nat) (p : P) (k : Nat), k ≤ longest l imp n p →
      ∃ path : Nat → P, path 0 = p ∧ ∀ j, j < k → Improves dev better (path j) (path (j + 1))
  | _, p, 0, _ => ⟨fun _ => p, rfl, fun _ lt => absurd lt (Nat.not_lt_zero _)⟩
  | 0, _, k + 1, le => absurd le (Nat.not_succ_le_zero k)
  | n + 1, p, k + 1, le =>
    match exists_of_le_foldNatMax (l := l)
        (f := fun q => cond (imp p q) (longest l imp n q + 1) 0) (Nat.succ_pos k) le with
    | ⟨q, _, atq⟩ => match Bool.eq_false_or_eq_true (imp p q) with
      | .inl yes => prepend (sound p q yes) (path_of_le_longest sound n q k
          (Nat.le_of_succ_le_succ (Eq.subst
            (motive := fun c => k + 1 ≤ cond c (longest l imp n q + 1) 0) yes atq)))
      | .inr no => absurd (Eq.subst (motive := fun c => k + 1 ≤ cond c (longest l imp n q + 1) 0)
          no atq) (Nat.not_succ_le_zero k)

/-- With no improvement cycle, `longest` stays below the number of listed profiles. -/
theorem longest_lt {l : List P} (every : ∀ p, p ∈ l) (acyclic : ¬ ImprovementCycle dev better)
    {imp : P → P → Bool} (sound : ∀ p q, imp p q = true → Improves dev better p q) (n : Nat)
    (p : P) : longest l imp n p < l.length :=
  match Nat.lt_or_ge (longest l imp n p) l.length with
  | .inl lt => lt
  | .inr ge => match path_of_le_longest sound n p l.length ge with
    | ⟨path, _, strict⟩ => absurd strict (no_long_path every acyclic path)

/-- **A finite game with no improvement cycle has a generalized ordinal potential**, constructed,
where improvement is decided (`imp`): the number of listed profiles less the most improving steps a
path from the profile can take. An improvement adds a step in front of every path from where it
leads, and no path is as long as the list. -/
theorem potential_of_acyclic {l : List P} (every : ∀ p, p ∈ l) {imp : P → P → Bool}
    (decides : ∀ p q, imp p q = true ↔ Improves dev better p q)
    (acyclic : ¬ ImprovementCycle dev better) :
    GenOrdinalPotential dev better (fun p => l.length - longest l imp l.length p) :=
  have sound : ∀ p q, imp p q = true → Improves dev better p q := fun a b h => (decides a b).mp h
  fun p q step => match prepend step (path_of_le_longest sound l.length q _ (Nat.le_refl _)) with
    | ⟨path, start, strict⟩ =>
      have up : longest l imp l.length q + 1 ≤ longest l imp l.length p :=
        Eq.subst (motive := fun z => longest l imp l.length q + 1 ≤ longest l imp l.length z) start
          (le_longest every (fun a b h => (decides a b).mpr h) l.length _ path
            (longest_lt every acyclic sound l.length q) strict)
      CoreHelpers.sub_lt_sub_of_lt up (Nat.le_of_lt (longest_lt every acyclic sound l.length p))

/-- **On listed profiles with improvement decided, a generalized ordinal potential exists exactly
where there is no improvement cycle**: Monderer and Shapley's characterization of the finite
improvement property, credited by content. One way is `no_potential_of_cycle`, the other
`potential_of_acyclic`. -/
theorem potential_iff_acyclic {l : List P} (every : ∀ p, p ∈ l) {imp : P → P → Bool}
    (decides : ∀ p q, imp p q = true ↔ Improves dev better p q) :
    (∃ Φ, GenOrdinalPotential dev better Φ) ↔ ¬ ImprovementCycle dev better :=
  ⟨fun ⟨Φ, pot⟩ cyc => no_potential_of_cycle cyc Φ pot,
   fun acyclic => ⟨_, potential_of_acyclic every decides acyclic⟩⟩

end Games

/-! ## The classical remainder: LPO -/

section Omniscience

/-- **The limited principle of omniscience gives an equilibrium** of every game whose profiles are
enumerated by `Nat` and which has a generalized ordinal potential bounded by `B`: at most `B` rounds
of LPO, each asking whether some profile has a greater potential, find a profile of greatest
potential. Asked of every such game it is exactly LPO (`bounded_existence_iff_lpo`); without the
bound it fails outright (`unbounded_no_equilibrium`). -/
theorem equilibrium_of_lpo (lpo : LPO) {I P : Type} (dev : I → P → P → Prop)
    (better : I → P → P → Prop) (e : Nat → P) (onto : ∀ p, ∃ n, e n = p) {Φ : P → Nat} {B : Nat}
    (pot : GenOrdinalPotential dev better Φ) (bounded : ∀ p, Φ p ≤ B) :
    ∃ p, Equilibrium dev better p :=
  have climb : ∀ f n, B - Φ (e n) ≤ f → ∃ p, Equilibrium dev better p := by
    intro f
    induction f with
    | zero =>
      intro n room
      exact ⟨e n, equilibrium_of_max pot fun q =>
        Nat.le_trans (bounded q) (le_of_sub_eq_zero (Nat.eq_zero_of_le_zero room))⟩
    | succ f ih =>
      intro n room
      exact match lpo fun m => decide (Φ (e n) < Φ (e m)) with
        | .inl ⟨m, up⟩ => ih m (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le
            (CoreHelpers.sub_lt_sub_of_lt (of_decide_eq_true up) (bounded (e m))) room))
        | .inr quiet => ⟨e n, equilibrium_of_max pot fun q => match onto q with
            | ⟨m, at_m⟩ => Eq.subst (motive := fun z => Φ z ≤ Φ (e n)) at_m
                (Nat.le_of_not_lt (of_decide_eq_false (quiet m)))⟩
  climb B 0 (Nat.sub_le B _)

/-- The one-player game of a Boolean sequence `s`: every move is open, and a `true` is better than a
`false`. Its potential `cond (s n) 1 0` is bounded by `1`. -/
theorem bit_potential (s : Nat → Bool) :
    GenOrdinalPotential (fun (_ : Unit) (_ _ : Nat) => True) (fun _ q p => s q = true ∧ s p = false)
      (fun n => cond (s n) 1 0) :=
  fun p q ⟨_, _, up, down⟩ => by
    show cond (s p) 1 0 < cond (s q) 1 0
    rw [up, down]
    exact Nat.zero_lt_one

/-- **An equilibrium of every Boolean sequence's game exactly under LPO.** The direction from LPO is
`equilibrium_of_lpo` at the potential `bit_potential`. -/
theorem best_choice_iff_lpo :
    (∀ s : Nat → Bool, ∃ n, Equilibrium (fun (_ : Unit) (_ _ : Nat) => True)
      (fun _ q p => s q = true ∧ s p = false) n) ↔ LPO :=
  ⟨fun every s => match every s with
    | ⟨n, eq⟩ => by
      cases h : s n
      · exact .inr fun q => by
          cases hq : s q
          · rfl
          · exact (eq () q trivial ⟨hq, h⟩).elim
      · exact .inl ⟨n, h⟩,
   fun lpo s => equilibrium_of_lpo lpo _ _ (fun n => n) (fun p => ⟨p, rfl⟩) (bit_potential s)
     (fun n => cond_le_one (s n))⟩

/-- **Over profiles enumerated by `Nat`, a bounded potential gives an equilibrium exactly under
LPO.** That every game enumerated by `Nat` with a generalized ordinal potential bounded by some `B`
has an equilibrium is equivalent to LPO: one way is `equilibrium_of_lpo`, the other the Boolean
sequences' games of `best_choice_iff_lpo` at `bit_potential`. -/
theorem bounded_existence_iff_lpo :
    (∀ (I P : Type) (dev : I → P → P → Prop) (better : I → P → P → Prop) (e : Nat → P),
        (∀ p, ∃ n, e n = p) → ∀ (Φ : P → Nat) (B : Nat), GenOrdinalPotential dev better Φ →
          (∀ p, Φ p ≤ B) → ∃ p, Equilibrium dev better p) ↔ LPO :=
  ⟨fun exists_ => best_choice_iff_lpo.mp fun s =>
      exists_ Unit Nat _ _ (fun n => n) (fun p => ⟨p, rfl⟩) _ 1 (bit_potential s)
        (fun n => cond_le_one (s n)),
   fun lpo _ _ dev better e onto _ _ pot bounded => equilibrium_of_lpo lpo dev better e onto pot bounded⟩

/-- **The bound is needed.** On the profiles `Nat`, one member who may move anywhere and whose utility is
the profile itself, the identity is a generalized ordinal potential, enumerated by `Nat`, and there is no
equilibrium: `n + 1` is always better. -/
theorem unbounded_no_equilibrium :
    GenOrdinalPotential (fun (_ : Unit) (_ _ : Nat) => True) (byUtility fun _ n => n) (fun n => n) ∧
      ∀ n, ¬ Equilibrium (fun (_ : Unit) (_ _ : Nat) => True) (byUtility fun _ n => n) n :=
  ⟨fun _ _ ⟨_, _, up⟩ => up, fun n eq => eq () (n + 1) trivial (Nat.lt_succ_self n)⟩

/-- **That every game whose profiles are covered by a nonempty list and whose improvements have
no cycle has an equilibrium is equivalent to weak excluded middle.** One way is
`exists_equilibrium_of_acyclic`. The other is the one-member game on
`Bool` ordered by the stock's witness `Opposed p` (as in `exists_undominated_iff_weakly`): the order is
irreflexive and transitive, so there is no improvement cycle (`acyclic_of_order`), and `false` is an
equilibrium exactly where `p` fails, `true` exactly where its failure is refuted. This repeats the
four-line case analysis of `exists_undominated_iff_weakly` on `Opposed` rather than calling it; a call
would need the game over the listed menu as a subtype. -/
theorem acyclic_existence_iff_weakly :
    (∀ (I P : Type) (dev : I → P → P → Prop) (better : I → P → P → Prop) (x : P) (rest : List P),
        (∀ p, p ∈ x :: rest) → ¬ ImprovementCycle dev better → ∃ p, Equilibrium dev better p) ↔
      ∀ p : Prop, WeaklyDecided p :=
  ⟨fun exists_ p =>
    match exists_ Unit Bool (fun _ _ _ => True) (fun _ q r => Opposed p q r) false [true]
        (fun b => match b with
          | false => .head _
          | true => .tail _ (.head _))
        (acyclic_of_order (R := Opposed p) (Opposed.irreflexive p)
          (Opposed.transitive p) (fun _ _ ⟨_, _, up⟩ => up)) with
    | ⟨false, eq⟩ => .inl (eq () true trivial)
    | ⟨true, eq⟩ => .inr (eq () false trivial),
   fun weakly _ _ _ _ x rest every acyclic =>
    exists_equilibrium_of_acyclic x rest every (fun _ _ => weakly _) acyclic⟩

/-- The rule of the bit game that jumps to a `true` at `m` from every `false`. -/
theorem jump_step (s : Nat → Bool) {m : Nat} (top : s m = true) (n : Nat) :
    cond (s n) n m = n ∨ (s (cond (s n) n m) = true ∧ s n = false) := by
  cases h : s n
  · exact .inr ⟨top, rfl⟩
  · exact .inl rfl

/-- **A better-response rule for every Boolean sequence's game exactly under LPO.** The course under a
given rule rests within two steps with no omniscience (`comes_to_equilibrium` at `bit_potential`);
what needs LPO is the rule's seeing where to move. Told beside `LastChange.lpo_iff_settles`, the same
divide for runs: a law's run needs no omniscience, a process's does. -/
theorem rule_iff_lpo :
    (∀ s : Nat → Bool, ∃ next, BetterResponse (fun (_ : Unit) (_ _ : Nat) => True)
      (fun _ q p => s q = true ∧ s p = false) next) ↔ LPO :=
  ⟨fun rules => best_choice_iff_lpo.mp fun s => match rules s with
    | ⟨_, br⟩ => ⟨_, comes_to_equilibrium (bit_potential s) br (fun n => cond_le_one (s n)) 0⟩,
   fun lpo s => match lpo s with
    | .inl ⟨m, top⟩ => ⟨fun n => cond (s n) n m,
        fun n => match jump_step s top n with
          | .inl same => .inl same
          | .inr ⟨up, down⟩ => .inr ⟨(), trivial, up, down⟩,
        fun n _ ⟨_, _, _, low⟩ same =>
          have back : cond false n m = n := (congrArg (fun b => cond b n m) low).symm.trans same
          Bool.noConfusion ((top.symm.trans (congrArg s back)).trans low)⟩
    | .inr quiet => ⟨fun n => n, fun _ => .inl rfl,
        fun _ q ⟨_, _, high, _⟩ _ => Bool.noConfusion (high.symm.trans (quiet q))⟩⟩

end Omniscience

/-! ## Two choosers on menus -/

section Two

variable {Act : Type}

/-- The moves of two choosers on menus: the first (`true`) changes its act within its menu, the
second (`false`) its own. Profiles are (first's act, second's act). -/
def twoDev (menu₁ menu₂ : Act → Bool) : Bool → Act × Act → Act × Act → Prop
  | true, (_, y), (x', y') => menu₁ x' = true ∧ y' = y
  | false, (x, _), (x', y') => menu₂ y' = true ∧ x' = x

/-- The two choosers' utility: `rank₁ x y` to the first, `rank₂ x y` to the second. -/
def twoUtility (rank₁ rank₂ : Act → Act → Nat) : Bool → Act × Act → Nat
  | true, (x, y) => rank₁ x y
  | false, (x, y) => rank₂ x y

/-- On the menus, an equilibrium of the pair game is `EndogenousOrder.PureNash`. An adapter. -/
theorem two_equilibrium_iff_pureNash {menu₁ menu₂ : Act → Bool} {rank₁ rank₂ : Act → Act → Nat}
    {x y : Act} (h₁ : menu₁ x = true) (h₂ : menu₂ y = true) :
    Equilibrium (twoDev menu₁ menu₂) (byUtility (twoUtility rank₁ rank₂)) (x, y) ↔
      EndogenousOrder.PureNash rank₁ rank₂ menu₁ menu₂ x y :=
  ⟨fun eq => ⟨h₁, h₂, fun x' m => Nat.le_of_not_lt (eq true (x', y) ⟨m, rfl⟩),
    fun y' m => Nat.le_of_not_lt (eq false (x, y') ⟨m, rfl⟩)⟩,
   fun ⟨_, _, first, second⟩ i q d => match i, q, d with
    | true, (x', _), ⟨m, rfl⟩ => Nat.not_lt_of_le (first x' m)
    | false, (_, y'), ⟨m, rfl⟩ => Nat.not_lt_of_le (second y' m)⟩

/-- On one menu with one utility, an equilibrium of the pair game is `Weighting.MutualBest`: the adapter
above composed with `EndogenousOrder.sym_pureNash_iff_mutualBest`. -/
theorem symm_equilibrium_iff_mutualBest {menu : Act → Bool} {yield : Act → Act → Nat} {x y : Act}
    (hx : menu x = true) (hy : menu y = true) :
    Equilibrium (twoDev menu menu) (byUtility (twoUtility yield (fun a b => yield b a))) (x, y) ↔
      Weighting.MutualBest yield menu x y :=
  (two_equilibrium_iff_pureNash hx hy).trans (EndogenousOrder.sym_pureNash_iff_mutualBest yield menu x y)

/-- A move of the pair game from a profile on the menus ends on the menus. -/
theorem twoDev_menus {menu₁ menu₂ : Act → Bool} :
    ∀ (i : Bool) (p q : Act × Act), twoDev menu₁ menu₂ i p q →
      menu₁ p.1 = true ∧ menu₂ p.2 = true → menu₁ q.1 = true ∧ menu₂ q.2 = true
  | true, (_, _), (_, _), ⟨m, same⟩, before => ⟨m, (congrArg menu₂ same).trans before.2⟩
  | false, (_, _), (_, _), ⟨m, same⟩, before => ⟨(congrArg menu₁ same).trans before.1, m⟩

/-- **From a start on the menus, every better-response course of the pair game stays on the menus.** -/
theorem twoDev_orbit_on_menu {menu₁ menu₂ : Act → Bool}
    {better : Bool → Act × Act → Act × Act → Prop} {next : Act × Act → Act × Act}
    (br : BetterResponse (twoDev menu₁ menu₂) better next) {x y : Act} (h₁ : menu₁ x = true)
    (h₂ : menu₂ y = true) :
    ∀ n, menu₁ (Law.orbit next (x, y) n).1 = true ∧ menu₂ (Law.orbit next (x, y) n).2 = true
  | 0 => ⟨h₁, h₂⟩
  | n + 1 => match br.1 (Law.orbit next (x, y) n) with
    | .inl same => Eq.subst (motive := fun z => menu₁ z.1 = true ∧ menu₂ z.2 = true) same.symm
        (twoDev_orbit_on_menu br h₁ h₂ n)
    | .inr ⟨i, d, _⟩ => twoDev_menus i _ _ d (twoDev_orbit_on_menu br h₁ h₂ n)

/-- **A pure Nash equilibrium of two choosers on menus, under a potential on the menus.** Where every
improvement from a profile on the menus raises `Φ`, and `Φ` is at most `B` on the menus, every
better-response course from a profile on the menus is at an `EndogenousOrder.PureNash` within
`B - Φ (x, y)` steps and stays there. Nothing is asked off the menus: the course stays on them
(`twoDev_orbit_on_menu`), so the potential marks it (`marks_of_rising_steps`). -/
theorem two_comes_to_pureNash {menu₁ menu₂ : Act → Bool} {rank₁ rank₂ : Act → Act → Nat}
    {Φ : Act × Act → Nat} {next : Act × Act → Act × Act}
    (pot : ∀ p q, menu₁ p.1 = true → menu₂ p.2 = true →
      Improves (twoDev menu₁ menu₂) (byUtility (twoUtility rank₁ rank₂)) p q → Φ p < Φ q)
    (br : BetterResponse (twoDev menu₁ menu₂) (byUtility (twoUtility rank₁ rank₂)) next) {B : Nat}
    (bounded : ∀ a b, menu₁ a = true → menu₂ b = true → Φ (a, b) ≤ B) {x y : Act}
    (h₁ : menu₁ x = true) (h₂ : menu₂ y = true) :
    ∃ k, k ≤ B - Φ (x, y) ∧ EndogenousOrder.PureNash rank₁ rank₂ menu₁ menu₂
      (Law.orbit next (x, y) k).1 (Law.orbit next (x, y) k).2 ∧
      ∀ j, Law.orbit next (x, y) (k + j) = Law.orbit next (x, y) k :=
  have onMenu := twoDev_orbit_on_menu br h₁ h₂
  match comes_to_equilibrium_within_slack br
      (marks_of_rising_steps br fun n imp => pot _ _ (onMenu n).1 (onMenu n).2 imp)
      (fun n => bounded (Law.orbit next (x, y) n).1 (Law.orbit next (x, y) n).2
        (onMenu n).1 (onMenu n).2) with
  | ⟨k, within, eq, stays⟩ =>
    ⟨k, within, (two_equilibrium_iff_pureNash (onMenu k).1 (onMenu k).2).mp eq, stays⟩

end Two

/-! ## Exact potentials of two choosers on a grid

Two choosers each pick a place of `0, …, N`; each may move its own coordinate to any place of the
grid. The four-cycle law of Monderer and Shapley (1996, credited by content and not checked against
the paper) is read here as the case of `CircleAggregation`'s grid law over edge labels
(`CircleAggregation.flat_iff_potential`): the first chooser's gain along a row and the second's up a
column are the labels, as difference pairs (`Becoming.Integers.Same`, `plus`). -/

section Grid

open Becoming.Integers (Same plus swap)

/-- The moves of two choosers on the grid `0, …, N`: the first (`true`) moves the first coordinate,
the second (`false`) the second, each to any place of the grid, from a profile on the grid. A
profile off the grid has no moves. -/
def gridDev (N : Nat) : Bool → Nat × Nat → Nat × Nat → Prop
  | true, (x, y), (x', y') => x ≤ N ∧ y ≤ N ∧ x' ≤ N ∧ y' = y
  | false, (x, y), (x', y') => x ≤ N ∧ y ≤ N ∧ y' ≤ N ∧ x' = x

/-- The first chooser's gain moving from `x` to `x + 1` in row `y`, as a difference pair. -/
def firstGain (pay₁ : Nat → Nat → Nat) (x y : Nat) : Nat × Nat := (pay₁ (x + 1) y, pay₁ x y)

/-- The second chooser's gain moving from `y` to `y + 1` in column `x`, as a difference pair. -/
def secondGain (pay₂ : Nat → Nat → Nat) (x y : Nat) : Nat × Nat := (pay₂ x (y + 1), pay₂ x y)

/-- The movers' gains, as a difference pair, round the four-cycle of unilateral moves
`(x, y) → (x', y) → (x', y') → (x, y') → (x, y)`: the first moves, then the second, then the first
back, then the second back. -/
def cycleSum (pay₁ pay₂ : Nat → Nat → Nat) (x x' y y' : Nat) : Nat × Nat :=
  plus (plus (pay₁ x' y, pay₁ x y) (pay₂ x' y', pay₂ x' y))
    (plus (pay₁ x y', pay₁ x' y') (pay₂ x y, pay₂ x y'))

/-- `f 0 + f 1 + … + f N`. -/
def sumThrough (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | N + 1 => sumThrough f N + f (N + 1)

/-- Each of `f 0, …, f N` is at most their sum. -/
theorem le_sumThrough (f : Nat → Nat) : ∀ {N k : Nat}, k ≤ N → f k ≤ sumThrough f N
  | N, _, .refl => match N with
    | 0 => Nat.le_refl _
    | _ + 1 => Nat.le_add_left _ _
  | _, _, .step le => Nat.le_trans (le_sumThrough f le) (Nat.le_add_right _ _)

/-- Adding a pair of equal parts changes nothing. -/
theorem pair_zero (r : Nat × Nat) (b : Nat) : Same (plus r (b, b)) r :=
  show r.1 + b + r.2 = r.1 + (r.2 + b) by rw [Nat.add_right_comm r.1 b r.2, Nat.add_assoc r.1 r.2 b]

/-- Going from `c` to `b` and then from `b` to `e` is going from `c` to `e`. -/
theorem pair_step (r : Nat × Nat) (b c e : Nat) : Same (plus (plus r (b, c)) (e, b)) (plus r (e, c)) :=
  (Integers.Same.of_eq (CircleAggregation.plus_assoc r (b, c) (e, b))).trans
    ((Integers.Same.refl r).add (show b + e + c = e + (c + b) by
      rw [Nat.add_comm b e, Nat.add_assoc e b c, Nat.add_comm b c]))

/-- Along `0, …, N`, where each step's label is the difference of `a` across it, the stretch from `0`
to `x` adds the difference of `a` from `0` to `x`. -/
theorem from_origin {N : Nat} {R : Nat → Nat × Nat} {a : Nat → Nat}
    (step : ∀ x, x < N → Same (plus (R x) (a (x + 1), a x)) (R (x + 1))) :
    ∀ x, x ≤ N → Same (plus (R 0) (a x, a 0)) (R x)
  | 0, _ => pair_zero (R 0) (a 0)
  | x + 1, le =>
    (pair_step (R 0) (a x) (a 0) (a (x + 1))).symm.trans
      (((from_origin step x (Nat.le_of_succ_le le)).add
        (Integers.Same.refl (a (x + 1), a x))).trans (step x le))

/-- **Differences along a line, for any two places.** Along `0, …, N`, where each step's label is the
difference of `a` across it, the move from `x` to `x'` adds the difference of `a` from `x` to `x'`,
in either direction. Both are read from `0` (`from_origin`). -/
theorem line_differences {N : Nat} {R : Nat → Nat × Nat} {a : Nat → Nat}
    (step : ∀ x, x < N → Same (plus (R x) (a (x + 1), a x)) (R (x + 1))) {x x' : Nat}
    (hx : x ≤ N) (hx' : x' ≤ N) : Same (plus (R x) (a x', a x)) (R x') :=
  ((((from_origin step x hx).symm.add (Integers.Same.refl (a x', a x))).trans
    (pair_step (R 0) (a x) (a 0) (a x'))).trans (from_origin step x' hx'))

/-- **From a difference-pair potential to one in `Nat`.** Where `A` and `B` have negative parts at most
`K`, a move whose utility goes from `w` to `u` exactly as `A` goes to `B` changes the utility exactly as
`A.1 + (K - A.2)` goes to `B.1 + (K - B.2)`. -/
theorem shift_exact {A B : Nat × Nat} {u w K : Nat} (hA : A.2 ≤ K) (hB : B.2 ≤ K)
    (same : Same (plus A (u, w)) B) : u + (A.1 + (K - A.2)) = w + (B.1 + (K - B.2)) :=
  have moved : A.1 + u + B.2 = B.1 + (A.2 + w) := same
  Becoming.add_right_cancel (A.2 + B.2) (calc
    u + (A.1 + (K - A.2)) + (A.2 + B.2) = A.1 + u + (K - A.2) + (A.2 + B.2) :=
        congrArg (· + (A.2 + B.2))
          ((Nat.add_left_comm u A.1 (K - A.2)).trans (Nat.add_assoc A.1 u (K - A.2)).symm)
    _ = A.1 + u + B.2 + (A.2 + (K - A.2)) := Integers.nat_rearrange (A.1 + u) (K - A.2) A.2 B.2
    _ = B.1 + (A.2 + w) + K := by rw [Becoming.add_sub_of_le hA, moved]
    _ = B.1 + w + A.2 + (K - B.2 + B.2) := by
        rw [Naturals.sub_add_cancel hB, Nat.add_assoc B.1 w A.2, Nat.add_comm w A.2]
    _ = B.1 + w + (K - B.2) + (A.2 + B.2) := (Nat.add_add_add_comm (B.1 + w) (K - B.2) A.2 B.2).symm
    _ = w + (B.1 + (K - B.2)) + (A.2 + B.2) :=
        congrArg (· + (A.2 + B.2))
          ((Nat.add_assoc B.1 w (K - B.2)).trans (Nat.add_left_comm B.1 w (K - B.2))))

/-- An exact step in `Nat` read in difference pairs. -/
theorem exact_pair {u a w b : Nat} (e : u + a = w + b) : Same (plus (a, 0) (u, w)) (b, 0) :=
  show a + u + 0 = b + (0 + w) by rw [Nat.add_zero, Nat.zero_add, Nat.add_comm a u, e, Nat.add_comm w b]

/-- **Round a closed walk of four exact steps the labels sum to zero.** -/
theorem loop_zero {P₀ P₁ P₂ P₃ s₁ s₂ s₃ s₄ : Nat × Nat} (h₁ : Same (plus P₀ s₁) P₁)
    (h₂ : Same (plus P₁ s₂) P₂) (h₃ : Same (plus P₂ s₃) P₃) (h₄ : Same (plus P₃ s₄) P₀) :
    Same (plus (plus s₁ s₂) (plus s₃ s₄)) (0, 0) :=
  CircleAggregation.same_cancel_left (p := P₀)
    ((Integers.Same.of_eq (((CircleAggregation.plus_assoc P₀ (plus s₁ s₂) (plus s₃ s₄)).symm.trans
        (congrArg (fun z => plus z (plus s₃ s₄)) (CircleAggregation.plus_assoc P₀ s₁ s₂).symm)).trans
          (CircleAggregation.plus_assoc (plus (plus P₀ s₁) s₂) s₃ s₄).symm)).trans
      ((((((h₁.add (Integers.Same.refl s₂)).trans h₂).add (Integers.Same.refl s₃)).trans h₃).add
        (Integers.Same.refl s₄)).trans h₄))

variable {N : Nat} {pay₁ pay₂ : Nat → Nat → Nat}

/-- **Under an exact potential every four-cycle of unilateral moves gains nothing.** Each of the four
moves changes its mover's utility as it changes the potential, and the potential comes back
(`loop_zero`). -/
theorem cycles_of_exact {Φ : Nat × Nat → Nat} (exact : ExactPotential (gridDev N) (twoUtility pay₁ pay₂) Φ) :
    ∀ x x' y y', x ≤ N → x' ≤ N → y ≤ N → y' ≤ N → Same (cycleSum pay₁ pay₂ x x' y y') (0, 0) :=
  fun x x' y y' hx hx' hy hy' => loop_zero
    (exact_pair (exact true (x, y) (x', y) ⟨hx, hy, hx', rfl⟩))
    (exact_pair (exact false (x', y) (x', y') ⟨hx', hy, hy', rfl⟩))
    (exact_pair (exact true (x', y') (x, y') ⟨hx', hy', hx, rfl⟩))
    (exact_pair (exact false (x, y') (x, y) ⟨hx, hy', hy, rfl⟩))

/-- Four-cycles gaining nothing make every cell of the grid flat for the two gains: the cell's
four-cycle, read by `CircleAggregation.same_of_loop`. -/
theorem flat_of_cycles
    (cycles : ∀ x x' y y', x ≤ N → x' ≤ N → y ≤ N → y' ≤ N →
      Same (cycleSum pay₁ pay₂ x x' y y') (0, 0)) :
    CircleAggregation.Flat N (firstGain pay₁) (secondGain pay₂) :=
  fun x y hx hy => CircleAggregation.same_of_loop
    ((Integers.Same.of_eq (congrArg (plus (plus (firstGain pay₁ x y) (secondGain pay₂ (x + 1) y)))
        (CircleAggregation.plus_comm (swap (secondGain pay₂ x y)) (swap (firstGain pay₁ x (y + 1)))))).trans
      (cycles x (x + 1) y (y + 1) (Nat.le_of_lt hx) hx (Nat.le_of_lt hy) hy))

/-- **Flat cells give an exact potential in `Nat`.** `CircleAggregation.flat_iff_potential` gives a
difference-pair potential whose differences along each row are the first chooser's gains and up each
column the second's. Along a line those differences add up between any two places
(`line_differences`), so every unilateral move, not only a step, changes the mover's utility as it
changes the potential. Lifting the negative parts by their sum over the grid (`shift_exact`) makes
the potential a `Nat` one. -/
theorem exact_of_flat (flat : CircleAggregation.Flat N (firstGain pay₁) (secondGain pay₂)) :
    ∃ Φ, ExactPotential (gridDev N) (twoUtility pay₁ pay₂) Φ :=
  match CircleAggregation.flat_iff_potential.mp flat with
  | ⟨P, hDiff, vDiff⟩ =>
    let K := sumThrough (fun x => sumThrough (fun y => (P x y).2) N) N
    have bound : ∀ x y, x ≤ N → y ≤ N → (P x y).2 ≤ K := fun x _ hx hy =>
      Nat.le_trans (le_sumThrough (fun y => (P x y).2) hy)
        (le_sumThrough (fun x => sumThrough (fun y => (P x y).2) N) hx)
    ⟨fun p => (P p.1 p.2).1 + (K - (P p.1 p.2).2), fun i p q d => match i, p, q, d with
      | true, (x, y), (x', _), ⟨hx, hy, hx', rfl⟩ =>
        shift_exact (bound x y hx hy) (bound x' y hx' hy)
          (line_differences (R := fun x => P x y) (a := fun x => pay₁ x y)
            (fun x hx => hDiff x y hx hy) hx hx')
      | false, (x, y), (_, y'), ⟨hx, hy, hy', rfl⟩ =>
        shift_exact (bound x y hx hy) (bound x y' hx hy')
          (line_differences (R := fun y => P x y) (a := fun y => pay₂ x y)
            (fun y hy => vDiff x y hx hy) hy hy')⟩

/-- **An exact potential exists exactly where every cell is flat.** For two choosers on the grid
`0, …, N` with utilities `pay₁`, `pay₂` in `Nat`, some `Φ` changes with every unilateral move
exactly as the mover's utility does if and only if, round every cell, the first's gain along the
bottom plus the second's up the right side equals the second's up the left side plus the first's
along the top: the gains are flat labels for `CircleAggregation.Flat`. The hard half is a case of
`CircleAggregation.flat_iff_potential` (`exact_of_flat`). -/
theorem exact_potential_iff_flat :
    (∃ Φ, ExactPotential (gridDev N) (twoUtility pay₁ pay₂) Φ) ↔
      CircleAggregation.Flat N (firstGain pay₁) (secondGain pay₂) :=
  ⟨fun ⟨_, exact⟩ => flat_of_cycles (cycles_of_exact exact), exact_of_flat⟩

/-- **An exact potential exists exactly where every four-cycle of unilateral moves gains nothing**
(the four-cycle criterion, credited by content to Monderer and Shapley 1996). On the grid it is
enough to check the cells (`exact_potential_iff_flat`). -/
theorem exact_potential_iff_cycles :
    (∃ Φ, ExactPotential (gridDev N) (twoUtility pay₁ pay₂) Φ) ↔
      ∀ x x' y y', x ≤ N → x' ≤ N → y ≤ N → y' ≤ N → Same (cycleSum pay₁ pay₂ x x' y y') (0, 0) :=
  ⟨fun ⟨_, exact⟩ => cycles_of_exact exact, fun cycles => exact_of_flat (flat_of_cycles cycles)⟩

end Grid

/-! ## Mixed weights of two acts

A mix of two acts is a pair of `Nat` weights `(on true, on false)`; `ofTotal n` admits the pairs of
total `n`, so the menu of a mixed extension is the weights of one total. `mixUtility pays w v` is what a
mix `w` earns against a mix `v`, each pair of acts weighted by the product of their weights. -/

section Mixed

/-- What the weights `w` earn against the weights `v`, where `pays a b` is what `a` earns against
`b`. -/
def mixUtility (pays : Bool → Bool → Nat) : Nat × Nat → Nat × Nat → Nat :=
  fun w v => w.1 * (v.1 * pays true true + v.2 * pays true false) +
    w.2 * (v.1 * pays false true + v.2 * pays false false)

/-- The weights of total `n`. -/
def ofTotal (n : Nat) : Nat × Nat → Bool := fun w => Nat.beq (w.1 + w.2) n

/-- Where both acts earn alike against `v`, every mix earns its total times that. -/
theorem mixUtility_of_indifferent (pays : Bool → Bool → Nat) {v : Nat × Nat}
    (same : v.1 * pays true true + v.2 * pays true false =
      v.1 * pays false true + v.2 * pays false false) (w : Nat × Nat) :
    mixUtility pays w v = (w.1 + w.2) * (v.1 * pays true true + v.2 * pays true false) :=
  (congrArg (fun z => w.1 * (v.1 * pays true true + v.2 * pays true false) + w.2 * z) same.symm).trans
    (add_mul_split w.1 w.2 _).symm

/-- With two acts, an act is a best reply to `y` where the other act earns no more against `y`. -/
theorem best_against {pays : Bool → Bool → Nat} {x y : Bool} (other : pays (!x) y ≤ pays x y) :
    ∀ x', pays x' y ≤ pays x y := fun x' => match x', x, other with
  | true, true, _ => Nat.le_refl _
  | false, false, _ => Nat.le_refl _
  | false, true, h => h
  | true, false, h => h

/-- **Every symmetric two-act game has a pure mutual best response** (`Weighting.MutualBest`), possibly
asymmetric: both `true` where `true` is a best reply to itself, both `false` where `false` is, and
otherwise one of each. -/
theorem symmetric_two_act_pure (pays : Bool → Bool → Nat) :
    ∃ x y, Weighting.MutualBest pays (fun _ => true) x y :=
  match Nat.lt_or_ge (pays true true) (pays false true),
      Nat.lt_or_ge (pays false false) (pays true false) with
  | .inr ca, _ => ⟨true, true, rfl, rfl, fun x' _ => best_against (x := true) (y := true) ca x',
      fun y' _ => best_against (x := true) (y := true) ca y'⟩
  | _, .inr bd => ⟨false, false, rfl, rfl, fun x' _ => best_against (x := false) (y := false) bd x',
      fun y' _ => best_against (x := false) (y := false) bd y'⟩
  | .inl ac, .inl db => ⟨true, false, rfl, rfl,
      fun x' _ => best_against (x := true) (y := false) (Nat.le_of_lt db) x',
      fun y' _ => best_against (x := false) (y := true) (Nat.le_of_lt ac) y'⟩

/-- The earnings equation of the mixing weights, in `Nat`. -/
theorem indifference_arith (a d k m : Nat) : k * a + m * (d + k) = k * (a + m) + m * d :=
  calc k * a + m * (d + k) = k * a + (m * d + m * k) := congrArg (k * a + ·) (Nat.mul_add m d k)
    _ = k * a + (m * k + m * d) := congrArg (k * a + ·) (Nat.add_comm _ _)
    _ = k * a + (k * m + m * d) := congrArg (fun z => k * a + (z + m * d)) (Nat.mul_comm m k)
    _ = k * a + k * m + m * d := (Nat.add_assoc _ _ _).symm
    _ = k * (a + m) + m * d := congrArg (· + m * d) (Nat.mul_add k a m).symm

/-- The utilities read with the two acts' places exchanged, in `Nat`. -/
theorem transpose_arith (w1 w2 v1 v2 a b c d : Nat) :
    w1 * (v1 * a + v2 * b) + w2 * (v1 * c + v2 * d) =
      v1 * (w1 * a + w2 * c) + v2 * (w1 * b + w2 * d) :=
  calc w1 * (v1 * a + v2 * b) + w2 * (v1 * c + v2 * d)
      = (w1 * (v1 * a) + w1 * (v2 * b)) + (w2 * (v1 * c) + w2 * (v2 * d)) :=
        Naturals.add_congr (CoreHelpers.mul_add_nat w1 _ _) (CoreHelpers.mul_add_nat w2 _ _)
    _ = (v1 * (w1 * a) + v2 * (w1 * b)) + (v1 * (w2 * c) + v2 * (w2 * d)) :=
        Naturals.add_congr (Naturals.add_congr (mul_turn _ _ _) (mul_turn _ _ _))
          (Naturals.add_congr (mul_turn _ _ _) (mul_turn _ _ _))
    _ = (v1 * (w1 * a) + v2 * (w1 * b)) + (v2 * (w2 * d) + v1 * (w2 * c)) :=
        congrArg (_ + ·) (Nat.add_comm _ _)
    _ = (v1 * (w1 * a) + v1 * (w2 * c)) + (v2 * (w1 * b) + v2 * (w2 * d)) :=
        Naturals.add_regroup _ _ _ _
    _ = v1 * (w1 * a + w2 * c) + v2 * (w1 * b + w2 * d) :=
        (Naturals.add_congr (CoreHelpers.mul_add_nat v1 _ _) (CoreHelpers.mul_add_nat v2 _ _)).symm

/-- What the second earns, read from its own side: `mixUtility B w v` with `B` indexed (first's act,
second's act) is `mixUtility` of the exchanged utilities, with the second's weights first. -/
theorem mixUtility_transpose (B : Bool → Bool → Nat) (w v : Nat × Nat) :
    mixUtility B w v = mixUtility (fun a b => B b a) v w :=
  transpose_arith w.1 w.2 v.1 v.2 (B true true) (B true false) (B false true) (B false false)

/-- **Mutual indifference is an equilibrium of the mixed extension.** Two choosers with two acts each,
with utility `A x y` to the first and `B x y` to the second: where both of the first's acts earn
alike against the second's weights `v`, and both of the second's acts earn alike against the first's
weights `w`, the pair `w, v` is an `EndogenousOrder.PureNash` of the earnings on the weights of their
totals. -/
theorem mixed_nash_of_indifferent (A B : Bool → Bool → Nat) {w v : Nat × Nat}
    (rowSame : v.1 * A true true + v.2 * A true false = v.1 * A false true + v.2 * A false false)
    (colSame : w.1 * B true true + w.2 * B false true = w.1 * B true false + w.2 * B false false) :
    EndogenousOrder.PureNash (mixUtility A) (mixUtility B) (ofTotal (w.1 + w.2)) (ofTotal (v.1 + v.2)) w v :=
  ⟨beq_self _, beq_self _,
   fun w' m => Nat.le_of_eq ((mixUtility_of_indifferent A rowSame w').trans
     ((congrArg (· * _) (Nat.eq_of_beq_eq_true m)).trans (mixUtility_of_indifferent A rowSame w).symm)),
   fun v' m => Nat.le_of_eq ((mixUtility_transpose B w v').trans
     ((mixUtility_of_indifferent (fun a b => B b a) colSame v').trans
       ((congrArg (· * _) (Nat.eq_of_beq_eq_true m)).trans
         ((mixUtility_of_indifferent (fun a b => B b a) colSame v).symm.trans
           (mixUtility_transpose B w v).symm))))⟩

/-- Weights of total `n` against which both acts earn alike are a symmetric mutual best response of
the mixed extension on the weights of total `n`: the case of `mixed_nash_of_indifferent` with the
second's utilities the first's exchanged, where the second's indifference is the first's, and both halves
of `Weighting.MutualBest` at one profile are the first chooser's half. -/
theorem mutualBest_of_indifferent (pays : Bool → Bool → Nat) {n : Nat} {v : Nat × Nat}
    (total : v.1 + v.2 = n)
    (same : v.1 * pays true true + v.2 * pays true false =
      v.1 * pays false true + v.2 * pays false false) :
    Weighting.MutualBest (mixUtility pays) (ofTotal n) v v :=
  match mixed_nash_of_indifferent pays (fun a b => pays b a) (w := v) (v := v) same same with
  | ⟨onMenu, _, top, _⟩ =>
    have onMenu' : ofTotal n v = true :=
      Eq.subst (motive := fun z => ofTotal z v = true) total onMenu
    have top' : ∀ w, ofTotal n w = true → mixUtility pays w v ≤ mixUtility pays v v := fun w m =>
      top w (Eq.subst (motive := fun z => ofTotal z w = true) total.symm m)
    ⟨onMenu', onMenu', top', top'⟩

/-- **Every symmetric two-act game has a symmetric mutual best response, pure or mixed**, constructively
and without a fixed-point theorem. Where neither act is a best reply to itself, the weights
`(b - d, c - a)` (with `a, b, c, d` the utilities of true-true, true-false, false-true, false-false)
make both acts earn alike, so they are a symmetric mutual best response of the mixed extension on the
weights of their total. -/
theorem symmetric_two_act_equilibrium (pays : Bool → Bool → Nat) :
    Weighting.MutualBest pays (fun _ => true) true true ∨
      Weighting.MutualBest pays (fun _ => true) false false ∨
        ∃ k m, 0 < k ∧ 0 < m ∧ Weighting.MutualBest (mixUtility pays) (ofTotal (k + m)) (k, m) (k, m) :=
  match Nat.lt_or_ge (pays true true) (pays false true),
      Nat.lt_or_ge (pays false false) (pays true false) with
  | .inr ca, _ => .inl ⟨rfl, rfl, fun x' _ => best_against (x := true) (y := true) ca x',
      fun y' _ => best_against (x := true) (y := true) ca y'⟩
  | _, .inr bd => .inr (.inl ⟨rfl, rfl, fun x' _ => best_against (x := false) (y := false) bd x',
      fun y' _ => best_against (x := false) (y := false) bd y'⟩)
  | .inl ac, .inl db => match gap_of_lt db, gap_of_lt ac with
    | ⟨k, hb⟩, ⟨m, hc⟩ => .inr (.inr ⟨k + 1, m + 1, Nat.succ_pos k, Nat.succ_pos m,
        mutualBest_of_indifferent pays rfl
          ((congrArg (fun z => (k + 1) * pays true true + (m + 1) * z) hb).trans
            ((indifference_arith (pays true true) (pays false false) (k + 1) (m + 1)).trans
              (congrArg (fun z => (k + 1) * z + (m + 1) * pays false false) hc.symm)))⟩)

/-- A pure profile of a two-by-two game is a `PureNash` where neither chooser's other act earns more. -/
theorem pure_nash_of (A B : Bool → Bool → Nat) {x y : Bool} (row : A (!x) y ≤ A x y)
    (col : B x (!y) ≤ B x y) : EndogenousOrder.PureNash A B (fun _ => true) (fun _ => true) x y :=
  ⟨rfl, rfl, fun x' _ => best_against (pays := A) row x',
   fun y' _ => best_against (pays := fun b a => B a b) (x := y) (y := x) col y'⟩

/-- **Every two-by-two game has an equilibrium, pure or fully mixed**, constructively and without a
fixed-point theorem. Two choosers with two acts each, with utility `A x y` to the first and `B x y` to
the second in `Nat`: either some pure profile is an `EndogenousOrder.PureNash`, or the best replies
go round a strict cycle, and then positive weights read off the four strict gaps make each chooser
indifferent, so they are an equilibrium of the mixed extension on the weights of their totals
(`mixed_nash_of_indifferent`). Matching pennies falls in the second case
(`MatchingPennies.only_mixed`); its half-half mix (`MatchingPennies.half_mix`) is a case of
`mixed_nash_of_indifferent`, not of this theorem. -/
theorem two_by_two_equilibrium (A B : Bool → Bool → Nat) :
    (∃ x y, EndogenousOrder.PureNash A B (fun _ => true) (fun _ => true) x y) ∨
      ∃ w v : Nat × Nat, 0 < w.1 ∧ 0 < w.2 ∧ 0 < v.1 ∧ 0 < v.2 ∧
        EndogenousOrder.PureNash (mixUtility A) (mixUtility B) (ofTotal (w.1 + w.2)) (ofTotal (v.1 + v.2))
          w v :=
  match Nat.lt_or_ge (A true true) (A false true) with
  | .inr rT =>
    match Nat.lt_or_ge (B true true) (B true false) with
    | .inr cT => .inl ⟨true, true, pure_nash_of A B rT cT⟩
    | .inl c1 =>
      match Nat.lt_or_ge (A true false) (A false false) with
      | .inr r2 => .inl ⟨true, false, pure_nash_of A B r2 (Nat.le_of_lt c1)⟩
      | .inl r2 =>
        match Nat.lt_or_ge (B false false) (B false true) with
        | .inr c2 => .inl ⟨false, false, pure_nash_of A B (Nat.le_of_lt r2) c2⟩
        | .inl c2 =>
          match Nat.lt_or_ge (A false true) (A true true) with
          | .inr r1 => .inl ⟨false, true, pure_nash_of A B r1 (Nat.le_of_lt c2)⟩
          | .inl r1 =>
            match gap_of_lt r1, gap_of_lt r2, gap_of_lt c1, gap_of_lt c2 with
            | ⟨p, hA1⟩, ⟨q, hA4⟩, ⟨r, hB2⟩, ⟨t, hB3⟩ =>
              .inr ⟨(t + 1, r + 1), (q + 1, p + 1), Nat.succ_pos t, Nat.succ_pos r, Nat.succ_pos q,
                Nat.succ_pos p, mixed_nash_of_indifferent A B
                  ((congrArg (fun z => (q + 1) * z + (p + 1) * A true false) hA1).trans
                    ((indifference_arith (A false true) (A true false) (q + 1) (p + 1)).symm.trans
                      (congrArg (fun z => (q + 1) * A false true + (p + 1) * z) hA4.symm)))
                  ((congrArg (fun z => (t + 1) * B true true + (r + 1) * z) hB3).trans
                    ((indifference_arith (B true true) (B false false) (t + 1) (r + 1)).trans
                      (congrArg (fun z => (t + 1) * z + (r + 1) * B false false) hB2.symm)))⟩
  | .inl r1 =>
    match Nat.lt_or_ge (B false true) (B false false) with
    | .inr c2 => .inl ⟨false, true, pure_nash_of A B (Nat.le_of_lt r1) c2⟩
    | .inl c2 =>
      match Nat.lt_or_ge (A false false) (A true false) with
      | .inr r2 => .inl ⟨false, false, pure_nash_of A B r2 (Nat.le_of_lt c2)⟩
      | .inl r2 =>
        match Nat.lt_or_ge (B true false) (B true true) with
        | .inr c1 => .inl ⟨true, false, pure_nash_of A B (Nat.le_of_lt r2) c1⟩
        | .inl c1 =>
          match gap_of_lt r1, gap_of_lt r2, gap_of_lt c1, gap_of_lt c2 with
          | ⟨p, hA3⟩, ⟨q, hA2⟩, ⟨r, hB1⟩, ⟨t, hB4⟩ =>
            .inr ⟨(t + 1, r + 1), (q + 1, p + 1), Nat.succ_pos t, Nat.succ_pos r, Nat.succ_pos q,
              Nat.succ_pos p, mixed_nash_of_indifferent A B
                ((congrArg (fun z => (q + 1) * A true true + (p + 1) * z) hA2).trans
                  ((indifference_arith (A true true) (A false false) (q + 1) (p + 1)).trans
                    (congrArg (fun z => (q + 1) * z + (p + 1) * A false false) hA3.symm)))
                ((congrArg (fun z => (t + 1) * z + (r + 1) * B false true) hB1).trans
                  ((indifference_arith (B true false) (B false true) (t + 1) (r + 1)).symm.trans
                    (congrArg (fun z => (t + 1) * B true false + (r + 1) * z) hB4.symm)))⟩

end Mixed

/-! ## Witnesses -/

/-! The restraint dilemma of `Weighting.Restraint` (the prisoner's dilemma read as a menu), on the wide
menu, as a pair game. `true` is taking. -/
namespace Restraint

/-- The pair game's moves on the wide menu. -/
abbrev dev := twoDev Weighting.Restraint.wide Weighting.Restraint.wide

/-- The pair game's utility. -/
abbrev utility := twoUtility Weighting.Restraint.ownScore (fun a b => Weighting.Restraint.ownScore b a)

/-- How many take. -/
def takers : Bool × Bool → Nat := fun p => cond p.1 1 0 + cond p.2 1 0

theorem takers_le (p : Bool × Bool) : takers p ≤ 2 := Nat.add_le_add (cond_le_one p.1) (cond_le_one p.2)

/-- **The number taking is an exact potential**: each member's gain from taking is one, whatever the
other does. -/
theorem takers_exact : ExactPotential dev utility takers := by
  intro i p q d
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  cases i <;> rcases d with ⟨_, e⟩ <;> cases a <;> cases a' <;> cases b <;> cases b' <;>
    first | rfl | exact Bool.noConfusion e

/-- **Every exact potential is the number taking, up to a constant.** So every exact potential
measures the number taking. Among generalized ordinal potentials this fails (`ordinal_not_takers`);
what holds of the game itself is that every improving move adds exactly one taker
(`improves_adds_taker`). Both members receive less when both take than when both restrain
(`Weighting.Restraint.each_falls`), although the number taking rises from zero to two. -/
theorem every_exact_is_takers (Φ : Bool × Bool → Nat) (ex : ExactPotential dev utility Φ) :
    ∀ p, Φ p = takers p + Φ (false, false) :=
  have e1 : 3 + Φ (false, false) = 2 + Φ (true, false) := ex true (false, false) (true, false) ⟨rfl, rfl⟩
  have e2 : 3 + Φ (false, false) = 2 + Φ (false, true) :=
    ex false (false, false) (false, true) ⟨rfl, rfl⟩
  have e3 : 1 + Φ (true, false) = 0 + Φ (true, true) := ex false (true, false) (true, true) ⟨rfl, rfl⟩
  have htf : Φ (true, false) = 1 + Φ (false, false) :=
    Naturals.add_left_cancel (k := 2) (e1.symm.trans (Nat.add_assoc 2 1 _))
  have hft : Φ (false, true) = 1 + Φ (false, false) :=
    Naturals.add_left_cancel (k := 2) (e2.symm.trans (Nat.add_assoc 2 1 _))
  fun p => match p with
  | (false, false) => (Nat.zero_add _).symm
  | (true, false) => htf
  | (false, true) => hft
  | (true, true) => ((Nat.zero_add _).symm.trans e3.symm).trans
      ((congrArg (1 + ·) htf).trans (Nat.add_assoc 1 1 _).symm)

/-- **Every improving unilateral move adds exactly one taker.** For either member, switching from
restraint to taking raises that member's own utility by one with the other act fixed. Switching
back lowers it by one. -/
theorem improves_adds_taker : ∀ p q, Improves dev (byUtility utility) p q → takers q = takers p + 1 := by
  intro p q imp
  rcases imp with ⟨i, d, up⟩
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  cases i <;> rcases d with ⟨_, e⟩ <;> cases a <;> cases a' <;> cases b <;> cases b' <;>
    first | rfl | exact Bool.noConfusion e | exact absurd up (by decide)

/-- A generalized ordinal potential of the restraint game: `0` at both restraining, `1` and `5` at
the two lone takers, `6` at both taking. -/
def skewPot : Bool × Bool → Nat
  | (false, false) => 0
  | (true, false) => 1
  | (false, true) => 5
  | (true, true) => 6

/-- **A generalized ordinal potential need not be the number taking up to a constant.** `skewPot`
rises along every improving move. At `(false, true)` its value is `5`, while
`takers (false, true) + skewPot (false, false)` is `1 + 0`.
So the uniqueness of `every_exact_is_takers` holds among exact potentials only. -/
theorem ordinal_not_takers : GenOrdinalPotential dev (byUtility utility) skewPot ∧
    skewPot (false, true) ≠ takers (false, true) + skewPot (false, false) := by
  refine ⟨?_, by decide⟩
  intro p q imp
  rcases imp with ⟨i, d, up⟩
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  cases i <;> rcases d with ⟨_, e⟩ <;> cases a <;> cases a' <;> cases b <;> cases b' <;>
    first | decide | exact Bool.noConfusion e | exact absurd up (by decide)

/-- Every unilateral move from both restraining leaves someone restraining. -/
theorem one_mover : ∀ (i : Bool) (q : Bool × Bool), dev i (false, false) q → q ≠ (true, true)
  | true, (_, _), ⟨_, e⟩, h => Bool.noConfusion (e.symm.trans (congrArg Prod.snd h))
  | false, (_, _), ⟨_, e⟩, h => Bool.noConfusion (e.symm.trans (congrArg Prod.fst h))

/-- Both taking is the equilibrium (`Weighting.Restraint.wide_best_iff`). -/
theorem both_take : Equilibrium dev (byUtility utility) (true, true) :=
  (symm_equilibrium_iff_mutualBest (menu := Weighting.Restraint.wide)
    (yield := Weighting.Restraint.ownScore) rfl rfl).mpr ((Weighting.Restraint.wide_best_iff true true).mpr ⟨rfl, rfl⟩)

/-- A rule that takes: the first member takes if it restrains, else the second. -/
def take : Bool × Bool → Bool × Bool
  | (false, b) => (true, b)
  | (true, _) => (true, true)

/-- `take` is a better-response rule, so the claims for every rule below are not empty. -/
theorem take_rule : BetterResponse dev (byUtility utility) take :=
  ⟨fun p => match p with
    | (false, false) => .inr ⟨true, ⟨rfl, rfl⟩, by decide⟩
    | (false, true) => .inr ⟨true, ⟨rfl, rfl⟩, by decide⟩
    | (true, false) => .inr ⟨false, ⟨rfl, rfl⟩, by decide⟩
    | (true, true) => .inl rfl,
   fun p q ⟨i, d, up⟩ => match p, d, up with
    | (false, _), _, _ => fun h => Bool.noConfusion (congrArg Prod.fst h)
    | (true, false), _, _ => fun h => Bool.noConfusion (congrArg Prod.snd h)
    | (true, true), d, up => absurd up (both_take i q d)⟩

theorem both_of {q : Bool × Bool} : q.1 = true ∧ q.2 = true → q = (true, true) :=
  match q with
  | (true, true) => fun _ => rfl
  | (false, _) => fun h => Bool.noConfusion h.1
  | (true, false) => fun h => Bool.noConfusion h.2

/-- **Every better-response course locks at both taking from step two on, from every start and under
every rule.** It calls `comes_to_equilibrium_within_slack` at the mark of the exact potential `takers`
(bound 2), then `symm_equilibrium_iff_mutualBest` and `Weighting.Restraint.wide_best_iff`. Each gets
less there than under mutual restraint (`Weighting.Restraint.each_falls`). -/
theorem course_takes {next : Bool × Bool → Bool × Bool} (br : BetterResponse dev (byUtility utility) next)
    (p : Bool × Bool) : ∀ j, Law.orbit next p (2 + j) = (true, true) :=
  match comes_to_equilibrium_within_slack br (potential_marks takers_exact.genOrdinal br p)
      (fun _ => takers_le _) with
  | ⟨k, within, eq, stays⟩ =>
    have both := (Weighting.Restraint.wide_best_iff _ _).mp
      ((symm_equilibrium_iff_mutualBest (menu := Weighting.Restraint.wide)
        (yield := Weighting.Restraint.ownScore) (x := (Law.orbit next p k).1)
        (y := (Law.orbit next p k).2) rfl rfl).mp eq)
    match le_dest (Nat.le_trans within (Nat.sub_le 2 (takers p))) with
    | ⟨d, gap⟩ => fun j =>
      (congrArg (fun z => Law.orbit next p (z + j)) gap).trans
        ((congrArg (Law.orbit next p) (Nat.add_assoc k d j)).trans
          ((stays (d + j)).trans (both_of both)))

/-- **The slack is attained**: from both restraining no better-response rule is at both taking after
one step, so the bound `2 - takers (false, false) = 2` cannot be lowered. -/
theorem slack_attained {next : Bool × Bool → Bool × Bool} (br : BetterResponse dev (byUtility utility) next) :
    Law.orbit next (false, false) 1 ≠ (true, true) :=
  match br.1 (false, false) with
  | .inl same => fun h => Bool.noConfusion (congrArg Prod.fst (same.symm.trans h))
  | .inr ⟨i, d, _⟩ => one_mover i _ d

end Restraint

/-! The stag hunt: `true` is hunting stag. Stag-stag gets 3 each; a lone stag hunter gets 0; hare gets
2 whatever the other does. -/
namespace StagHunt

def hunt : Bool → Bool → Nat
  | true, true => 3
  | true, false => 0
  | false, true => 2
  | false, false => 2

abbrev dev := twoDev (fun (_ : Bool) => true) (fun _ => true)

abbrev utility := twoUtility hunt (fun a b => hunt b a)

/-- An exact potential of the stag hunt. -/
def huntPot : Bool × Bool → Nat
  | (true, true) => 1
  | (false, false) => 2
  | (true, false) => 0
  | (false, true) => 0

/-- A generalized ordinal potential that puts stag-stag on top. -/
def stagPot : Bool × Bool → Nat
  | (true, true) => 2
  | (false, false) => 1
  | (true, false) => 0
  | (false, true) => 0

/-- Moves the lone stag hunter to hare. -/
def toHare : Bool × Bool → Bool × Bool
  | (true, false) => (false, false)
  | (false, true) => (false, false)
  | (true, true) => (true, true)
  | (false, false) => (false, false)

/-- Moves the hare hunter to stag. -/
def toStag : Bool × Bool → Bool × Bool
  | (true, false) => (true, true)
  | (false, true) => (true, true)
  | (true, true) => (true, true)
  | (false, false) => (false, false)

theorem two_equilibria : Equilibrium dev (byUtility utility) (true, true) ∧ Equilibrium dev (byUtility utility) (false, false) :=
  ⟨(symm_equilibrium_iff_mutualBest (menu := fun _ => true) (yield := hunt) rfl rfl).mpr
      ⟨rfl, rfl, fun x' _ => best_against (by decide) x', fun y' _ => best_against (by decide) y'⟩,
   (symm_equilibrium_iff_mutualBest (menu := fun _ => true) (yield := hunt) rfl rfl).mpr
      ⟨rfl, rfl, fun x' _ => best_against (by decide) x', fun y' _ => best_against (by decide) y'⟩⟩

/-- **The rule decides which equilibrium is reached.** From the same profile two better-response
rules reach different equilibria in one step: the utilities fix which rules are better-response rules,
but which equilibrium is reached is fixed by the rule and the start, not by the utilities alone. Told beside `Training.settled_stays`, not a call of it. -/
theorem rule_decides : BetterResponse dev (byUtility utility) toHare ∧ BetterResponse dev (byUtility utility) toStag ∧
    Law.orbit toHare (true, false) 1 = (false, false) ∧ Law.orbit toStag (true, false) 1 = (true, true) :=
  ⟨⟨fun p => match p with
      | (true, true) => .inl rfl
      | (false, false) => .inl rfl
      | (true, false) => .inr ⟨true, ⟨rfl, rfl⟩, by decide⟩
      | (false, true) => .inr ⟨false, ⟨rfl, rfl⟩, by decide⟩,
    fun p q ⟨i, d, up⟩ => match p, d, up with
      | (true, true), d, up => absurd up (two_equilibria.1 i q d)
      | (false, false), d, up => absurd up (two_equilibria.2 i q d)
      | (true, false), _, _ => fun h => Bool.noConfusion (congrArg Prod.fst h)
      | (false, true), _, _ => fun h => Bool.noConfusion (congrArg Prod.snd h)⟩,
   ⟨fun p => match p with
      | (true, true) => .inl rfl
      | (false, false) => .inl rfl
      | (true, false) => .inr ⟨false, ⟨rfl, rfl⟩, by decide⟩
      | (false, true) => .inr ⟨true, ⟨rfl, rfl⟩, by decide⟩,
    fun p q ⟨i, d, up⟩ => match p, d, up with
      | (true, true), d, up => absurd up (two_equilibria.1 i q d)
      | (false, false), d, up => absurd up (two_equilibria.2 i q d)
      | (true, false), _, _ => fun h => Bool.noConfusion (congrArg Prod.snd h)
      | (false, true), _, _ => fun h => Bool.noConfusion (congrArg Prod.fst h)⟩,
   rfl, rfl⟩

theorem huntPot_exact : ExactPotential dev utility huntPot := by
  intro i p q d
  rcases p with ⟨a, b⟩
  rcases q with ⟨a', b'⟩
  cases i <;> rcases d with ⟨_, e⟩ <;> cases a <;> cases a' <;> cases b <;> cases b' <;>
    first | rfl | exact Bool.noConfusion e

/-- **Every exact potential is `huntPot` up to a constant.** Three deviation equations (stag-hare to
hare-hare, hare-hare to hare-stag, hare-stag to stag-stag) fix every value from the value at
stag-hare. -/
theorem every_exact_is_huntPot (Φ : Bool × Bool → Nat) (ex : ExactPotential dev utility Φ) :
    ∀ p, Φ p = huntPot p + Φ (true, false) :=
  have e1 : 2 + Φ (true, false) = 0 + Φ (false, false) :=
    ex true (true, false) (false, false) ⟨rfl, rfl⟩
  have e2 : 0 + Φ (false, false) = 2 + Φ (false, true) :=
    ex false (false, false) (false, true) ⟨rfl, rfl⟩
  have e3 : 3 + Φ (false, true) = 2 + Φ (true, true) :=
    ex true (false, true) (true, true) ⟨rfl, rfl⟩
  have hff : Φ (false, false) = 2 + Φ (true, false) := (Nat.zero_add _).symm.trans e1.symm
  have same : Φ (true, false) = Φ (false, true) :=
    Naturals.add_left_cancel (k := 2) (e1.trans e2)
  have htt : Φ (true, true) = 1 + Φ (true, false) :=
    (Naturals.add_left_cancel (k := 2) (e3.symm.trans (Nat.add_assoc 2 1 _))).trans
      (congrArg (1 + ·) same.symm)
  fun p => match p with
  | (true, false) => (Nat.zero_add _).symm
  | (false, false) => hff
  | (false, true) => same.symm.trans (Nat.zero_add _).symm
  | (true, true) => htt

/-- **Hare-hare is the strict maximum of every exact potential**, one above stag-stag
(`every_exact_is_huntPot`). So the selection reading that log-linear learning and stochastic
stability pick a maximiser of the potential (Blume, Young; credited, not checked) picks hare-hare,
which each ranks below stag-stag (`hare_ranked_lower`). -/
theorem every_exact_tops_hare (Φ : Bool × Bool → Nat) (ex : ExactPotential dev utility Φ) :
    (∀ p, p ≠ (false, false) → Φ p < Φ (false, false)) ∧ Φ (false, false) = Φ (true, true) + 1 :=
  have is := every_exact_is_huntPot Φ ex
  have below : ∀ a, a < 2 → a + Φ (true, false) < Φ (false, false) := fun a lt =>
    Eq.subst (motive := fun z => a + Φ (true, false) < z) (is (false, false)).symm
      (Nat.add_lt_add_right lt _)
  ⟨fun p ne => match p, ne with
    | (false, false), ne => absurd rfl ne
    | (true, true), _ => Eq.subst (motive := fun z => z < Φ (false, false)) (is (true, true)).symm
        (below 1 (by decide))
    | (true, false), _ => Eq.subst (motive := fun z => z < Φ (false, false)) (is (true, false)).symm
        (below 0 (by decide))
    | (false, true), _ => Eq.subst (motive := fun z => z < Φ (false, false)) (is (false, true)).symm
        (below 0 (by decide)),
   (is (false, false)).trans ((Nat.succ_add 1 _).trans (congrArg (· + 1) (is (true, true)).symm))⟩

/-- **Exactness is needed**: `stagPot` is a generalized ordinal potential and ranks stag-stag on top. -/
theorem ordinal_ranks_stag : GenOrdinalPotential dev (byUtility utility) stagPot ∧
    stagPot (false, false) < stagPot (true, true) :=
  ⟨by
    intro p q ⟨i, d, up⟩
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    cases i <;> rcases d with ⟨_, e⟩ <;> cases a <;> cases a' <;> cases b <;> cases b' <;>
      first | exact Bool.noConfusion e | exact absurd up (by decide) | decide,
   by decide⟩

/-- Each ranks hare-hare, the strict maximum of every exact potential, below stag-stag. -/
theorem hare_ranked_lower : hunt false false < hunt true true := by decide

end StagHunt

/-! Matching pennies: the first wins on a match, the second on a mismatch. -/
namespace MatchingPennies

def matcher : Bool → Bool → Nat := fun x y => cond (x == y) 1 0

def mismatcher : Bool → Bool → Nat := fun x y => cond (x == y) 0 1

abbrev dev := twoDev (fun (_ : Bool) => true) (fun _ => true)

abbrev utility := twoUtility matcher mismatcher

/-- The loser moves. -/
def chase : Bool × Bool → Bool × Bool
  | (true, true) => (true, false)
  | (true, false) => (false, false)
  | (false, false) => (false, true)
  | (false, true) => (true, true)

theorem chase_improves : ∀ p, Improves dev (byUtility utility) p (chase p)
  | (true, true) => ⟨false, ⟨rfl, rfl⟩, by decide⟩
  | (true, false) => ⟨true, ⟨rfl, rfl⟩, by decide⟩
  | (false, false) => ⟨false, ⟨rfl, rfl⟩, by decide⟩
  | (false, true) => ⟨true, ⟨rfl, rfl⟩, by decide⟩

theorem chase_moves : ∀ p, chase p ≠ p
  | (true, true) => fun h => Bool.noConfusion (congrArg Prod.snd h)
  | (true, false) => fun h => Bool.noConfusion (congrArg Prod.fst h)
  | (false, false) => fun h => Bool.noConfusion (congrArg Prod.snd h)
  | (false, true) => fun h => Bool.noConfusion (congrArg Prod.fst h)

theorem all_mem : ∀ p : Bool × Bool, p ∈ [(true, true), (true, false), (false, false), (false, true)]
  | (true, true) => .head _
  | (true, false) => .tail _ (.head _)
  | (false, false) => .tail _ (.tail _ (.head _))
  | (false, true) => .tail _ (.tail _ (.tail _ (.head _)))

theorem cycle : ImprovementCycle dev (byUtility utility) :=
  ⟨Law.orbit chase (true, true), 4, by decide, rfl, fun _ _ => chase_improves _⟩

/-- **No pure equilibrium**, as an `Equilibrium` and as `EndogenousOrder.PureNash` at every profile.
`OpenGames.pennies_no_pureNash` (`Becoming.OpenGamesOneShot`) is the case of the second conjunct at
the components of `OpenGames.Pennies.utility`, which equal `matcher` and `mismatcher` on `Bool`. -/
theorem no_equilibrium : (∀ p, ¬ Equilibrium dev (byUtility utility) p) ∧
    ∀ x y, ¬ EndogenousOrder.PureNash matcher mismatcher (fun _ => true) (fun _ => true) x y :=
  have noEq : ∀ p, ¬ Equilibrium dev (byUtility utility) p := fun p eq =>
    match chase_improves p with
    | ⟨i, d, up⟩ => eq i _ d up
  ⟨noEq, fun x y nash => noEq (x, y) ((two_equilibrium_iff_pureNash (menu₁ := fun _ => true)
    (menu₂ := fun _ => true) (rank₁ := matcher) (rank₂ := mismatcher) rfl rfl).mpr nash)⟩

/-- **`chase` is a better-response rule that never rests and comes back after four steps.** -/
theorem never_rests : BetterResponse dev (byUtility utility) chase ∧
    (∀ p n, chase (Law.orbit chase p n) ≠ Law.orbit chase p n) ∧
      Law.Returns chase (false, false) :=
  ⟨⟨fun p => .inr (chase_improves p), fun p _ _ => chase_moves p⟩, fun _ _ => chase_moves _,
   Law.returns_iff.mpr ⟨4, by decide, rfl⟩⟩

/-- **No potential**: `chase`'s course changes at every step among the four profiles, so no quantity
marks it (`no_potential_of_recurring`, through `Becoming.not_marks`). The same follows from `cycle`
by `no_potential_of_cycle`; the route through `not_marks` is taken to show by proof term that the
stock law of marked runs applies to a better-response course. -/
theorem no_potential : ∀ Φ, ¬ GenOrdinalPotential dev (byUtility utility) Φ :=
  no_potential_of_recurring never_rests.1 (p := (true, true)) (fun _ => all_mem _)
    (fun T => ⟨T, Nat.le_refl T, chase_moves _⟩)

/-- **Indifference.** Against the half-half weights `(k, k)` every mix of the first earns its total
times `k`, and every mix of the second earns `k` times its total. `mismatcher` is indexed (first's
act, second's act), so `mixUtility mismatcher w v` is the second's earning. -/
theorem indifferent (k : Nat) : (∀ w : Nat × Nat, mixUtility matcher w (k, k) = (w.1 + w.2) * k) ∧
    ∀ v : Nat × Nat, mixUtility mismatcher (k, k) v = k * (v.1 + v.2) :=
  ⟨fun w => (show w.1 * (k * 1 + k * 0) + w.2 * (k * 0 + k * 1) = (w.1 + w.2) * k by
      rw [Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.zero_add, add_mul_split]),
   fun v => (show k * (v.1 * 0 + v.2 * 1) + k * (v.1 * 1 + v.2 * 0) = k * (v.1 + v.2) by
      rw [Nat.mul_zero v.1, Nat.mul_zero v.2, Nat.mul_one v.1, Nat.mul_one v.2, Nat.zero_add,
        Nat.add_zero, ← Nat.mul_add, Nat.add_comm v.2 v.1])⟩

/-- **The half-half mix is an equilibrium of the mixed extension on the weights of each even total**,
as `EndogenousOrder.PureNash` of the earnings: a case of `mixed_nash_of_indifferent`, since against
`(k, k)` each chooser's two acts earn alike. -/
theorem half_mix (k : Nat) : EndogenousOrder.PureNash (mixUtility matcher) (mixUtility mismatcher)
    (ofTotal (2 * k)) (ofTotal (2 * k)) (k, k) (k, k) :=
  Eq.subst (motive := fun n => EndogenousOrder.PureNash (mixUtility matcher) (mixUtility mismatcher)
      (ofTotal n) (ofTotal n) (k, k) (k, k)) (Naturals.two_mul k).symm
    (mixed_nash_of_indifferent matcher mismatcher (w := (k, k)) (v := (k, k))
      (Nat.add_comm _ _) (Nat.add_comm _ _))

/-- **Matching pennies has a fully mixed equilibrium and no pure one**: positive weights that are a
`PureNash` of the mixed earnings on the weights of their totals, the second case of
`two_by_two_equilibrium`, the first being excluded by `no_equilibrium`; and no pure profile is a
`PureNash` (`no_equilibrium.2`). -/
theorem only_mixed : (∃ w v : Nat × Nat, 0 < w.1 ∧ 0 < w.2 ∧ 0 < v.1 ∧ 0 < v.2 ∧
    EndogenousOrder.PureNash (mixUtility matcher) (mixUtility mismatcher) (ofTotal (w.1 + w.2))
      (ofTotal (v.1 + v.2)) w v) ∧
    ∀ x y, ¬ EndogenousOrder.PureNash matcher mismatcher (fun _ => true) (fun _ => true) x y :=
  ⟨(two_by_two_equilibrium matcher mismatcher).resolve_left fun ⟨x, y, nash⟩ =>
    no_equilibrium.2 x y nash, no_equilibrium.2⟩

end MatchingPennies

/-! Pure coordination: each gets one on a match. -/
namespace Coordination

def coord : Bool → Bool → Nat := fun x y => cond (x == y) 1 0

abbrev dev := twoDev (fun (_ : Bool) => true) (fun _ => true)

abbrev utility := twoUtility coord coord

/-- The match indicator. -/
def matchPot : Bool × Bool → Nat := fun p => coord p.1 p.2

/-- Simultaneous best response: each plays what the other played. -/
def sim : Bool × Bool → Bool × Bool := fun p => (p.2, p.1)

theorem sim_orbit : ∀ n, Law.orbit sim (true, false) n = (true, false) ∨
    Law.orbit sim (true, false) n = (false, true)
  | 0 => .inl rfl
  | n + 1 => match sim_orbit n with
    | .inl h => .inr (congrArg sim h)
    | .inr h => .inl (congrArg sim h)

/-- **The one-mover premise is needed.** The coordination game has an exact potential (the match
indicator), yet simultaneous revision, which is not a better-response rule since both move at once,
goes from a mismatch to the other mismatch and back, never at an equilibrium. -/
theorem simultaneous_cycles : ExactPotential dev utility matchPot ∧ ¬ BetterResponse dev (byUtility utility) sim ∧
    (∀ n, ¬ Equilibrium dev (byUtility utility) (Law.orbit sim (true, false) n)) ∧
      Law.Returns sim (true, false) :=
  ⟨by
    intro i p q d
    rcases p with ⟨a, b⟩
    rcases q with ⟨a', b'⟩
    cases i <;> rcases d with ⟨_, e⟩ <;> cases a <;> cases a' <;> cases b <;> cases b' <;>
      first | rfl | exact Bool.noConfusion e,
   fun br => match br.1 (true, false) with
    | .inl same => Bool.noConfusion (congrArg Prod.fst same)
    | .inr ⟨true, ⟨_, e⟩, _⟩ => Bool.noConfusion e
    | .inr ⟨false, ⟨_, e⟩, _⟩ => Bool.noConfusion e,
   fun n eq => match sim_orbit n with
    | .inl h => Eq.subst (motive := Equilibrium dev (byUtility utility)) h eq true (false, false) ⟨rfl, rfl⟩
        (by decide)
    | .inr h => Eq.subst (motive := Equilibrium dev (byUtility utility)) h eq true (true, true) ⟨rfl, rfl⟩
        (by decide),
   Law.returns_iff.mpr ⟨2, by decide, rfl⟩⟩

end Coordination

/-! Hawk-dove: hawk (`true`) against hawk gets 0, against dove 3; dove against hawk 1, against dove
2. -/
namespace HawkDove

def hd : Bool → Bool → Nat
  | true, true => 0
  | true, false => 3
  | false, true => 1
  | false, false => 2

/-- **A symmetric profile needs the mix.** Neither pure symmetric profile is a mutual best response,
hawk-dove is one (pure and asymmetric, as `symmetric_two_act_pure` gives), the half-half weights of
total 2 are a symmetric one of the mixed extension, and all-hawk weights are not. -/
theorem mixed_only : ¬ Weighting.MutualBest hd (fun _ => true) true true ∧
    ¬ Weighting.MutualBest hd (fun _ => true) false false ∧
    Weighting.MutualBest hd (fun _ => true) true false ∧
    Weighting.MutualBest (mixUtility hd) (ofTotal 2) (1, 1) (1, 1) ∧
    ¬ Weighting.MutualBest (mixUtility hd) (ofTotal 2) (2, 0) (2, 0) :=
  ⟨fun mb => absurd (mb.2.2.1 false rfl) (by decide),
   fun mb => absurd (mb.2.2.1 true rfl) (by decide),
   ⟨rfl, rfl, fun x' _ => best_against (by decide) x', fun y' _ => best_against (by decide) y'⟩,
   mutualBest_of_indifferent hd rfl rfl,
   fun mb => absurd (mb.2.2.1 (0, 2) rfl) (by decide)⟩

end HawkDove

/-! Rock-paper-scissors: a win is worth 2, a tie 1, a loss 0. -/
namespace RPS

inductive Hand where
  | rock
  | paper
  | scissors

open Hand

def rps : Hand → Hand → Nat
  | rock, rock => 1
  | rock, paper => 0
  | rock, scissors => 2
  | paper, rock => 2
  | paper, paper => 1
  | paper, scissors => 0
  | scissors, rock => 0
  | scissors, paper => 2
  | scissors, scissors => 1

/-- What the weights `w = (rock, paper, scissors)` earn against `v`. -/
def mixUtility₃ (pays : Hand → Hand → Nat) : Nat × Nat × Nat → Nat × Nat × Nat → Nat :=
  fun w v =>
    w.1 * (v.1 * pays rock rock + v.2.1 * pays rock paper + v.2.2 * pays rock scissors) +
    w.2.1 * (v.1 * pays paper rock + v.2.1 * pays paper paper + v.2.2 * pays paper scissors) +
    w.2.2 * (v.1 * pays scissors rock + v.2.1 * pays scissors paper + v.2.2 * pays scissors scissors)

/-- The weights of total `n`. -/
def ofTotal₃ (n : Nat) : Nat × Nat × Nat → Bool := fun w => Nat.beq (w.1 + w.2.1 + w.2.2) n

/-- **With three acts a pure mutual best response can fail**: rock-paper-scissors has none. -/
theorem no_pure : ∀ x y, ¬ Weighting.MutualBest rps (fun _ => true) x y
  | rock, rock, mb => absurd (mb.2.2.1 paper rfl) (by decide)
  | rock, paper, mb => absurd (mb.2.2.1 scissors rfl) (by decide)
  | rock, scissors, mb => absurd (mb.2.2.2 paper rfl) (by decide)
  | paper, rock, mb => absurd (mb.2.2.2 scissors rfl) (by decide)
  | paper, paper, mb => absurd (mb.2.2.1 scissors rfl) (by decide)
  | paper, scissors, mb => absurd (mb.2.2.1 rock rfl) (by decide)
  | scissors, rock, mb => absurd (mb.2.2.1 paper rfl) (by decide)
  | scissors, paper, mb => absurd (mb.2.2.2 rock rfl) (by decide)
  | scissors, scissors, mb => absurd (mb.2.2.1 rock rfl) (by decide)

/-- **The uniform mix is a symmetric mutual best response of the mixed extension** on the weights of
total 3: against it every act earns 3. -/
theorem uniform_mix : Weighting.MutualBest (mixUtility₃ rps) (ofTotal₃ 3) (1, 1, 1) (1, 1, 1) :=
  have top : ∀ w, ofTotal₃ 3 w = true → mixUtility₃ rps w (1, 1, 1) ≤ mixUtility₃ rps (1, 1, 1) (1, 1, 1) :=
    fun w m => Nat.le_of_eq (calc
      mixUtility₃ rps w (1, 1, 1) = w.1 * 3 + w.2.1 * 3 + w.2.2 * 3 := rfl
      _ = (w.1 + w.2.1 + w.2.2) * 3 := by rw [add_mul_split, add_mul_split]
      _ = 3 * 3 := congrArg (· * 3) (Nat.eq_of_beq_eq_true m)
      _ = mixUtility₃ rps (1, 1, 1) (1, 1, 1) := rfl)
  ⟨rfl, rfl, top, top⟩

end RPS

/-! ## One dimension of Sperner -/

/-- **The parity telescope, by a double count.** Along the points `0, …, n` labelled by `ℓ`, the
parity of the edges `k — k + 1` whose ends are labelled differently is the parity of the labels at
the two ends. Each edge's parity is read as the parity of its two ends over the points
(`Gluing.Cycle.value_pair`); the order of the two counts is swapped (`oddOver_swap`); each point's
count over the edges is `Gluing.Cycle.telescope`; and the ends are read back by `value_pair`. So
Gluing's telescope, for the label `Nat.beq c`, is the case that carries the general one. -/
theorem parity_telescope (ℓ : Nat → Bool) (n : Nat) :
    oddOver (Gluing.Cycle.down n) (fun k => addParity (ℓ k) (ℓ (k + 1))) = addParity (ℓ 0) (ℓ n) :=
  have edges : oddOver (Gluing.Cycle.down n) (fun k => addParity (ℓ k) (ℓ (k + 1))) =
      oddOver (Gluing.Cycle.down n) (fun k => oddOver (Gluing.Cycle.down (n + 1))
        (fun c => addParity (Nat.beq c k) (Nat.beq c (k + 1)) && ℓ c)) :=
    oddOver_congr fun _ mem => (Gluing.Cycle.value_pair n ℓ
      (Nat.lt_succ_of_lt (Gluing.Cycle.lt_of_mem_down mem))
      (Nat.succ_lt_succ (Gluing.Cycle.lt_of_mem_down mem))).symm
  have points : ∀ c, oddOver (Gluing.Cycle.down n)
      (fun k => addParity (Nat.beq c k) (Nat.beq c (k + 1)) && ℓ c) =
        (addParity (Nat.beq c 0) (Nat.beq c n) && ℓ c) := fun c =>
    (oddOver_and (fun k => addParity (Nat.beq c k) (Nat.beq c (k + 1))) (ℓ c)
      (Gluing.Cycle.down n)).trans (congrArg (· && ℓ c) (Gluing.Cycle.telescope c n))
  edges.trans ((oddOver_swap (fun k c => addParity (Nat.beq c k) (Nat.beq c (k + 1)) && ℓ c)
      (Gluing.Cycle.down (n + 1)) (Gluing.Cycle.down n)).trans
    ((oddOver_congr fun c _ => points c).trans
      (Gluing.Cycle.value_pair n ℓ (Nat.zero_lt_succ n) (Nat.lt_succ_self n))))

/-- **Sperner's lemma in one dimension.** With the ends of `0, …, n` labelled differently
(`ℓ 0 = false`, `ℓ n = true`), the number of edges whose ends are labelled differently is odd. -/
theorem sperner_one (ℓ : Nat → Bool) (n : Nat) (start : ℓ 0 = false) (finish : ℓ n = true) :
    oddOver (Gluing.Cycle.down n) (fun k => addParity (ℓ k) (ℓ (k + 1))) = true :=
  (parity_telescope ℓ n).trans (congr (congrArg addParity start) finish)

end Becoming.Equilibria
