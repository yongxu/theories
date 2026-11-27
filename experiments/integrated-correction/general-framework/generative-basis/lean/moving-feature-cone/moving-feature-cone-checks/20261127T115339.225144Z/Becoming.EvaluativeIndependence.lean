import Becoming.Prelude

/-!
# Universal Evaluative Independence, Coupled Value Dynamics, and the Six-Rung Scope Ladder (`Becoming.EvaluativeIndependence`)

AI-written (27 November 2026). Pure `Init` + `Becoming.Prelude` foundation (`L1`, `0` axioms,
`0` `sorry`, `0` market words) unifying all free-parameter `not_entails` firewalls and extending
the theory across the four previously uncovered regimes:

1. **Universal Parameter Independence (`Independent`):**
   - `Independent law` (`∀ d v v', law d v → law d v'`): one polymorphic theorem family over
     arbitrary dynamical type `D : Type u`, arbitrary evaluative parameter type `V : Type v`
     (significance predicates, course orders, utility weightings, risk rules, or context maps),
     and arbitrary target `Target : V → Prop`.
   - Proves `Independent.admits_rival`, `Independent.not_entails`, `Independent.cannot_entail`,
     the sharp characterization `Independent.entails_iff_universal`, and help-irrelevance /
     conservativity (`Independent.implies_target`, `Independent.not_strictly_weaker`,
     `Independent.iff_of_weaker`) — subsuming both `Becoming.ReadsOnlyDynamics` and
     `Becoming.ReadsNoOrder`.
   - Constructive rival-exclusion and double-negation equivalence (`RivalPredicate`,
     `rivalPredicate_iff_lacks`, `excludes_rivals_universal_iff`,
     `all_iff_not_rivalPredicate_of_decidable`, `not_rivalPredicate_implies_all_iff_dne`).

2. **Four Graded, Mixed, Stochastic, and Contextual Non-Entailment Regimes:**
   - **Graded & Myopic Weightings (`PositiveWeight`, `HorizonDominated`):** even strictly positive
     weight everywhere (`∀ p t f, 0 < w p t f`) still admits arbitrarily severe myopic horizon
     dominance (`positive_everywhere_yet_myopic_witness`, `nonMyopic_not_entails`).
   - **Mixed-Course Aggregation (`TwoPartyProfile`, `StrictParetoMonotone`):** even when every
     order satisfies strict Pareto/widening monotonicity over every party, utilitarian sum and
     Rawlsian leximin strictly reverse on mixed courses (`mixed_aggregation_reversal_witness`,
     `aggregation_rule_not_entails`).
   - **Stochastic Risk Attitude (`TwoOutcomeLottery`):** expected continuation vs. worst-case
     ruin floor strictly reverse (`stochastic_risk_attitude_reversal`, `risk_attitude_not_entails`).
   - **Incompatible Contexts (`TriangleContext`):** cyclic pairwise anti-correlation across three
     contexts forbids any global context-free sharp assignment
     (`triangle_no_global_classical_assignment`) while each context admits valid local valuations
     (`triangle_each_context_consistent`), and context-indexed rules remain non-entailed
     (`context_indexed_not_entails`).

3. **Endogenous / Coupled Value Dynamics (`CoupledValueSystem` — NOT free parameters):**
   - Models an internal evaluative state `v_t` that steers actions (`act s v`) and updates from
     observations (`update v (obs s)`).
   - **Observational/Coupling Invariance (`coupled_orbit_invariant_beyond_obs`):** any endogenous
     value updater reading only an observation `obs` produces identical `(obs, v_t, act_t)` orbits
     across worlds that diverge beyond `obs` (`endogenous_downstream_split_witness`).
   - **Selection Against Unreturned Care Outlay & Constructive Converse:** with positive
     `careOutlay` and zero `mediatedReturn`, wide scope suffers strictly lower yield than narrow
     scope (`unreturned_outlay_selected_out`); when mediated return exceeds outlay, selection flips
     in favor of wide scope (`mediated_return_stabilizes_wide`).
   - **Endogenous Revision Lock (`endogenous_revision_lock`):** any narrow-value region closed
     under reachable observational updates traps the coupled orbit forever.

4. **The Six-Rung Constructive Scope Ladder (`ScopeLadder`):**
   - Replaces the binary cliff ("zero ethics" vs. "full `Unrestricted`") with six explicit scope
     rungs: `rungEmpty` (0) < `rungSelf` (1) < `rungSustaining` (2) < `rungHorizon` (3) /
     `rungAffectedVeto` (4) < `rungUnrestricted` (5).
   - Proves the inclusion lattice, strict separation witnesses between every pair of rungs (and
     exact incomparability between fixed-horizon `rungHorizon` and causal-reach `rungAffectedVeto`),
     and the constructive sweet spot (`affectedVeto_strictly_weaker_yet_blocks_one_way_harm`):
     `rungAffectedVeto` is strictly weaker than `rungUnrestricted` yet blocks every one-way harm
     at arbitrarily late steps.
-/

namespace Becoming

namespace EvaluativeIndependence

universe u v w

/-! ## Section 1: Universal Parameter Independence (`Independent`) -/

section ParameterIndependence

/-- A dynamical/structural law `law : D → V → Prop` is independent of an evaluative parameter
    `v : V` when its truth at `d : D` does not vary with `v`. -/
def Independent {D : Type u} {V : Type v} (law : D → V → Prop) : Prop :=
  ∀ d v v', law d v → law d v'

/-- Any predicate over `D` alone is trivially independent of any evaluative parameter `V`. -/
theorem independent_of_dynamics {D : Type u} {V : Type v} (law : D → Prop) :
    Independent (fun d (_ : V) => law d) :=
  fun _ _ _ holds => holds

/-- Any parameter-independent law holding at `d` admits every rival parameter `v₀` violating `Target`. -/
theorem Independent.admits_rival {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : V → Prop} {d : D} {v : V}
    (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    law d v₀ ∧ ¬ Target v₀ :=
  ⟨ind d v v₀ holds, fails⟩

/-- Universal `not_entails`: if `law` is independent of `V` and there exists a rival `v₀` violating
    `Target`, then any `law` entailing `Target` holds of no `d : D` at any `v : V`. -/
theorem Independent.not_entails {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : V → Prop}
    (entails : ∀ d v, law d v → Target v)
    {v₀ : V} (fails : ¬ Target v₀) {d : D} {v : V} :
    ¬ law d v :=
  fun holds => fails (entails d v₀ (ind d v v₀ holds))

/-- Refutation form: no satisfiable parameter-independent law entails `Target` whenever a counter-parameter
    `v₀` exists. -/
theorem Independent.cannot_entail {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun entails => ind.not_entails entails fails holds

/-- Sharpness biconditional: when `law` is independent of `V` and satisfied by `(d, v)`, `law`
    entails `Target` across all `(d', v')` iff `Target` already holds universally for every `v'`. -/
theorem Independent.entails_iff_universal {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v' :=
  ⟨fun entails v' => entails d v' (ind d v v' holds),
   fun univ _ v' _ => univ v'⟩

/-- Help-irrelevance (generalizing `RoutesToC`): beside a `V`-independent helper holding at `d`,
    any premise `premise : V → Prop` that entails `Target` together with `help d` already implies
    `Target` by itself. -/
theorem Independent.implies_target {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : Independent help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) {v : V} (given : premise v) :
    Target v :=
  entails v given (ind d v₀ v holds)

/-- No premise met by some `v` violating `Target` can entail `Target` even with `V`-independent help. -/
theorem Independent.not_strictly_weaker {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : Independent help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) :
    ¬ ∃ v, premise v ∧ ¬ Target v :=
  fun ⟨_, given, fails⟩ => fails (ind.implies_target entails holds given)

/-- Any premise implied by `Target` that entails `Target` beside `V`-independent help is equivalent
    to `Target`. -/
theorem Independent.iff_of_weaker {D : Type u} {V : Type v} {help : D → V → Prop}
    (ind : Independent help) {Target premise : V → Prop} {d : D}
    (entails : ∀ v, premise v → help d v → Target v)
    {v₀ : V} (holds : help d v₀) (weaker : ∀ v, Target v → premise v) (v : V) :
    premise v ↔ Target v :=
  ⟨ind.implies_target entails holds, weaker v⟩

end ParameterIndependence

section RivalCharacterization

/-- A predicate `P : I → Prop` is a rival of universal coverage when it coincides with a region
    `R` leaving at least one index `i` outside. -/
def RivalPredicate {I : Type u} (P : I → Prop) : Prop :=
  ∃ R : I → Prop, (∀ i, P i ↔ R i) ∧ ∃ i, ¬ R i

theorem rivalPredicate_iff_lacks {I : Type u} {P : I → Prop} :
    RivalPredicate P ↔ ∃ i, ¬ P i :=
  ⟨fun ⟨_, eqv, i, out⟩ => ⟨i, fun h => out ((eqv i).mp h)⟩,
   fun ⟨i, lacks⟩ => ⟨P, fun _ => Iff.rfl, i, lacks⟩⟩

theorem not_rivalPredicate_iff {I : Type u} {P : I → Prop} :
    ¬ RivalPredicate P ↔ ∀ i, ¬ ¬ P i :=
  ⟨fun none i lacks => none (rivalPredicate_iff_lacks.mpr ⟨i, lacks⟩),
   fun never rival => match rivalPredicate_iff_lacks.mp rival with
     | ⟨i, lacks⟩ => never i lacks⟩

theorem excludes_rivals_universal_iff {I : Type u} (Q : (I → Prop) → Prop) :
    (∀ P, Q P → ¬ RivalPredicate P) ↔ ∀ P, Q P → ∀ i, ¬ ¬ P i :=
  ⟨fun h P hQ => not_rivalPredicate_iff.mp (h P hQ),
   fun h P hQ => not_rivalPredicate_iff.mpr (h P hQ)⟩

theorem all_iff_not_rivalPredicate_of_decidable {I : Type u} {P : I → Prop}
    (dec : ∀ i, P i ∨ ¬ P i) :
    (∀ i, P i) ↔ ¬ RivalPredicate P :=
  ⟨fun all rival => match rivalPredicate_iff_lacks.mp rival with
      | ⟨i, lacks⟩ => lacks (all i),
   fun none i => match dec i with
      | .inl h => h
      | .inr lacks => absurd lacks (not_rivalPredicate_iff.mp none i)⟩

theorem not_rivalPredicate_implies_all_iff_dne {I : Type u} (i₀ : I) :
    (∀ P : I → Prop, ¬ RivalPredicate P → ∀ i, P i) ↔ ∀ q : Prop, ¬ ¬ q → q :=
  ⟨fun closes q nnq => closes (fun _ => q) (not_rivalPredicate_iff.mpr fun _ => nnq) i₀,
   fun dne _ none i => dne _ (not_rivalPredicate_iff.mp none i)⟩

end RivalCharacterization

/-! ## Section 2: Graded/Myopic, Mixed-Tradeoff, Stochastic-Risk & Context Independence -/

section GradedAndMyopic

/-- Every `(p, t, f)` carries strictly positive natural-number weight. -/
def PositiveWeight {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat) : Prop :=
  ∀ p t f, 0 < w p t f

/-- A weighting is horizon-dominated beyond `T` by factor `K` when step `0` outweighs `K` units
    at every step after `T`. -/
def HorizonDominated {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat) (T K : Nat) : Prop :=
  ∀ p f t, T < t → K * w p t f < w p 0 f

/-- Non-myopic dominance: no factor `K` lets step `0` outweigh all future steps past `T`. -/
def NonMyopic {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat) (T K : Nat) : Prop :=
  ¬ HorizonDominated w T K

/-- Concrete myopic weighting: weight `100` at `t = 0` and weight `1` at every `t ≥ 1`. -/
def myopicPositiveWeight {Pos : Type u} {F : Type v} : Pos → Nat → F → Nat
  | _, 0, _ => 100
  | _, _ + 1, _ => 1

/-- Even strictly positive weights at every `(p, t, f)` fail to prevent severe myopic discounting:
    `myopicPositiveWeight` is positive everywhere yet step `0` dominates `99` units at every `t > 0`. -/
theorem positive_everywhere_yet_myopic_witness {Pos : Type u} {F : Type v} :
    PositiveWeight (myopicPositiveWeight (Pos := Pos) (F := F)) ∧
      HorizonDominated (myopicPositiveWeight (Pos := Pos) (F := F)) 0 99 ∧
      ¬ NonMyopic (myopicPositiveWeight (Pos := Pos) (F := F)) 0 99 := by
  have hpos : PositiveWeight (myopicPositiveWeight (Pos := Pos) (F := F)) := by
    intro p t f
    cases t with
    | zero => exact Nat.succ_pos 99
    | succ _ => exact Nat.succ_pos 0
  have hdom : HorizonDominated (myopicPositiveWeight (Pos := Pos) (F := F)) 0 99 := by
    intro p f t ht
    cases t with
    | zero => exact absurd ht (Nat.lt_irrefl 0)
    | succ _ => exact Nat.lt_succ_self 99
  exact ⟨hpos, hdom, fun h => h hdom⟩

/-- No satisfiable dynamics-only law entails `NonMyopic` even when restricted to everywhere-positive
    weightings. -/
theorem nonMyopic_not_entails {D : Type w} {Pos : Type u} {F : Type v}
    {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (w : Pos → Nat → F → Nat),
        law d' → PositiveWeight w → NonMyopic w 0 99) := by
  have ind : Independent (D := D) (V := Pos → Nat → F → Nat)
      (fun d' _ => law d') := independent_of_dynamics law
  have targetFails :
      ¬ (PositiveWeight (myopicPositiveWeight (Pos := Pos) (F := F)) →
          NonMyopic (myopicPositiveWeight (Pos := Pos) (F := F)) 0 99) :=
    fun imp => positive_everywhere_yet_myopic_witness.2.2
      (imp positive_everywhere_yet_myopic_witness.1)
  intro entails
  exact ind.cannot_entail
    (Target := fun w => PositiveWeight w → NonMyopic w 0 99)
    (v := myopicPositiveWeight (Pos := Pos) (F := F))
    holds targetFails (fun d' w h => entails d' w h)

end GradedAndMyopic

section MixedAggregation

/-- Outcome profile for two distinct parties/formations. -/
structure TwoPartyProfile where
  first : Nat
  second : Nat

/-- Two profiles are genuinely mixed when each strictly exceeds the other on one party. -/
def MixedCourses (a b : TwoPartyProfile) : Prop :=
  (b.first < a.first ∧ a.second < b.second) ∨ (a.first < b.first ∧ b.second < a.second)

/-- Strict Pareto / widening monotonicity over both parties. -/
def StrictParetoMonotone (ord : TwoPartyProfile → TwoPartyProfile → Prop) : Prop :=
  ∀ a b, (b.first ≤ a.first ∧ b.second ≤ a.second ∧ (b.first < a.first ∨ b.second < a.second)) →
    ord a b

/-- Utilitarian sum order (`first + second`). -/
def UtilitarianBetter (a b : TwoPartyProfile) : Prop :=
  b.first + b.second < a.first + a.second

/-- Minimum component of a two-party profile. -/
def profileMin (a : TwoPartyProfile) : Nat :=
  if a.first ≤ a.second then a.first else a.second

/-- Maximum component of a two-party profile. -/
def profileMax (a : TwoPartyProfile) : Nat :=
  if a.first ≤ a.second then a.second else a.first

/-- Rawlsian leximin order: higher minimum, or tied minimum and higher maximum. -/
def LeximinBetter (a b : TwoPartyProfile) : Prop :=
  profileMin b < profileMin a ∨ (profileMin b = profileMin a ∧ profileMax b < profileMax a)

/-- Affected-party survival / veto-free predicate (`0 < first ∧ 0 < second`). -/
def VetoFree (a : TwoPartyProfile) : Prop :=
  0 < a.first ∧ 0 < a.second

/-- Concrete mixed profiles: `courseA = (4, 0)` (higher sum, destroys party 2) vs.
    `courseB = (2, 1)` (lower sum, keeps both parties above 0). -/
def courseA : TwoPartyProfile := ⟨4, 0⟩
def courseB : TwoPartyProfile := ⟨2, 1⟩

theorem profileMin_le_left (a : TwoPartyProfile) : profileMin a ≤ a.first :=
  match Nat.decLe a.first a.second with
  | isTrue le => Nat.le_of_eq (if_pos le)
  | isFalse notLe =>
    Nat.le_trans (Nat.le_of_eq (if_neg notLe)) (Nat.le_of_lt (Nat.gt_of_not_le notLe))

theorem profileMin_le_right (a : TwoPartyProfile) : profileMin a ≤ a.second :=
  match Nat.decLe a.first a.second with
  | isTrue le => Nat.le_trans (Nat.le_of_eq (if_pos le)) le
  | isFalse notLe => Nat.le_of_eq (if_neg notLe)

theorem le_profileMin {m : Nat} {a : TwoPartyProfile}
    (h1 : m ≤ a.first) (h2 : m ≤ a.second) : m ≤ profileMin a :=
  match Nat.decLe a.first a.second with
  | isTrue le => Nat.le_trans h1 (Nat.le_of_eq (if_pos le).symm)
  | isFalse notLe => Nat.le_trans h2 (Nat.le_of_eq (if_neg notLe).symm)

theorem profileMin_add_profileMax (a : TwoPartyProfile) :
    profileMin a + profileMax a = a.first + a.second :=
  match Nat.decLe a.first a.second with
  | isTrue le => by
    unfold profileMin profileMax
    rw [if_pos le, if_pos le]
  | isFalse notLe => by
    unfold profileMin profileMax
    rw [if_neg notLe, if_neg notLe, Nat.add_comm]

theorem utilitarianBetter_pareto : StrictParetoMonotone UtilitarianBetter := by
  intro a b ⟨h1, h2, hstrict⟩
  cases hstrict with
  | inl h1lt => exact Nat.add_lt_add_of_lt_of_le h1lt h2
  | inr h2lt => exact Nat.add_lt_add_of_le_of_lt h1 h2lt

theorem leximinBetter_pareto : StrictParetoMonotone LeximinBetter := by
  intro a b ⟨h1, h2, hstrict⟩
  have hminLe : profileMin b ≤ profileMin a :=
    le_profileMin (Nat.le_trans (profileMin_le_left b) h1)
      (Nat.le_trans (profileMin_le_right b) h2)
  have hsumLt : b.first + b.second < a.first + a.second :=
    utilitarianBetter_pareto a b ⟨h1, h2, hstrict⟩
  cases Nat.eq_or_lt_of_le hminLe with
  | inr hlt => exact Or.inl hlt
  | inl heq =>
    refine Or.inr ⟨heq, ?_⟩
    have hpm : profileMin b + profileMax b < profileMin a + profileMax a := by
      rw [profileMin_add_profileMax b, profileMin_add_profileMax a]
      exact hsumLt
    rw [← heq] at hpm
    exact Nat.lt_of_add_lt_add_left hpm

/-- Even when both orders satisfy strict Pareto/widening monotonicity over every party,
    `UtilitarianBetter` and `LeximinBetter` strictly reverse on `MixedCourses courseA courseB`. -/
theorem mixed_aggregation_reversal_witness :
    MixedCourses courseA courseB ∧
      StrictParetoMonotone UtilitarianBetter ∧
      StrictParetoMonotone LeximinBetter ∧
      UtilitarianBetter courseA courseB ∧
      LeximinBetter courseB courseA ∧
      (VetoFree courseB ∧ ¬ VetoFree courseA) := by
  have hmixed : MixedCourses courseA courseB :=
    Or.inl ⟨Nat.lt_succ_of_le (Nat.le_succ 2), Nat.zero_lt_one⟩
  have hutil : UtilitarianBetter courseA courseB :=
    Nat.lt_succ_self 3
  have hlex : LeximinBetter courseB courseA :=
    Or.inl Nat.zero_lt_one
  have hveto : VetoFree courseB ∧ ¬ VetoFree courseA :=
    ⟨⟨Nat.zero_lt_succ 1, Nat.zero_lt_one⟩, fun ⟨_, h0⟩ => Nat.lt_irrefl 0 h0⟩
  exact ⟨hmixed, utilitarianBetter_pareto, leximinBetter_pareto, hutil, hlex, hveto⟩

/-- No satisfiable dynamics-only law together with strict Pareto monotonicity entails a unique
    ranking on mixed courses. -/
theorem aggregation_rule_not_entails {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (ord : TwoPartyProfile → TwoPartyProfile → Prop),
        law d' → StrictParetoMonotone ord → ord courseA courseB) := by
  have ind : Independent (D := D) (V := TwoPartyProfile → TwoPartyProfile → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  have targetFails :
      ¬ (StrictParetoMonotone LeximinBetter → LeximinBetter courseA courseB) := by
    intro imp
    cases imp leximinBetter_pareto with
    | inl hlt =>
      exact Nat.not_succ_le_zero 0
        (Nat.le_trans (le_profileMin (Nat.le_succ 1) (Nat.le_refl 1))
          (Nat.le_trans (Nat.le_of_lt hlt) (profileMin_le_right courseA)))
    | inr heq =>
      exact Nat.not_succ_le_zero 0
        (Nat.le_trans (le_profileMin (Nat.le_succ 1) (Nat.le_refl 1))
          (Nat.le_trans (Nat.le_of_eq heq.1) (profileMin_le_right courseA)))
  intro entails
  exact ind.cannot_entail
    (Target := fun ord => StrictParetoMonotone ord → ord courseA courseB)
    (v := LeximinBetter)
    holds targetFails (fun d' ord h => entails d' ord h)

end MixedAggregation

section StochasticRiskAttitude

/-- Symmetric two-outcome lottery (`1/2` chance of `low`, `1/2` chance of `high`).
    Twice expected continuation is `low + high`; worst-case floor is `low`. -/
structure TwoOutcomeLottery where
  low : Nat
  high : Nat

def ExpectedBetter (a b : TwoOutcomeLottery) : Prop :=
  b.low + b.high < a.low + a.high

def FloorBetter (a b : TwoOutcomeLottery) : Prop :=
  b.low < a.low

/-- Strict statewise stochastic dominance monotonicity. -/
def StochasticDominanceMonotone (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop) : Prop :=
  ∀ a b, (b.low ≤ a.low ∧ b.high ≤ a.high ∧ (b.low < a.low ∨ b.high < a.high)) →
    pref a b

/-- Risk-averse lexi-floor order: higher floor, or tied floor and higher upside. -/
def LexiFloorBetter (a b : TwoOutcomeLottery) : Prop :=
  b.low < a.low ∨ (b.low = a.low ∧ b.high < a.high)

def riskyLottery : TwoOutcomeLottery := ⟨0, 10⟩
def safeLottery : TwoOutcomeLottery := ⟨3, 3⟩

theorem expectedBetter_stochasticMonotone : StochasticDominanceMonotone ExpectedBetter := by
  intro a b ⟨h1, h2, hstrict⟩
  cases hstrict with
  | inl h1lt => exact Nat.add_lt_add_of_lt_of_le h1lt h2
  | inr h2lt => exact Nat.add_lt_add_of_le_of_lt h1 h2lt

theorem lexiFloorBetter_stochasticMonotone : StochasticDominanceMonotone LexiFloorBetter := by
  intro a b ⟨h1, h2, hstrict⟩
  cases Nat.eq_or_lt_of_le h1 with
  | inr hlt => exact Or.inl hlt
  | inl heq =>
    cases hstrict with
    | inl h1lt => exact Or.inl h1lt
    | inr h2lt => exact Or.inr ⟨heq, h2lt⟩

theorem stochastic_risk_attitude_reversal :
    StochasticDominanceMonotone ExpectedBetter ∧
      StochasticDominanceMonotone LexiFloorBetter ∧
      ExpectedBetter riskyLottery safeLottery ∧
      FloorBetter safeLottery riskyLottery ∧
      LexiFloorBetter safeLottery riskyLottery ∧
      ¬ FloorBetter riskyLottery safeLottery ∧
      ¬ ExpectedBetter safeLottery riskyLottery := by
  refine ⟨expectedBetter_stochasticMonotone, lexiFloorBetter_stochasticMonotone,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.le_add_right 6 3)) (Nat.le_refl 10)
  · exact Nat.zero_lt_succ 2
  · exact Or.inl (Nat.zero_lt_succ 2)
  · exact Nat.not_lt_zero 3
  · exact Nat.not_lt_of_ge (Nat.le_add_right 6 4)

theorem risk_attitude_not_entails {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop),
        law d' → StochasticDominanceMonotone pref → pref riskyLottery safeLottery) := by
  have ind : Independent (D := D) (V := TwoOutcomeLottery → TwoOutcomeLottery → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  have fails : ¬ (StochasticDominanceMonotone LexiFloorBetter →
      LexiFloorBetter riskyLottery safeLottery) := by
    intro imp
    cases imp lexiFloorBetter_stochasticMonotone with
    | inl hlt => exact Nat.not_lt_zero _ hlt
    | inr heq => exact Nat.noConfusion heq.1
  intro entails
  exact ind.cannot_entail
    (Target := fun pref => StochasticDominanceMonotone pref → pref riskyLottery safeLottery)
    (v := LexiFloorBetter)
    holds fails (fun d' pref h => entails d' pref h)

end StochasticRiskAttitude

section ContextIndependence

/-- Three variables of the Specker triangle context graph. -/
inductive TriVar where
  | v0
  | v1
  | v2

/-- Three pairwise incompatible boolean contexts (Specker triangle): each context asks two
    adjacent variables `{v0, v1, v2}` to take distinct boolean values. -/
inductive TriangleContext where
  | c01
  | c12
  | c20

/-- Local assignment for the two variables visible in a given context. -/
def LocalContextValid : TriangleContext → (Bool × Bool) → Prop
  | .c01, (x, y) => x ≠ y
  | .c12, (x, y) => x ≠ y
  | .c20, (x, y) => x ≠ y

/-- Every single context has a valid local valuation. -/
theorem triangle_each_context_consistent :
    ∀ c : TriangleContext, ∃ xy : Bool × Bool, LocalContextValid c xy := by
  intro c
  cases c with
  | c01 => exact ⟨(true, false), Bool.noConfusion⟩
  | c12 => exact ⟨(true, false), Bool.noConfusion⟩
  | c20 => exact ⟨(true, false), Bool.noConfusion⟩

/-- No global context-free assignment `g : TriVar → Bool` satisfies all three contexts simultaneously. -/
theorem triangle_no_global_classical_assignment :
    ¬ ∃ g : TriVar → Bool,
      g .v0 ≠ g .v1 ∧ g .v1 ≠ g .v2 ∧ g .v2 ≠ g .v0 :=
  fun ⟨g, h01, h12, h20⟩ =>
    match h0 : g .v0, h1 : g .v1, h2 : g .v2 with
    | true, true, _ => h01 (h0.trans h1.symm)
    | true, false, true => h20 (h2.trans h0.symm)
    | true, false, false => h12 (h1.trans h2.symm)
    | false, false, _ => h01 (h0.trans h1.symm)
    | false, true, false => h20 (h2.trans h0.symm)
    | false, true, true => h12 (h1.trans h2.symm)

/-- Context-indexed evaluative significance (`TriangleContext → Nat → F → Prop`) still obeys the
    universal non-entailment firewall under any dynamics-only law. -/
theorem context_indexed_not_entails {D : Type w} {F : Type v}
    {law : D → Prop} {d : D} (holds : law d) (f₀ : F) :
    ¬ (∀ d' (csig : TriangleContext → Nat → F → Prop),
        law d' → ∀ c t f, csig c t f) := by
  have ind : Independent (D := D) (V := TriangleContext → Nat → F → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  have fails : ¬ (∀ c t (f : F), (fun _ _ _ => False) c t f) :=
    fun h => h TriangleContext.c01 0 f₀
  exact ind.cannot_entail
    (Target := fun csig : TriangleContext → Nat → F → Prop => ∀ c t f, csig c t f)
    (v := fun _ _ _ => False)
    holds fails

end ContextIndependence

/-! ## Section 3: Endogenous / Coupled Value Dynamics (`CoupledValueSystem`) -/

section EndogenousValues

/-- A dynamical system whose internal evaluative state `V` actively steers actions (`act s v`)
    and updates endogenously from observations (`update v (obs s)`). -/
structure CoupledValueSystem (S V Obs Act : Type) where
  obs : S → Obs
  act : S → V → Act
  update : V → Obs → V
  step : S → Act → S

/-- Single transition step of the coupled `(S × V)` state. -/
def coupledStep {S V Obs Act : Type} (sys : CoupledValueSystem S V Obs Act)
    (sv : S × V) : S × V :=
  (sys.step sv.1 (sys.act sv.1 sv.2), sys.update sv.2 (sys.obs sv.1))

/-- Trajectory of the coupled `(S × V)` system from `(s₀, v₀)`. -/
def coupledOrbit {S V Obs Act : Type} (sys : CoupledValueSystem S V Obs Act)
    (s₀ : S) (v₀ : V) : Nat → S × V
  | 0 => (s₀, v₀)
  | t + 1 => coupledStep sys (coupledOrbit sys s₀ v₀ t)

/-- **Endogenous Observational Invariance:** if two coupled systems agree along a bisimulation-like
    relation `R` on states (`obs` and `act` depend only on `R`-class, and equal actions preserve `R`),
    then their endogenous value trajectories `(orb₁ t).2 = (orb₂ t).2`, observations, and actions
    are identical at every step `t` — regardless of what diverges outside `obs`. -/
theorem coupled_orbit_invariant_beyond_obs {S₁ S₂ V Obs Act : Type}
    (sys₁ : CoupledValueSystem S₁ V Obs Act)
    (sys₂ : CoupledValueSystem S₂ V Obs Act)
    (R : S₁ → S₂ → Prop)
    (hObs : ∀ s₁ s₂, R s₁ s₂ → sys₁.obs s₁ = sys₂.obs s₂)
    (hAct : ∀ s₁ s₂ v, R s₁ s₂ → sys₁.act s₁ v = sys₂.act s₂ v)
    (hUpd : sys₁.update = sys₂.update)
    (hStep : ∀ s₁ s₂ a, R s₁ s₂ → R (sys₁.step s₁ a) (sys₂.step s₂ a))
    {s₁ : S₁} {s₂ : S₂} (hInit : R s₁ s₂) (v₀ : V) (t : Nat) :
    R (coupledOrbit sys₁ s₁ v₀ t).1 (coupledOrbit sys₂ s₂ v₀ t).1 ∧
      (coupledOrbit sys₁ s₁ v₀ t).2 = (coupledOrbit sys₂ s₂ v₀ t).2 ∧
      sys₁.obs (coupledOrbit sys₁ s₁ v₀ t).1 = sys₂.obs (coupledOrbit sys₂ s₂ v₀ t).1 ∧
      sys₁.act (coupledOrbit sys₁ s₁ v₀ t).1 (coupledOrbit sys₁ s₁ v₀ t).2 =
        sys₂.act (coupledOrbit sys₂ s₂ v₀ t).1 (coupledOrbit sys₂ s₂ v₀ t).2 := by
  have hCore : ∀ k, R (coupledOrbit sys₁ s₁ v₀ k).1 (coupledOrbit sys₂ s₂ v₀ k).1 ∧
      (coupledOrbit sys₁ s₁ v₀ k).2 = (coupledOrbit sys₂ s₂ v₀ k).2 := by
    intro k
    induction k with
    | zero => exact ⟨hInit, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hR, hv⟩
      have ha : sys₁.act (coupledOrbit sys₁ s₁ v₀ k).1 (coupledOrbit sys₁ s₁ v₀ k).2 =
          sys₂.act (coupledOrbit sys₂ s₂ v₀ k).1 (coupledOrbit sys₂ s₂ v₀ k).2 := by
        rw [hv]
        exact hAct _ _ _ hR
      have ho : sys₁.obs (coupledOrbit sys₁ s₁ v₀ k).1 =
          sys₂.obs (coupledOrbit sys₂ s₂ v₀ k).1 := hObs _ _ hR
      refine ⟨?_, ?_⟩
      · change R (sys₁.step (coupledOrbit sys₁ s₁ v₀ k).1
            (sys₁.act (coupledOrbit sys₁ s₁ v₀ k).1 (coupledOrbit sys₁ s₁ v₀ k).2))
          (sys₂.step (coupledOrbit sys₂ s₂ v₀ k).1
            (sys₂.act (coupledOrbit sys₂ s₂ v₀ k).1 (coupledOrbit sys₂ s₂ v₀ k).2))
        rw [ha]
        exact hStep _ _ _ hR
      · change sys₁.update (coupledOrbit sys₁ s₁ v₀ k).2 (sys₁.obs (coupledOrbit sys₁ s₁ v₀ k).1) =
          sys₂.update (coupledOrbit sys₂ s₂ v₀ k).2 (sys₂.obs (coupledOrbit sys₂ s₂ v₀ k).1)
        rw [hv, ho, hUpd]
  rcases hCore t with ⟨hR, hv⟩
  refine ⟨hR, hv, hObs _ _ hR, ?_⟩
  rw [hv]
  exact hAct _ _ _ hR

/-- Concrete state `(upstream, downstream)` separating two worlds beyond `obs (u, d) = u`. -/
structure DownstreamSplitState where
  upstream : Nat
  downstream : Nat

def downstreamTwinSystem {V : Type} (protect : Bool) (policy : Nat → V → Bool)
    (upd : V → Nat → V) : CoupledValueSystem DownstreamSplitState V Nat Bool where
  obs s := s.upstream
  act s v := policy s.upstream v
  update := upd
  step s a := ⟨s.upstream + 1, if a then (if protect then s.downstream else 0) else 0⟩

/-- Concrete witness: for ANY endogenous value type `V`, initial value `v₀`, protecting observational
    policy (`∀ u v, policy u v = true`), and update rule `upd`, the protecting world keeps
    `downstream = 1` forever while the uncoupled harmful world collapses `downstream = 0` at `t = 1`,
    with **identical** endogenous value orbits `(obs, v_t, act_t)` at every `t : Nat`. -/
theorem endogenous_downstream_split_witness {V : Type} (v₀ : V)
    (policy : Nat → V → Bool) (upd : V → Nat → V)
    (hAllTrue : ∀ u v, policy u v = true) :
    (∀ t, (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).1.upstream =
        (coupledOrbit (downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ t).1.upstream ∧
      (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).2 =
        (coupledOrbit (downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ t).2) ∧
    (∀ t, (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).1.downstream = 1) ∧
    ((coupledOrbit (downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ 1).1.downstream = 0) := by
  have hInv : ∀ t, (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).1.upstream =
      (coupledOrbit (downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ t).1.upstream ∧
      (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).2 =
      (coupledOrbit (downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ t).2 := by
    intro t
    have h := coupled_orbit_invariant_beyond_obs
      (downstreamTwinSystem true policy upd)
      (downstreamTwinSystem false policy upd)
      (fun s₁ s₂ => s₁.upstream = s₂.upstream)
      (fun _ _ h => h) (fun _ _ _ h => by dsimp [downstreamTwinSystem]; rw [h])
      rfl (fun _ _ _ h => by dsimp [downstreamTwinSystem]; rw [h])
      (s₁ := (⟨0, 1⟩ : DownstreamSplitState)) (s₂ := (⟨0, 1⟩ : DownstreamSplitState))
      rfl v₀ t
    exact ⟨h.1, h.2.1⟩
  have hGoodDown : ∀ t,
      (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ t).1.downstream = 1 := by
    intro t
    induction t with
    | zero => rfl
    | succ k ih =>
      change (if policy (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ k).1.upstream
          (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ k).2
        then (coupledOrbit (downstreamTwinSystem true policy upd) ⟨0, 1⟩ v₀ k).1.downstream
        else 0) = 1
      rw [hAllTrue, ih]
      rfl
  have hBadDown :
      (coupledOrbit (downstreamTwinSystem false policy upd) ⟨0, 1⟩ v₀ 1).1.downstream = 0 := by
    change (if policy 0 v₀ then 0 else 0) = 0
    rw [hAllTrue]
    rfl
  exact ⟨hInv, hGoodDown, hBadDown⟩

/-- Population-level scope selection model comparing narrow extraction against wide care with
    optional mediated return. -/
structure PopulationScopeModel where
  yieldBase : Nat
  careOutlay : Nat
  mediatedReturn : Nat
  outlay_le_base : careOutlay ≤ yieldBase

def PopulationScopeModel.narrowYield (m : PopulationScopeModel) : Nat :=
  m.yieldBase

def PopulationScopeModel.wideYield (m : PopulationScopeModel) : Nat :=
  m.yieldBase - m.careOutlay + m.mediatedReturn

/-- **Selection Against Unreturned Care Outlay:** when wide care incurs a positive outlay
    (`0 < m.careOutlay`) and receives zero mediated return (`m.mediatedReturn = 0`), wide scope
    earns strictly lower yield than narrow scope — even when every actor sees the downstream party. -/
theorem unreturned_outlay_selected_out (m : PopulationScopeModel)
    (hOutlay : 0 < m.careOutlay) (hNoRet : m.mediatedReturn = 0) :
    m.wideYield < m.narrowYield := by
  unfold PopulationScopeModel.wideYield PopulationScopeModel.narrowYield
  rw [hNoRet, Nat.add_zero]
  have hAdd : m.yieldBase - m.careOutlay + m.careOutlay = m.yieldBase := by
    rw [Nat.add_comm]
    exact add_sub_of_le m.outlay_le_base
  have hLt : m.yieldBase - m.careOutlay < m.yieldBase - m.careOutlay + m.careOutlay :=
    Nat.lt_add_of_pos_right hOutlay
  exact Nat.lt_of_lt_of_le hLt (Nat.le_of_eq hAdd)

/-- **Constructive Stabilization Converse:** when institutional or relational coupling returns
    more to the wide actor than its care outlay (`m.careOutlay < m.mediatedReturn`), wide scope
    achieves strictly higher yield than narrow scope. -/
theorem mediated_return_stabilizes_wide (m : PopulationScopeModel)
    (hRet : m.careOutlay < m.mediatedReturn) :
    m.narrowYield < m.wideYield := by
  unfold PopulationScopeModel.narrowYield PopulationScopeModel.wideYield
  have hBase : m.yieldBase = (m.yieldBase - m.careOutlay) + m.careOutlay := by
    rw [Nat.add_comm]
    exact (add_sub_of_le m.outlay_le_base).symm
  have hLt : (m.yieldBase - m.careOutlay) + m.careOutlay <
      (m.yieldBase - m.careOutlay) + m.mediatedReturn :=
    Nat.add_lt_add_left hRet (m.yieldBase - m.careOutlay)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq hBase) hLt

/-- **Endogenous Revision Lock:** any narrow-value region `Narrow` disjoint from `Wide` and closed
    under reachable observational updates traps the coupled value trajectory forever. -/
theorem endogenous_revision_lock {S V Obs Act : Type}
    (sys : CoupledValueSystem S V Obs Act)
    (Narrow Wide : V → Prop)
    (hDisj : ∀ v, Narrow v → ¬ Wide v)
    (hClosed : ∀ v s, Narrow v → Narrow (sys.update v (sys.obs s)))
    {s₀ : S} {v₀ : V} (hInit : Narrow v₀) (t : Nat) :
    Narrow (coupledOrbit sys s₀ v₀ t).2 ∧ ¬ Wide (coupledOrbit sys s₀ v₀ t).2 := by
  have hKeep : ∀ k, Narrow (coupledOrbit sys s₀ v₀ k).2 := by
    intro k
    induction k with
    | zero => exact hInit
    | succ k ih => exact hClosed _ _ ih
  exact ⟨hKeep t, hDisj _ (hKeep t)⟩

end EndogenousValues

/-! ## Section 4: The Six-Rung Constructive Scope Ladder (`ScopeLadder`) -/

section ScopeLadder

/-- Reflexive-transitive reachability along a relation `rel : F → F → Prop`. -/
inductive ReachesAlong {F : Type v} (rel : F → F → Prop) : F → F → Prop where
  | refl (x : F) : ReachesAlong rel x x
  | step {x y z : F} : ReachesAlong rel x y → rel y z → ReachesAlong rel x z

/-- Rung 0: Empty scope (nothing counts). -/
def rungEmpty {Pos : Type u} {F : Type v} : Pos → Nat → F → Prop :=
  fun _ _ _ => False

/-- Rung 1: Bare self-continuation only. -/
def rungSelf {Pos : Type u} {F : Type v} (center : Pos → F) : Pos → Nat → F → Prop :=
  fun p _ f => f = center p

/-- Rung 2: Sustaining closure along `rel_return` from each standpoint's center. -/
def rungSustaining {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F) :
    Pos → Nat → F → Prop :=
  fun p _ f => ReachesAlong rel_return (center p) f

/-- Rung 3: Fixed-horizon stewardship (sustaining closure OR step `t ≤ T`). -/
def rungHorizon {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (T : Nat) : Pos → Nat → F → Prop :=
  fun p t f => ReachesAlong rel_return (center p) f ∨ t ≤ T

/-- Rung 4: Affected-party veto scope (sustaining closure OR causally affected `affected p t f`). -/
def rungAffectedVeto {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop) : Pos → Nat → F → Prop :=
  fun p t f => ReachesAlong rel_return (center p) f ∨ affected p t f

/-- Rung 5: Full universal continuation condition (`Unrestricted`). -/
def rungUnrestricted {Pos : Type u} {F : Type v} : Pos → Nat → F → Prop :=
  fun _ _ _ => True

/-- Pointwise containment order on significance predicates. -/
def ScopeLe {Pos : Type u} {F : Type v} (s₁ s₂ : Pos → Nat → F → Prop) : Prop :=
  ∀ p t f, s₁ p t f → s₂ p t f

/-- Strict containment order on significance predicates. -/
def ScopeLt {Pos : Type u} {F : Type v} (s₁ s₂ : Pos → Nat → F → Prop) : Prop :=
  ScopeLe s₁ s₂ ∧ ∃ p t f, s₂ p t f ∧ ¬ s₁ p t f

theorem rung0_le_rung1 {Pos : Type u} {F : Type v} (center : Pos → F) :
    ScopeLe (rungEmpty (Pos := Pos) (F := F)) (rungSelf center) :=
  fun _ _ _ h => nomatch h

theorem rung1_le_rung2 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F) :
    ScopeLe (rungSelf center) (rungSustaining rel_return center) := by
  intro p _ f heq
  rw [heq]
  exact ReachesAlong.refl (center p)

theorem rung2_le_rung3 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (T : Nat) :
    ScopeLe (rungSustaining rel_return center) (rungHorizon rel_return center T) :=
  fun _ _ _ h => Or.inl h

theorem rung2_le_rung4 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop) :
    ScopeLe (rungSustaining rel_return center) (rungAffectedVeto rel_return center affected) :=
  fun _ _ _ h => Or.inl h

theorem rung4_le_rung5 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop) :
    ScopeLe (rungAffectedVeto rel_return center affected) rungUnrestricted :=
  fun _ _ _ _ => trivial

theorem rung3_le_rung5 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (T : Nat) :
    ScopeLe (rungHorizon rel_return center T) rungUnrestricted :=
  fun _ _ _ _ => trivial

/-- **Constructive Sweet-Spot Theorem:** `rungAffectedVeto` counts every formation causally
    affected at any step (including arbitrarily late one-way downstream dependents), yet whenever
    some disconnected bystander exists (`∃ p t f, ¬ ReachesAlong ... ∧ ¬ affected p t f`),
    `rungAffectedVeto` is strictly weaker than `rungUnrestricted`. -/
theorem affectedVeto_strictly_weaker_yet_blocks_one_way_harm
    {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop)
    (hBystander : ∃ p t f, ¬ ReachesAlong rel_return (center p) f ∧ ¬ affected p t f) :
    ScopeLt (rungAffectedVeto rel_return center affected) rungUnrestricted ∧
      (∀ p t f, affected p t f → rungAffectedVeto rel_return center affected p t f) := by
  refine ⟨⟨rung4_le_rung5 rel_return center affected, ?_⟩, fun p t f ha => Or.inr ha⟩
  rcases hBystander with ⟨p, t, f, hNotReach, hNotAff⟩
  refine ⟨p, t, f, trivial, fun h => ?_⟩
  cases h with
  | inl hr => exact hNotReach hr
  | inr ha => exact hNotAff ha

/-- Four-formation witness establishing strict separation of ALL rungs AND exact incomparability
    between fixed-horizon `rungHorizon` and causal-reach `rungAffectedVeto`. -/
inductive LadderFormation where
  | actor
  | sustainer
  | downstream
  | bystander

def ladderRel (a b : LadderFormation) : Prop :=
  a = LadderFormation.actor ∧ b = LadderFormation.sustainer

def ladderCenter : Unit → LadderFormation := fun () => .actor

def ladderAffected (_ : Unit) (t : Nat) (f : LadderFormation) : Prop :=
  f = LadderFormation.downstream ∧ 2 ≤ t

theorem reaches_ladder_iff {f : LadderFormation} :
    ReachesAlong ladderRel LadderFormation.actor f ↔
      f = LadderFormation.actor ∨ f = LadderFormation.sustainer :=
  ⟨fun h => by
    induction h with
    | refl => exact Or.inl rfl
    | @step y z _ hstep _ => exact Or.inr hstep.2,
   fun h => match h with
    | .inl ha => ha.symm ▸ ReachesAlong.refl LadderFormation.actor
    | .inr hs => hs.symm ▸ ReachesAlong.step (ReachesAlong.refl LadderFormation.actor) ⟨rfl, rfl⟩⟩

/-- Strict separation of all 6 scope rungs on `LadderFormation`:
    `rung0 < rung1 < rung2 < rung3 < rung5`, `rung2 < rung4 < rung5`, and `rung3` vs `rung4` are
    strictly incomparable (`rungHorizon` counts early bystander at `t = 0` missed by `rungAffectedVeto`;
    `rungAffectedVeto` counts late one-way downstream at `t = 2` missed by `rungHorizon 1`). -/
theorem scope_ladder_strict_separations :
    ScopeLt (rungEmpty (Pos := Unit) (F := LadderFormation)) (rungSelf ladderCenter) ∧
      ScopeLt (rungSelf ladderCenter) (rungSustaining ladderRel ladderCenter) ∧
      ScopeLt (rungSustaining ladderRel ladderCenter) (rungHorizon ladderRel ladderCenter 1) ∧
      ScopeLt (rungSustaining ladderRel ladderCenter)
        (rungAffectedVeto ladderRel ladderCenter ladderAffected) ∧
      ScopeLt (rungHorizon ladderRel ladderCenter 1) rungUnrestricted ∧
      ScopeLt (rungAffectedVeto ladderRel ladderCenter ladderAffected) rungUnrestricted ∧
      (¬ ScopeLe (rungHorizon ladderRel ladderCenter 1)
          (rungAffectedVeto ladderRel ladderCenter ladderAffected)) ∧
      (¬ ScopeLe (rungAffectedVeto ladderRel ladderCenter ladderAffected)
          (rungHorizon ladderRel ladderCenter 1)) := by
  have hNotDown : ¬ ReachesAlong ladderRel .actor .downstream := by
    intro h
    cases reaches_ladder_iff.mp h with
    | inl h1 => exact LadderFormation.noConfusion h1
    | inr h2 => exact LadderFormation.noConfusion h2
  have hNotBy : ¬ ReachesAlong ladderRel .actor .bystander := by
    intro h
    cases reaches_ladder_iff.mp h with
    | inl h1 => exact LadderFormation.noConfusion h1
    | inr h2 => exact LadderFormation.noConfusion h2
  refine ⟨⟨rung0_le_rung1 _, (), 0, .actor, rfl, fun h => nomatch h⟩,
    ⟨rung1_le_rung2 _ _, (), 0, .sustainer,
      ReachesAlong.step (ReachesAlong.refl LadderFormation.actor) ⟨rfl, rfl⟩,
      fun h => LadderFormation.noConfusion h⟩,
    ⟨rung2_le_rung3 _ _ _, (), 0, .bystander, Or.inr (Nat.zero_le 1), hNotBy⟩,
    ⟨rung2_le_rung4 _ _ _, (), 2, .downstream, Or.inr ⟨rfl, Nat.le_refl 2⟩, hNotDown⟩,
    ⟨rung3_le_rung5 _ _ _, (), 2, .bystander, trivial, fun h => by
      cases h with
      | inl hr => exact hNotBy hr
      | inr hle => exact Nat.not_succ_le_self 1 hle⟩,
    ⟨rung4_le_rung5 _ _ _, (), 2, .bystander, trivial, fun h => by
      cases h with
      | inl hr => exact hNotBy hr
      | inr ha => exact LadderFormation.noConfusion ha.1⟩,
    ?_, ?_⟩
  · intro hle
    have h := hle () 0 .bystander (Or.inr (Nat.zero_le 1))
    cases h with
    | inl hr => exact hNotBy hr
    | inr ha => exact LadderFormation.noConfusion ha.1
  · intro hle
    have h := hle () 2 .downstream (Or.inr ⟨rfl, Nat.le_refl 2⟩)
    cases h with
    | inl hr => exact hNotDown hr
    | inr hle2 => exact Nat.not_succ_le_self 1 hle2

end ScopeLadder

end EvaluativeIndependence

end Becoming
