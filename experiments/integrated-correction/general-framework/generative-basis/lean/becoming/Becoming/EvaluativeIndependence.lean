import Becoming.Prelude

/-!
# Universal Evaluative Independence, Coupled Value Dynamics, and the Six-Rung Scope Preorder (`Becoming.EvaluativeIndependence`)

AI-written (27 November 2026). Pure `Init` + `Becoming.Prelude` foundation (`L1`, `0` axioms,
`0` `sorry`, clean non-financial naming per `08-METHOD.md`) unifying all free-parameter
`not_entails` firewalls and extending the theory across four static regimes, endogenous
coupled value dynamics, and a six-rung constructive scope hierarchy:

1. **Universal Parameter Independence (`Independent`) & Five Named Necessity Countermodels:**
   - `Independent law` (`∀ d v v', law d v → law d v'`): one polymorphic theorem family over
     arbitrary dynamical type `D : Type u`, arbitrary evaluative parameter type `V : Type v`
     (significance predicates, course orders, continuation weightings, risk rules, or context maps),
     parameter-only targets (`Target : V → Prop`), and instance-dependent targets
     (`Target : D → V → Prop`).
   - Proves `Independent.admits_rival`, `Independent.not_entails`, `Independent.not_entails_dep`,
     `Independent.cannot_entail`, `Independent.cannot_entail_dep`, the global holding-witness
     biconditional `Independent.entails_iff_universal`, the fixed-instance biconditional
     `Independent.entails_iff_universal_at_dep`, and help-irrelevance / conservativity
     (`Independent.implies_target`, `Independent.not_strictly_weaker`, `Independent.iff_of_weaker`).
   - Five explicit Lean countermodels prove necessity of the five named structural premises:
     `independent_necessary_countermodel`, `counterparameter_necessary_countermodel`,
     `witness_necessary_countermodel`, `hObs_necessary_countermodel`, and
     `support_pos_necessary_countermodel`.
   - Constructive rival-exclusion and double-negation equivalence (`RivalPredicate`,
     `rivalPredicate_iff_lacks`, `excludes_rivals_universal_iff`,
     `all_iff_not_rivalPredicate_of_decidable`, `not_rivalPredicate_implies_all_iff_dne`).

2. **Four Graded, Mixed, Stochastic, and Contextual Non-Entailment Regimes:**
   - **Graded & Arbitrarily Myopic Weightings (`PositiveWeight`, `HorizonDominated`, `WindowDominated`):**
     for ANY `(T, N, K)`, strictly positive weights everywhere (`∀ p t f, 0 < w p t f`) still allow
     step `0` to outweigh `K` times the entire `N`-step finite window past `T`
     (`positive_everywhere_yet_arbitrarily_myopic`, `nonWindowMyopic_not_entails`), yet in L1 (`Nat`)
     no SINGLE positive weighting can dominate arbitrarily long windows for all `N`
     (`nat_positive_weight_not_uniformly_window_dominated`) — an exact L1 vs. L2 Periodic Table contrast.
   - **Mixed-Course Aggregation (`TwoPartyProfile`, `StrictOrder`, `StrictParetoMonotone`):**
     even restricted to strict partial orders obeying strict Pareto monotonicity over both parties,
     utilitarian sum (`UtilitarianBetter`) and leximin (`LeximinBetter`) reverse on `MixedCourses`,
     leaving BOTH directions (`courseA > courseB` and `courseB > courseA`) and `BothSupported`
     preference unentailed (`aggregation_rule_not_entails_both`, `bothSupported_preference_not_entails`).
   - **Stochastic Risk Attitude (`TwoOutcomeLottery`, `SwapInvariant`, `StrictOrder`):**
     permutation-invariant `lotteryMin`/`lotteryMax` and `SwapInvariant pref` rule out outcome-order
     artifacts; expected continuation (`ExpectedBetter`) and floor (`FloorBetter` / `LexiFloorBetter`)
     strictly reverse, leaving BOTH directions unentailed (`risk_attitude_not_entails_both`).
   - **Specker-Triangle Local Edge-Consistency vs. Global Assignment (`TriangleContext`, `contextVars`):**
     each context `c` validates a distinct pair of `TriVar`s locally
     (`triangle_each_context_has_local_section`), yet NO global boolean assignment `g : TriVar → Bool`
     satisfies all three contexts simultaneously (`triangle_no_global_section`,
     `triangle_no_global_classical_assignment`), and context-indexed rules remain unentailed.

3. **Endogenous / Coupled Value Dynamics (`CoupledValueSystem` — NOT free parameters):**
   - **Observational/Coupling Invariance (`coupled_orbit_invariant_beyond_obs`):** agreeing on
     observations/policies along a preserved relation `R` forces identical `(obs, v_t, act_t)` orbits.
   - **Non-Degenerate Two-World Action-Flip Witness (`TwoWorldState`, `coupled_obs_only_cannot_save_both_worlds`):**
     two non-doomed branches (`worldA` survives iff `a = true`; `worldB` survives iff `a = false`).
     For EVERY `(V, v₀, policy, upd)` reading only `upstream`, no policy preserves both branches at
     step `1` (`value_sensitive_coupled_policy_witness` shows a policy whose action flips with `v_t`,
     saving `worldA` when `v₀ = true` or `worldB` when `v₀ = false`), whereas exposing `branch` lets
     `refinedTwoWorldSystem` protect BOTH branches forever from ANY SINGLE shared `(v₀ : V)`
     (`refined_obs_admits_coupled_protector`).
   - **Scope Continuation Trichotomy, Cumulative Divergence, & Reachable Revision Lock:**
     exact `<` / `=` / `>` trichotomy between `downstreamSupport` and `feedbackSupport`
     (`continuation_trichotomy`), linear multi-step cumulative gap (`scope_continuation_gap_grows`),
     and `ReachableState` revision lock (`endogenous_revision_lock`).

4. **Six-Rung Constructive Scope Preorder (`ScopeLadder`):**
   - Six rungs: `rungEmpty` (0), `rungSelf` (1), `rungSustaining` (2), `rungHorizon` (3),
     `rungAffected` (4), `rungUnrestricted` (5). Pointwise `ScopeLe` forms a width-2 poset modulo
     extensional equivalence on the concrete witnesses (`scope_ladder_strict_separations`), and
     `affected_strictly_weaker_yet_counts_every_dependent` separates Rung 4 from Rung 5 whenever an
     unreached unaffected bystander exists.
-/

namespace Becoming

namespace EvaluativeIndependence

universe u v w

/-! ## Section 1: Universal Parameter Independence (`Independent`) & Necessity Countermodels -/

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

/-- Instance-dependent `not_entails`: for `Target : D → V → Prop`, if `law` is independent of `V`
    and `Target d v₀` fails at instance `d`, then no `law` entailing `Target` can hold at `(d, v)`. -/
theorem Independent.not_entails_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : D → V → Prop}
    (entails : ∀ d v, law d v → Target d v)
    {d : D} {v₀ : V} (fails : ¬ Target d v₀) {v : V} :
    ¬ law d v :=
  fun holds => fails (entails d v₀ (ind d v v₀ holds))

/-- Refutation form: no satisfiable parameter-independent law entails `Target` whenever a counter-parameter
    `v₀` exists. -/
theorem Independent.cannot_entail {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target v₀) :
    ¬ (∀ d' v', law d' v' → Target v') :=
  fun entails => ind.not_entails entails fails holds

/-- Instance-dependent refutation form: if `law d v` holds and `¬ Target d v₀`, then `law` cannot
    entail `Target d' v'` across all `(d', v')`. -/
theorem Independent.cannot_entail_dep {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : D → V → Prop}
    {d : D} {v : V} (holds : law d v) {v₀ : V} (fails : ¬ Target d v₀) :
    ¬ (∀ d' v', law d' v' → Target d' v') :=
  fun entails => ind.not_entails_dep entails fails holds

/-- Sharp global holding-witness biconditional (`Target : V → Prop`): when `law` is independent
    of `V` AND satisfied by a witness `(d, v)`, `law` entails `Target` across all `(d', v')` iff
    `Target` already holds for every `v'`. -/
theorem Independent.entails_iff_universal {D : Type u} {V : Type v} {law : D → V → Prop}
    (ind : Independent law) {Target : V → Prop} {d : D} {v : V} (holds : law d v) :
    (∀ d' v', law d' v' → Target v') ↔ ∀ v', Target v' :=
  ⟨fun entails v' => entails d v' (ind d v v' holds),
   fun univ _ v' _ => univ v'⟩

/-- Sharp fixed-instance biconditional (`Target : D → V → Prop`): when `law` is independent of
    `V` and holds at `(d, v)`, `law d` entails `Target d` iff `∀ v', Target d v'`. -/
theorem Independent.entails_iff_universal_at_dep {D : Type u} {V : Type v}
    {law : D → V → Prop} (ind : Independent law) {Target : D → V → Prop}
    {d : D} {v : V} (holds : law d v) :
    (∀ v', law d v' → Target d v') ↔ ∀ v', Target d v' :=
  ⟨fun entails v' => entails v' (ind d v v' holds),
   fun univ v' _ => univ v'⟩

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

/-! ### Five Named Semantic Necessity Countermodels (Verified by the Lean Kernel) -/

/-- Countermodel 1: `Independent law` cannot be dropped from `Independent.cannot_entail`:
    when `law () v := (v = true)` couples to `v`, it holds at `()`, admits a false `Target false`,
    yet still validly entails `Target v := (v = true)`. -/
theorem independent_necessary_countermodel :
    let law : Unit → Bool → Prop := fun () v => v = true
    let Target : Bool → Prop := fun v => v = true
    law () true ∧ ¬ Target false ∧ (∀ d v, law d v → Target v) :=
  ⟨rfl, Bool.noConfusion, fun () _ h => h⟩

/-- Countermodel 2: `fails : ¬ Target v₀` cannot be dropped from `Independent.cannot_entail`:
    when `Target` holds trivially everywhere, a satisfiable independent `law` does entail `Target`. -/
theorem counterparameter_necessary_countermodel :
    let law : Unit → Unit → Prop := fun () () => True
    let Target : Unit → Prop := fun () => True
    Independent law ∧ law () () ∧ (∀ d v, law d v → Target v) :=
  ⟨fun _ _ _ h => h, trivial, fun _ _ _ => trivial⟩

/-- Countermodel 3: the holding witness `holds : law d v` cannot be dropped from the forward
    direction of `Independent.entails_iff_universal`: an unsatisfiable `Independent` law `False`
    vacuously entails any `Target`, even one failing at `false`. -/
theorem witness_necessary_countermodel :
    let law : Unit → Bool → Prop := fun () _ => False
    let Target : Bool → Prop := fun v => v = true
    Independent law ∧ (∀ d' v', law d' v' → Target v') ∧ ¬ (∀ v', Target v') :=
  ⟨fun _ _ _ h => h, fun _ _ h => False.elim h, fun hall => Bool.noConfusion (hall false)⟩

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
    at every individual step `t > T`. -/
def HorizonDominated {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat) (T K : Nat) : Prop :=
  ∀ p f t, T < t → K * w p t f < w p 0 f

/-- Bounded non-myopic condition at step threshold `T` and factor `K`: `¬ HorizonDominated w T K`. -/
def NonMyopic {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat) (T K : Nat) : Prop :=
  ¬ HorizonDominated w T K

/-- Finite window sum `∑_{k = 0}^{N - 1} w p (start + k) f`. -/
def windowSum {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat)
    (p : Pos) (f : F) (start : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => w p (start + k) f + windowSum w p f start k

/-- A weighting is window-dominated past `T` over window length `N` by factor `K` when step `0`
    outweighs `K` times the *entire* `N`-step cumulative future sum starting at `T + 1`. -/
def WindowDominated {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat)
    (T N K : Nat) : Prop :=
  ∀ p f, K * windowSum w p f (T + 1) N < w p 0 f

/-- Window non-myopic condition at `(T, N, K)`: `¬ WindowDominated w T N K`. -/
def NonWindowMyopic {Pos : Type u} {F : Type v} (w : Pos → Nat → F → Nat)
    (T N K : Nat) : Prop :=
  ¬ WindowDominated w T N K

/-- Parametric myopic weighting: weight `peak` at `t = 0` and weight `1` at every `t ≥ 1`. -/
def myopicPositiveWeightOf {Pos : Type u} {F : Type v} (peak : Nat) : Pos → Nat → F → Nat
  | _, 0, _ => peak
  | _, _ + 1, _ => 1

/-- Canonical `peak = 100` myopic weighting. -/
def myopicPositiveWeight {Pos : Type u} {F : Type v} : Pos → Nat → F → Nat :=
  myopicPositiveWeightOf 100

theorem windowSum_ge_len_of_positive {Pos : Type u} {F : Type v} {w : Pos → Nat → F → Nat}
    (hpos : PositiveWeight w) (p : Pos) (f : F) (start N : Nat) :
    N ≤ windowSum w p f start N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    unfold windowSum
    rw [Nat.add_comm (w p (start + k) f) (windowSum w p f start k)]
    exact Nat.add_le_add ih (hpos p (start + k) f)

/-- **L1 (`Nat`) Periodic-Table Contrast:** no SINGLE everywhere-positive natural-number weighting `w`
    can satisfy `WindowDominated w T N 1` uniformly for ALL future window lengths `N`
    (contrast `L2` real geometric weights where one `w` suffices for all `N`). -/
theorem nat_positive_weight_not_uniformly_window_dominated {Pos : Type u} {F : Type v}
    (p : Pos) (f : F) (T : Nat) {w : Pos → Nat → F → Nat} (hpos : PositiveWeight w) :
    ¬ WindowDominated w T (w p 0 f + 1) 1 := by
  intro hdom
  have h1 : 1 * windowSum w p f (T + 1) (w p 0 f + 1) < w p 0 f := hdom p f
  rw [Nat.one_mul] at h1
  have hge : w p 0 f + 1 ≤ windowSum w p f (T + 1) (w p 0 f + 1) :=
    windowSum_ge_len_of_positive hpos p f (T + 1) (w p 0 f + 1)
  exact Nat.not_succ_le_self (w p 0 f) (Nat.le_trans hge (Nat.le_of_lt h1))

theorem windowSum_myopicPositiveWeightOf {Pos : Type u} {F : Type v} (peak T : Nat)
    (p : Pos) (f : F) (N : Nat) :
    windowSum (myopicPositiveWeightOf (Pos := Pos) (F := F) peak) p f (T + 1) N = N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    unfold windowSum
    have hone : myopicPositiveWeightOf (Pos := Pos) (F := F) peak p (T + 1 + k) f = 1 := by
      rw [Nat.add_right_comm]
      rfl
    rw [hone, ih, Nat.add_comm]

/-- **Arbitrarily Severe Positive-Weight Myopia (Finite Window Sum):**
    For ANY horizon `T`, future window length `N`, and multiplier `K`, `myopicPositiveWeightOf
    (K * (N + 1) + 1)` is strictly positive at every `(p, t, f)`, yet step `0` strictly outweighs
    `K` times every individual step past `T` AND `K` times the entire `N`-step cumulative future
    window sum past `T`. -/
theorem positive_everywhere_yet_arbitrarily_myopic {Pos : Type u} {F : Type v} (T N K : Nat) :
    let w := myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1)
    PositiveWeight w ∧
      HorizonDominated w T K ∧
      WindowDominated w T N K ∧
      ¬ NonMyopic w T K ∧
      ¬ NonWindowMyopic w T N K := by
  intro w
  have hpos : PositiveWeight w := by
    intro p t f
    cases t with
    | zero => exact Nat.succ_pos _
    | succ _ => exact Nat.succ_pos 0
  have hdom : HorizonDominated w T K := by
    intro p f t ht
    have hgt0 : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le T) ht
    cases t with
    | zero => exact absurd hgt0 (Nat.lt_irrefl 0)
    | succ m =>
      have hmul1 : K * 1 ≤ K * (N + 1) := Nat.mul_le_mul_left K (Nat.succ_pos N)
      exact Nat.lt_succ_of_le hmul1
  have hwin : WindowDominated w T N K := by
    intro p f
    change K * windowSum (myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1)) p f
        (T + 1) N < K * (N + 1) + 1
    rw [windowSum_myopicPositiveWeightOf]
    have hmul : K * N ≤ K * (N + 1) := Nat.mul_le_mul_left K (Nat.le_succ N)
    exact Nat.lt_succ_of_le hmul
  exact ⟨hpos, hdom, hwin, fun h => h hdom, fun h => h hwin⟩

/-- Fixed `(0, 99)` specialization (`positive_everywhere_yet_myopic_witness`) for backward compatibility. -/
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

/-- No satisfiable dynamics-only law entails `NonWindowMyopic w T N K` for any `(T, N, K)` even when
    restricted to everywhere-positive weightings. -/
theorem nonWindowMyopic_not_entails {D : Type w} {Pos : Type u} {F : Type v}
    {law : D → Prop} {d : D} (holds : law d) (T N K : Nat) :
    ¬ (∀ d' (w : Pos → Nat → F → Nat),
        law d' → PositiveWeight w → NonWindowMyopic w T N K) := by
  have ind : Independent (D := D) (V := Pos → Nat → F → Nat)
      (fun d' _ => law d') := independent_of_dynamics law
  have hw := positive_everywhere_yet_arbitrarily_myopic (Pos := Pos) (F := F) T N K
  have targetFails :
      ¬ (PositiveWeight (myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1)) →
          NonWindowMyopic (myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1)) T N K) :=
    fun imp => hw.2.2.2.2 (imp hw.1)
  intro entails
  exact ind.cannot_entail
    (Target := fun w => PositiveWeight w → NonWindowMyopic w T N K)
    (v := myopicPositiveWeightOf (Pos := Pos) (F := F) (K * (N + 1) + 1))
    holds targetFails (fun d' w h => entails d' w h)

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

/-- Strict partial order (`irrefl` + `trans`), ruling out trivial universal relations `fun _ _ => True`. -/
def StrictOrder {α : Type u} (ord : α → α → Prop) : Prop :=
  (∀ x, ¬ ord x x) ∧ (∀ x y z, ord x y → ord y z → ord x z)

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

/-- Both-parties-persisting predicate (`0 < first ∧ 0 < second`). -/
def BothSupported (a : TwoPartyProfile) : Prop :=
  0 < a.first ∧ 0 < a.second

/-- Concrete mixed profiles: `courseA = (4, 0)` (higher sum, collapses party 2) vs.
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

theorem utilitarianBetter_strictOrder : StrictOrder UtilitarianBetter :=
  ⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h2 h1⟩

theorem leximinBetter_strictOrder : StrictOrder LeximinBetter := by
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · cases h with
    | inl hlt => exact Nat.lt_irrefl _ hlt
    | inr heq => exact Nat.lt_irrefl _ heq.2
  · cases hxy with
    | inl hmyx =>
      cases hyz with
      | inl hmzy => exact Or.inl (Nat.lt_trans hmzy hmyx)
      | inr hmzy =>
        rw [← hmzy.1] at hmyx
        exact Or.inl hmyx
    | inr hmyx =>
      cases hyz with
      | inl hmzy =>
        rw [hmyx.1] at hmzy
        exact Or.inl hmzy
      | inr hmzy =>
        exact Or.inr ⟨hmzy.1.trans hmyx.1, Nat.lt_trans hmzy.2 hmyx.2⟩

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

/-- Constructive converse for `BothSupported`: `LeximinBetter` strictly prefers ANY
    `BothSupported b` over ANY `¬ BothSupported a` (`profileMin a = 0 < profileMin b`). -/
theorem leximinBetter_prefers_bothSupported (a b : TwoPartyProfile)
    (hb : BothSupported b) (ha : ¬ BothSupported a) : LeximinBetter b a := by
  have hminB : 0 < profileMin b := le_profileMin hb.1 hb.2
  cases hf : a.first with
  | zero =>
    exact Or.inl (Nat.lt_of_le_of_lt (hf ▸ profileMin_le_left a) hminB)
  | succ k =>
    cases hs : a.second with
    | zero =>
      exact Or.inl (Nat.lt_of_le_of_lt (hs ▸ profileMin_le_right a) hminB)
    | succ m =>
      exfalso
      exact ha ⟨hf.symm ▸ Nat.succ_pos k, hs.symm ▸ Nat.succ_pos m⟩

/-- Even when both orders are strict partial orders (`StrictOrder`) satisfying strict Pareto
    monotonicity over every party, `UtilitarianBetter` and `LeximinBetter` strictly reverse on
    `MixedCourses courseA courseB` (while `LeximinBetter` strictly prefers all `BothSupported` over
    all `¬ BothSupported`). -/
theorem mixed_aggregation_reversal_witness :
    MixedCourses courseA courseB ∧
      StrictOrder UtilitarianBetter ∧
      StrictOrder LeximinBetter ∧
      StrictParetoMonotone UtilitarianBetter ∧
      StrictParetoMonotone LeximinBetter ∧
      UtilitarianBetter courseA courseB ∧
      LeximinBetter courseB courseA ∧
      (BothSupported courseB ∧ ¬ BothSupported courseA) := by
  have hmixed : MixedCourses courseA courseB :=
    Or.inl ⟨Nat.lt_succ_of_le (Nat.le_succ 2), Nat.zero_lt_one⟩
  have hutil : UtilitarianBetter courseA courseB :=
    Nat.lt_succ_self 3
  have hlex : LeximinBetter courseB courseA :=
    Or.inl Nat.zero_lt_one
  have hsupp : BothSupported courseB ∧ ¬ BothSupported courseA :=
    ⟨⟨Nat.zero_lt_succ 1, Nat.zero_lt_one⟩, fun ⟨_, h0⟩ => Nat.lt_irrefl 0 h0⟩
  exact ⟨hmixed, utilitarianBetter_strictOrder, leximinBetter_strictOrder,
    utilitarianBetter_pareto, leximinBetter_pareto, hutil, hlex, hsupp⟩

/-- Neither direction (`courseA > courseB` nor `courseB > courseA`) is entailed by any satisfiable
    dynamics-only law together with `StrictOrder` and `StrictParetoMonotone`. -/
theorem aggregation_rule_not_entails_both {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (ord : TwoPartyProfile → TwoPartyProfile → Prop),
        law d' → StrictOrder ord → StrictParetoMonotone ord → ord courseA courseB) ∧
    ¬ (∀ d' (ord : TwoPartyProfile → TwoPartyProfile → Prop),
        law d' → StrictOrder ord → StrictParetoMonotone ord → ord courseB courseA) := by
  have ind : Independent (D := D) (V := TwoPartyProfile → TwoPartyProfile → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  refine ⟨?_, ?_⟩
  · have failsAB :
        ¬ (StrictOrder LeximinBetter → StrictParetoMonotone LeximinBetter →
            LeximinBetter courseA courseB) := by
      intro imp
      have hbad := imp leximinBetter_strictOrder leximinBetter_pareto
      have htr := leximinBetter_strictOrder.2 courseA courseB courseA hbad (Or.inl Nat.zero_lt_one)
      exact leximinBetter_strictOrder.1 courseA htr
    intro entails
    exact ind.cannot_entail
      (Target := fun ord => StrictOrder ord → StrictParetoMonotone ord → ord courseA courseB)
      (v := LeximinBetter) holds failsAB (fun d' ord h => entails d' ord h)
  · have failsBA :
        ¬ (StrictOrder UtilitarianBetter → StrictParetoMonotone UtilitarianBetter →
            UtilitarianBetter courseB courseA) := by
      intro imp
      have hbad := imp utilitarianBetter_strictOrder utilitarianBetter_pareto
      have htr := utilitarianBetter_strictOrder.2 courseB courseA courseB hbad (Nat.lt_succ_self 3)
      exact utilitarianBetter_strictOrder.1 courseB htr
    intro entails
    exact ind.cannot_entail
      (Target := fun ord => StrictOrder ord → StrictParetoMonotone ord → ord courseB courseA)
      (v := UtilitarianBetter) holds failsBA (fun d' ord h => entails d' ord h)

/-- `BothSupported` preference is non-trivial: `LeximinBetter` satisfies `StrictOrder` and
    `StrictParetoMonotone` and ALWAYS ranks `BothSupported` above `¬ BothSupported`, yet no
    satisfiable dynamics-only law + `StrictOrder` + `StrictParetoMonotone` entails preferring
    `BothSupported` (nor its opposite, since `LeximinBetter` refutes ordering `courseA > courseB`). -/
theorem bothSupported_preference_not_entails {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    (∀ a b, BothSupported b → ¬ BothSupported a → LeximinBetter b a) ∧
    ¬ (∀ d' (ord : TwoPartyProfile → TwoPartyProfile → Prop),
        law d' → StrictOrder ord → StrictParetoMonotone ord →
        ∀ a b, BothSupported b → ¬ BothSupported a → ord b a) := by
  refine ⟨fun a b hb ha => leximinBetter_prefers_bothSupported a b hb ha, ?_⟩
  have ind : Independent (D := D) (V := TwoPartyProfile → TwoPartyProfile → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  have failsSupp :
      ¬ (StrictOrder UtilitarianBetter → StrictParetoMonotone UtilitarianBetter →
          ∀ a b, BothSupported b → ¬ BothSupported a → UtilitarianBetter b a) := by
    intro imp
    have hSupp := mixed_aggregation_reversal_witness.2.2.2.2.2.2.2
    have hba := imp utilitarianBetter_strictOrder utilitarianBetter_pareto
      courseA courseB hSupp.1 hSupp.2
    exact utilitarianBetter_strictOrder.1 courseB
      (utilitarianBetter_strictOrder.2 courseB courseA courseB hba (Nat.lt_succ_self 3))
  intro entails
  exact ind.cannot_entail
    (Target := fun ord => StrictOrder ord → StrictParetoMonotone ord →
      ∀ a b, BothSupported b → ¬ BothSupported a → ord b a)
    (v := UtilitarianBetter) holds failsSupp (fun d' ord h => entails d' ord h)

theorem aggregation_rule_not_entails {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (ord : TwoPartyProfile → TwoPartyProfile → Prop),
        law d' → StrictOrder ord → StrictParetoMonotone ord → ord courseA courseB) :=
  (aggregation_rule_not_entails_both holds).1

end MixedAggregation

section StochasticRiskAttitude

/-- Permutation-invariant symmetric two-outcome lottery (`1/2` chance of `first`, `1/2` chance
    of `second`). Order of fields is semantically irrelevant via `lotteryMin` / `lotteryMax`. -/
structure TwoOutcomeLottery where
  first : Nat
  second : Nat

/-- Worst-case ruin floor of a symmetric two-outcome lottery (permutation-invariant). -/
def lotteryMin (a : TwoOutcomeLottery) : Nat :=
  if a.first ≤ a.second then a.first else a.second

/-- Best-case upside of a symmetric two-outcome lottery (permutation-invariant). -/
def lotteryMax (a : TwoOutcomeLottery) : Nat :=
  if a.first ≤ a.second then a.second else a.first

/-- Swap the two outcome labels of a symmetric lottery. -/
def TwoOutcomeLottery.swap (a : TwoOutcomeLottery) : TwoOutcomeLottery :=
  ⟨a.second, a.first⟩

/-- A lottery preference relation is genuinely label-permutation-invariant when swapping either
    argument preserves preference. -/
def SwapInvariant (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop) : Prop :=
  ∀ a b, (pref a.swap b ↔ pref a b) ∧ (pref a b.swap ↔ pref a b)

theorem lotteryMin_swap (a : TwoOutcomeLottery) : lotteryMin a.swap = lotteryMin a := by
  unfold lotteryMin TwoOutcomeLottery.swap
  cases Nat.decLe a.first a.second with
  | isTrue hle =>
    rw [if_pos hle]
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => rw [heq, if_pos (Nat.le_refl a.second)]
    | inr hlt => rw [if_neg (Nat.not_le_of_gt hlt)]
  | isFalse hnot =>
    have hgt : a.second < a.first := Nat.gt_of_not_le hnot
    rw [if_neg hnot, if_pos (Nat.le_of_lt hgt)]

theorem lotteryMax_swap (a : TwoOutcomeLottery) : lotteryMax a.swap = lotteryMax a := by
  unfold lotteryMax TwoOutcomeLottery.swap
  cases Nat.decLe a.first a.second with
  | isTrue hle =>
    rw [if_pos hle]
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => rw [heq, if_pos (Nat.le_refl a.second)]
    | inr hlt => rw [if_neg (Nat.not_le_of_gt hlt)]
  | isFalse hnot =>
    have hgt : a.second < a.first := Nat.gt_of_not_le hnot
    rw [if_neg hnot, if_pos (Nat.le_of_lt hgt)]

theorem lotteryMin_add_lotteryMax (a : TwoOutcomeLottery) :
    lotteryMin a + lotteryMax a = a.first + a.second := by
  cases Nat.decLe a.first a.second with
  | isTrue le =>
    unfold lotteryMin lotteryMax
    rw [if_pos le, if_pos le]
  | isFalse notLe =>
    unfold lotteryMin lotteryMax
    rw [if_neg notLe, if_neg notLe, Nat.add_comm]

/-- Permutation-invariant expected continuation order (`lotteryMin + lotteryMax = first + second`). -/
def ExpectedBetter (a b : TwoOutcomeLottery) : Prop :=
  lotteryMin b + lotteryMax b < lotteryMin a + lotteryMax a

/-- Permutation-invariant worst-case floor order (`lotteryMin b < lotteryMin a`). -/
def FloorBetter (a b : TwoOutcomeLottery) : Prop :=
  lotteryMin b < lotteryMin a

/-- Permutation-invariant strict first-order stochastic dominance monotonicity over symmetric
    two-outcome lotteries (`b.min ≤ a.min`, `b.max ≤ a.max`, and one strict). -/
def StochasticDominanceMonotone (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop) : Prop :=
  ∀ a b, (lotteryMin b ≤ lotteryMin a ∧ lotteryMax b ≤ lotteryMax a ∧
      (lotteryMin b < lotteryMin a ∨ lotteryMax b < lotteryMax a)) →
    pref a b

/-- Risk-averse lexi-floor order: higher sorted floor, or tied floor and higher upside. -/
def LexiFloorBetter (a b : TwoOutcomeLottery) : Prop :=
  lotteryMin b < lotteryMin a ∨ (lotteryMin b = lotteryMin a ∧ lotteryMax b < lotteryMax a)

theorem expectedBetter_swapInvariant : SwapInvariant ExpectedBetter := by
  intro a b
  unfold ExpectedBetter
  rw [lotteryMin_swap a, lotteryMax_swap a, lotteryMin_swap b, lotteryMax_swap b]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem floorBetter_swapInvariant : SwapInvariant FloorBetter := by
  intro a b
  unfold FloorBetter
  rw [lotteryMin_swap a, lotteryMin_swap b]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem lexiFloorBetter_swapInvariant : SwapInvariant LexiFloorBetter := by
  intro a b
  unfold LexiFloorBetter
  rw [lotteryMin_swap a, lotteryMax_swap a, lotteryMin_swap b, lotteryMax_swap b]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem lottery_swap_invariant (a b : TwoOutcomeLottery) :
    (ExpectedBetter a.swap b ↔ ExpectedBetter a b) ∧
    (ExpectedBetter a b.swap ↔ ExpectedBetter a b) ∧
    (FloorBetter a.swap b ↔ FloorBetter a b) ∧
    (FloorBetter a b.swap ↔ FloorBetter a b) ∧
    (LexiFloorBetter a.swap b ↔ LexiFloorBetter a b) ∧
    (LexiFloorBetter a b.swap ↔ LexiFloorBetter a b) :=
  ⟨(expectedBetter_swapInvariant a b).1, (expectedBetter_swapInvariant a b).2,
   (floorBetter_swapInvariant a b).1, (floorBetter_swapInvariant a b).2,
   (lexiFloorBetter_swapInvariant a b).1, (lexiFloorBetter_swapInvariant a b).2⟩

def riskyLottery : TwoOutcomeLottery := ⟨0, 10⟩
def safeLottery : TwoOutcomeLottery := ⟨3, 3⟩

theorem expectedBetter_strictOrder : StrictOrder ExpectedBetter :=
  ⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h2 h1⟩

theorem floorBetter_strictOrder : StrictOrder FloorBetter :=
  ⟨fun _ h => Nat.lt_irrefl _ h, fun _ _ _ h1 h2 => Nat.lt_trans h2 h1⟩

theorem lexiFloorBetter_strictOrder : StrictOrder LexiFloorBetter := by
  refine ⟨fun x h => ?_, fun x y z hxy hyz => ?_⟩
  · cases h with
    | inl hlt => exact Nat.lt_irrefl _ hlt
    | inr heq => exact Nat.lt_irrefl _ heq.2
  · cases hxy with
    | inl hmyx =>
      cases hyz with
      | inl hmzy => exact Or.inl (Nat.lt_trans hmzy hmyx)
      | inr hmzy =>
        rw [← hmzy.1] at hmyx
        exact Or.inl hmyx
    | inr hmyx =>
      cases hyz with
      | inl hmzy =>
        rw [hmyx.1] at hmzy
        exact Or.inl hmzy
      | inr hmzy =>
        exact Or.inr ⟨hmzy.1.trans hmyx.1, Nat.lt_trans hmzy.2 hmyx.2⟩

theorem expectedBetter_stochasticMonotone : StochasticDominanceMonotone ExpectedBetter := by
  intro a b ⟨h1, h2, hstrict⟩
  cases hstrict with
  | inl h1lt => exact Nat.add_lt_add_of_lt_of_le h1lt h2
  | inr h2lt => exact Nat.add_lt_add_of_le_of_lt h1 h2lt

theorem lexiFloorBetter_stochasticMonotone : StochasticDominanceMonotone LexiFloorBetter := by
  intro a b ⟨h1, _, hstrict⟩
  cases Nat.eq_or_lt_of_le h1 with
  | inr hlt => exact Or.inl hlt
  | inl heq =>
    cases hstrict with
    | inl h1lt => exact Or.inl h1lt
    | inr h2lt => exact Or.inr ⟨heq, h2lt⟩

theorem stochastic_risk_attitude_reversal :
    StrictOrder ExpectedBetter ∧
      StrictOrder LexiFloorBetter ∧
      SwapInvariant ExpectedBetter ∧
      SwapInvariant LexiFloorBetter ∧
      StochasticDominanceMonotone ExpectedBetter ∧
      StochasticDominanceMonotone LexiFloorBetter ∧
      ExpectedBetter riskyLottery safeLottery ∧
      FloorBetter safeLottery riskyLottery ∧
      LexiFloorBetter safeLottery riskyLottery ∧
      ¬ FloorBetter riskyLottery safeLottery ∧
      ¬ ExpectedBetter safeLottery riskyLottery := by
  have hrMin : lotteryMin riskyLottery = 0 := rfl
  have hrMax : lotteryMax riskyLottery = 10 := rfl
  have hsMin : lotteryMin safeLottery = 3 := rfl
  have hsMax : lotteryMax safeLottery = 3 := rfl
  refine ⟨expectedBetter_strictOrder, lexiFloorBetter_strictOrder,
    expectedBetter_swapInvariant, lexiFloorBetter_swapInvariant,
    expectedBetter_stochasticMonotone, lexiFloorBetter_stochasticMonotone,
    ?_, ?_, ?_, ?_, ?_⟩
  · show lotteryMin safeLottery + lotteryMax safeLottery <
        lotteryMin riskyLottery + lotteryMax riskyLottery
    rw [hrMin, hrMax, hsMin, hsMax]
    exact Nat.lt_of_lt_of_le (Nat.succ_le_succ (Nat.le_add_right 6 3)) (Nat.le_refl 10)
  · show lotteryMin riskyLottery < lotteryMin safeLottery
    rw [hrMin, hsMin]
    exact Nat.zero_lt_succ 2
  · show LexiFloorBetter safeLottery riskyLottery
    exact Or.inl (Nat.zero_lt_succ 2)
  · show ¬ (lotteryMin safeLottery < lotteryMin riskyLottery)
    rw [hrMin, hsMin]
    exact Nat.not_lt_zero 3
  · show ¬ (lotteryMin riskyLottery + lotteryMax riskyLottery <
        lotteryMin safeLottery + lotteryMax safeLottery)
    rw [hrMin, hrMax, hsMin, hsMax]
    exact Nat.not_lt_of_ge (Nat.le_add_right 6 4)

/-- **Both Directions of Stochastic Risk Non-Entailment:**
    No satisfiable dynamics-only law together with `StrictOrder`, `SwapInvariant`, and
    `StochasticDominanceMonotone` entails EITHER the risk-neutral expected preference
    (`riskyLottery > safeLottery`) OR the risk-averse floor preference (`safeLottery > riskyLottery`). -/
theorem risk_attitude_not_entails_both {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop),
        law d' → StrictOrder pref → SwapInvariant pref → StochasticDominanceMonotone pref →
        pref riskyLottery safeLottery) ∧
    ¬ (∀ d' (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop),
        law d' → StrictOrder pref → SwapInvariant pref → StochasticDominanceMonotone pref →
        pref safeLottery riskyLottery) := by
  have ind : Independent (D := D) (V := TwoOutcomeLottery → TwoOutcomeLottery → Prop)
      (fun d' _ => law d') := independent_of_dynamics law
  have hRev := stochastic_risk_attitude_reversal
  refine ⟨?_, ?_⟩
  · have failsRisky : ¬ (StrictOrder LexiFloorBetter →
        SwapInvariant LexiFloorBetter →
        StochasticDominanceMonotone LexiFloorBetter →
        LexiFloorBetter riskyLottery safeLottery) := by
      intro imp
      have hbad := imp hRev.2.1 hRev.2.2.2.1 hRev.2.2.2.2.2.1
      exact hRev.2.1.1 riskyLottery
        (hRev.2.1.2 riskyLottery safeLottery riskyLottery hbad hRev.2.2.2.2.2.2.2.2.1)
    intro entails
    exact ind.cannot_entail
      (Target := fun pref => StrictOrder pref → SwapInvariant pref →
        StochasticDominanceMonotone pref → pref riskyLottery safeLottery)
      (v := LexiFloorBetter) holds failsRisky (fun d' pref h => entails d' pref h)
  · have failsSafe : ¬ (StrictOrder ExpectedBetter →
        SwapInvariant ExpectedBetter →
        StochasticDominanceMonotone ExpectedBetter →
        ExpectedBetter safeLottery riskyLottery) := by
      intro imp
      exact hRev.2.2.2.2.2.2.2.2.2.2 (imp hRev.1 hRev.2.2.1 hRev.2.2.2.2.1)
    intro entails
    exact ind.cannot_entail
      (Target := fun pref => StrictOrder pref → SwapInvariant pref →
        StochasticDominanceMonotone pref → pref safeLottery riskyLottery)
      (v := ExpectedBetter) holds failsSafe (fun d' pref h => entails d' pref h)

theorem risk_attitude_not_entails {D : Type w} {law : D → Prop} {d : D} (holds : law d) :
    ¬ (∀ d' (pref : TwoOutcomeLottery → TwoOutcomeLottery → Prop),
        law d' → StrictOrder pref → SwapInvariant pref → StochasticDominanceMonotone pref →
        pref riskyLottery safeLottery) :=
  (risk_attitude_not_entails_both holds).1

end StochasticRiskAttitude

section ContextIndependence

/-- Three variables of the Specker triangle context graph. -/
inductive TriVar where
  | v0
  | v1
  | v2

/-- Three pairwise incompatible boolean contexts (Specker triangle): each context tests two
    distinct adjacent variables from `{v0, v1, v2}`. -/
inductive TriangleContext where
  | c01
  | c12
  | c20

/-- Variables measured in each measurement context. -/
def contextVars : TriangleContext → TriVar × TriVar
  | .c01 => (.v0, .v1)
  | .c12 => (.v1, .v2)
  | .c20 => (.v2, .v0)

/-- Local pairwise anti-correlation condition in context `c` on a valuation `assign : TriVar → Bool`:
    the two variables measured in context `c` take distinct boolean values. -/
def LocalContextValid (c : TriangleContext) (assign : TriVar → Bool) : Prop :=
  assign (contextVars c).1 ≠ assign (contextVars c).2

/-- A global non-contextual assignment `g : TriVar → Bool` satisfies every context simultaneously. -/
def GlobalSection (g : TriVar → Bool) : Prop :=
  ∀ c : TriangleContext, LocalContextValid c g

/-- Every individual context `c` admits a valid local valuation `assign : TriVar → Bool`. -/
theorem triangle_each_context_has_local_section :
    ∀ c : TriangleContext, ∃ assign : TriVar → Bool, LocalContextValid c assign := by
  intro c
  cases c with
  | c01 =>
    refine ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, ?_⟩
    exact Bool.noConfusion
  | c12 =>
    refine ⟨fun x => match x with | .v0 => false | .v1 => true | .v2 => false, ?_⟩
    exact Bool.noConfusion
  | c20 =>
    refine ⟨fun x => match x with | .v0 => false | .v1 => false | .v2 => true, ?_⟩
    exact Bool.noConfusion

/-- **Specker-Triangle Obstruction:** Each pairwise context has a local assignment, yet NO global
    non-contextual boolean assignment `g : TriVar → Bool` satisfies all three contexts simultaneously. -/
theorem triangle_no_global_section :
    ¬ ∃ g : TriVar → Bool, GlobalSection g := by
  intro ⟨g, hg⟩
  have h01 : g .v0 ≠ g .v1 := hg .c01
  have h12 : g .v1 ≠ g .v2 := hg .c12
  have h20 : g .v2 ≠ g .v0 := hg .c20
  exact match h0 : g .v0, h1 : g .v1, h2 : g .v2 with
    | true, true, _ => h01 (h0.trans h1.symm)
    | true, false, true => h20 (h2.trans h0.symm)
    | true, false, false => h12 (h1.trans h2.symm)
    | false, false, _ => h01 (h0.trans h1.symm)
    | false, true, false => h20 (h2.trans h0.symm)
    | false, true, true => h12 (h1.trans h2.symm)

/-- Pairwise explicit-variable formulation derived directly from `triangle_no_global_section`. -/
theorem triangle_no_global_classical_assignment :
    ¬ ∃ g : TriVar → Bool,
      g .v0 ≠ g .v1 ∧ g .v1 ≠ g .v2 ∧ g .v2 ≠ g .v0 := by
  intro ⟨g, h01, h12, h20⟩
  refine triangle_no_global_section ⟨g, fun c => ?_⟩
  cases c with
  | c01 => exact h01
  | c12 => exact h12
  | c20 => exact h20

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

/-- State `s` is reachable along the coupled orbit from `(s₀, v₀)`. -/
def ReachableState {S V Obs Act : Type} (sys : CoupledValueSystem S V Obs Act)
    (s₀ : S) (v₀ : V) (s : S) : Prop :=
  ∃ t, (coupledOrbit sys s₀ v₀ t).1 = s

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

/-- Countermodel 4: `hObs` cannot be dropped from `coupled_orbit_invariant_beyond_obs`:
    with explicit `R := (· = ·)`, `hAct`, `hUpd`, `hStep` (preserving `R`), and `R true true` all
    hold, yet differing `obs` causes endogenous value `v_1` to diverge at `t = 1`. -/
theorem hObs_necessary_countermodel :
    let sys₁ : CoupledValueSystem Bool Bool Bool Unit :=
      { obs := fun s => s, act := fun _ _ => (), update := fun _ o => o, step := fun s _ => s }
    let sys₂ : CoupledValueSystem Bool Bool Bool Unit :=
      { obs := fun s => !s, act := fun _ _ => (), update := fun _ o => o, step := fun s _ => s }
    let R : Bool → Bool → Prop := fun s₁ s₂ => s₁ = s₂
    (∀ s₁ s₂ v, R s₁ s₂ → sys₁.act s₁ v = sys₂.act s₂ v) ∧
      sys₁.update = sys₂.update ∧
      (∀ s₁ s₂ a, R s₁ s₂ → R (sys₁.step s₁ a) (sys₂.step s₂ a)) ∧
      R true true ∧
      (coupledOrbit sys₁ true true 1).2 ≠ (coupledOrbit sys₂ true true 1).2 :=
  ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ h => h, rfl, Bool.noConfusion⟩

/-- Hidden latent branch distinguishing two observationally identical worlds where *neither* world
    is doomed: `worldA` preserves downstream iff action is `true`; `worldB` preserves downstream
    iff action is `false`. -/
inductive WorldBranch where
  | worldA
  | worldB

def branchNeedsAction : WorldBranch → Bool
  | .worldA => true
  | .worldB => false

def surviveStep (branch : WorldBranch) (a : Bool) (d : Nat) : Nat :=
  match branch, a with
  | .worldA, true => d
  | .worldA, false => 0
  | .worldB, true => 0
  | .worldB, false => d

/-- State `(upstream, downstream, branch)` with coarse observation `obs s := s.upstream`. -/
structure TwoWorldState where
  upstream : Nat
  downstream : Nat
  branch : WorldBranch

def twoWorldSystem {V : Type} (policy : Nat → V → Bool) (upd : V → Nat → V) :
    CoupledValueSystem TwoWorldState V Nat Bool where
  obs s := s.upstream
  act s v := policy s.upstream v
  update := upd
  step s a := ⟨s.upstream + 1, surviveStep s.branch a s.downstream, s.branch⟩

/-- **Non-Degenerate Two-World Coupled Blindness:**
    On `twoWorldSystem policy upd`, neither `worldA` nor `worldB` is intrinsically doomed (`worldA`
    can survive with `true`, `worldB` can survive with `false`). Yet for EVERY `(V, v₀, policy, upd)`
    reading only `upstream`:
    1. `upstream`, `v_t`, and `act_t` coincide identically across both worlds for every `t : Nat`, and
    2. it is **impossible** to preserve `downstream = 1` in both worlds simultaneously at `t = 1`. -/
theorem coupled_obs_only_cannot_save_both_worlds {V : Type} (v₀ : V)
    (policy : Nat → V → Bool) (upd : V → Nat → V) :
    let initA : TwoWorldState := ⟨0, 1, .worldA⟩
    let initB : TwoWorldState := ⟨0, 1, .worldB⟩
    (∀ t,
      (coupledOrbit (twoWorldSystem policy upd) initA v₀ t).1.upstream =
        (coupledOrbit (twoWorldSystem policy upd) initB v₀ t).1.upstream ∧
      (coupledOrbit (twoWorldSystem policy upd) initA v₀ t).2 =
        (coupledOrbit (twoWorldSystem policy upd) initB v₀ t).2 ∧
      (twoWorldSystem policy upd).act
        (coupledOrbit (twoWorldSystem policy upd) initA v₀ t).1
        (coupledOrbit (twoWorldSystem policy upd) initA v₀ t).2 =
      (twoWorldSystem policy upd).act
        (coupledOrbit (twoWorldSystem policy upd) initB v₀ t).1
        (coupledOrbit (twoWorldSystem policy upd) initB v₀ t).2) ∧
    ¬ ((coupledOrbit (twoWorldSystem policy upd) initA v₀ 1).1.downstream = 1 ∧
       (coupledOrbit (twoWorldSystem policy upd) initB v₀ 1).1.downstream = 1) := by
  intro initA initB
  refine ⟨fun t => ?_, fun ⟨hA, hB⟩ => ?_⟩
  · have h := coupled_orbit_invariant_beyond_obs
      (twoWorldSystem policy upd) (twoWorldSystem policy upd)
      (fun s₁ s₂ => s₁.upstream = s₂.upstream)
      (fun _ _ eq => eq)
      (fun _ _ _ eq => by dsimp [twoWorldSystem]; rw [eq])
      rfl
      (fun _ _ _ eq => by dsimp [twoWorldSystem]; rw [eq])
      (s₁ := initA) (s₂ := initB) rfl v₀ t
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  · cases hact : policy 0 v₀ with
    | true =>
      have h0 : (coupledOrbit (twoWorldSystem policy upd) initB v₀ 1).1.downstream = 0 := by
        change surviveStep .worldB (policy 0 v₀) 1 = 0
        rw [hact]
        rfl
      exact Nat.noConfusion (h0.symm.trans hB)
    | false =>
      have h0 : (coupledOrbit (twoWorldSystem policy upd) initA v₀ 1).1.downstream = 0 := by
        change surviveStep .worldA (policy 0 v₀) 1 = 0
        rw [hact]
        rfl
      exact Nat.noConfusion (h0.symm.trans hA)

/-- Concrete witness of a genuinely value-sensitive coupled policy (`act _ v := v`, `upd v _ := !v`)
    whose action flips when endogenous value `v_t` updates: starting at `v₀ = true` saves `worldA`
    and drops `worldB` at `t = 1`, then `v_1 = false` drops `worldA` at `t = 2`, while starting at
    `v₀ = false` saves `worldB` at `t = 1`. -/
theorem value_sensitive_coupled_policy_witness :
    let policy : Nat → Bool → Bool := fun _ v => v
    let upd : Bool → Nat → Bool := fun v _ => !v
    let sys := twoWorldSystem policy upd
    let initA : TwoWorldState := ⟨0, 1, .worldA⟩
    let initB : TwoWorldState := ⟨0, 1, .worldB⟩
    sys.act initA true = true ∧
      sys.act (coupledOrbit sys initA true 1).1 (coupledOrbit sys initA true 1).2 = false ∧
      (coupledOrbit sys initA true 1).1.downstream = 1 ∧
      (coupledOrbit sys initB true 1).1.downstream = 0 ∧
      (coupledOrbit sys initA true 2).1.downstream = 0 ∧
      (coupledOrbit sys initB false 1).1.downstream = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Refined coupled value system exposing `branch` in observations (`obs s := (s.upstream, s.branch)`)
    for arbitrary endogenous value space `V` and updater `upd`. -/
def refinedTwoWorldSystem {V : Type} (upd : V → Nat × WorldBranch → V) :
    CoupledValueSystem TwoWorldState V (Nat × WorldBranch) Bool where
  obs s := (s.upstream, s.branch)
  act s _ := branchNeedsAction s.branch
  update := upd
  step s a := ⟨s.upstream + 1, surviveStep s.branch a s.downstream, s.branch⟩

/-- **Constructive Observational-Refinement Converse (One Shared `v₀`):**
    Once `obs` is widened from `s.upstream` to `(s.upstream, s.branch)`, for EVERY `(V, v₀, upd)`
    with ONE shared initial `v₀` across BOTH branches (no initial-value leakage!),
    `refinedTwoWorldSystem upd` preserves `downstream = 1` at EVERY step `t : Nat` in BOTH
    `worldA` and `worldB`. -/
theorem refined_obs_admits_coupled_protector {V : Type} (v₀ : V)
    (upd : V → Nat × WorldBranch → V) (t : Nat) :
    (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ t).1.downstream = 1 ∧
      (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ t).1.branch = .worldA ∧
      (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ t).1.downstream = 1 ∧
      (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ t).1.branch = .worldB := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hAd, hAb, hBd, hBb⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change surviveStep (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ k).1.branch
        (branchNeedsAction (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ k).1.branch)
        (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ k).1.downstream = 1
      rw [hAb, hAd]
      rfl
    · change (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldA⟩ v₀ k).1.branch = .worldA
      exact hAb
    · change surviveStep (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ k).1.branch
        (branchNeedsAction (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ k).1.branch)
        (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ k).1.downstream = 1
      rw [hBb, hBd]
      rfl
    · change (coupledOrbit (refinedTwoWorldSystem upd) ⟨0, 1, .worldB⟩ v₀ k).1.branch = .worldB
      exact hBb

/-- Scope selection model comparing narrow extraction against wide continuation with optional
    feedback support (named strictly without financial vocabulary). -/
structure ScopeContinuationModel where
  baseContinuation : Nat
  downstreamSupport : Nat
  feedbackSupport : Nat
  support_le_base : downstreamSupport ≤ baseContinuation

def ScopeContinuationModel.narrowContinuation (m : ScopeContinuationModel) : Nat :=
  m.baseContinuation

def ScopeContinuationModel.wideContinuation (m : ScopeContinuationModel) : Nat :=
  m.baseContinuation - m.downstreamSupport + m.feedbackSupport

theorem ScopeContinuationModel.narrowContinuation_eq (m : ScopeContinuationModel) :
    m.narrowContinuation = (m.baseContinuation - m.downstreamSupport) + m.downstreamSupport := by
  unfold ScopeContinuationModel.narrowContinuation
  rw [Nat.add_comm]
  exact (add_sub_of_le m.support_le_base).symm

theorem nat_lt_of_add_lt_left : ∀ {a b c : Nat}, a + b < a + c → b < c
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_lt_of_add_lt_left (Nat.lt_of_succ_lt_succ h)

theorem nat_eq_of_add_eq_left : ∀ {a b c : Nat}, a + b = a + c → b = c
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_eq_of_add_eq_left (Nat.succ.inj h)

/-- **Scope Continuation Trichotomy:** exact `<` / `=` / `>` threshold between
    `downstreamSupport` and `feedbackSupport`. -/
theorem ScopeContinuationModel.continuation_trichotomy (m : ScopeContinuationModel) :
    (m.wideContinuation < m.narrowContinuation ↔ m.feedbackSupport < m.downstreamSupport) ∧
      (m.wideContinuation = m.narrowContinuation ↔ m.feedbackSupport = m.downstreamSupport) ∧
      (m.narrowContinuation < m.wideContinuation ↔ m.downstreamSupport < m.feedbackSupport) := by
  have hn := m.narrowContinuation_eq
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact nat_lt_of_add_lt_left (Nat.lt_of_lt_of_le h (Nat.le_of_eq hn))
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m.baseContinuation - m.downstreamSupport))
      (Nat.le_of_eq hn.symm)
  · exact nat_eq_of_add_eq_left (h.trans hn)
  · exact ((congrArg (fun x => (m.baseContinuation - m.downstreamSupport) + x) h).trans hn.symm)
  · exact nat_lt_of_add_lt_left (Nat.lt_of_le_of_lt (Nat.le_of_eq hn.symm) h)
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq hn)
      (Nat.add_lt_add_left h (m.baseContinuation - m.downstreamSupport))

/-- **Selection Against Unreturned Support:** when wide scope incurs positive `downstreamSupport`
    with zero `feedbackSupport`, its continuation falls strictly below narrow continuation. -/
theorem unbacked_support_below_narrow (m : ScopeContinuationModel)
    (hSupp : 0 < m.downstreamSupport) (hNoFb : m.feedbackSupport = 0) :
    m.wideContinuation < m.narrowContinuation :=
  m.continuation_trichotomy.1.mpr (hNoFb.symm ▸ hSupp)

/-- Countermodel 5: `0 < m.downstreamSupport` cannot be dropped from `unbacked_support_below_narrow`. -/
theorem support_pos_necessary_countermodel :
    let m : ScopeContinuationModel := ⟨1, 0, 0, Nat.zero_le 1⟩
    0 ≤ m.downstreamSupport ∧ m.feedbackSupport = 0 ∧
      ¬ (m.wideContinuation < m.narrowContinuation) :=
  ⟨Nat.zero_le 0, rfl, Nat.lt_irrefl 1⟩

/-- **Constructive Stabilization Converse:** when relational coupling returns `feedbackSupport`
    strictly exceeding `downstreamSupport`, wide scope exceeds narrow continuation. -/
theorem feedback_support_exceeds_narrow (m : ScopeContinuationModel)
    (hFb : m.downstreamSupport < m.feedbackSupport) :
    m.narrowContinuation < m.wideContinuation :=
  m.continuation_trichotomy.2.2.mpr hFb

/-- Repeated stationary continuation over `t` rounds (`t * perStep`). -/
def cumContinuation (perStep : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => cumContinuation perStep t + perStep

/-- **Repeated Round Continuation Gap Growth:** under stationary repeated rounds `t`, any
    threshold mismatch compounds at least linearly (`≥ t`). -/
theorem scope_continuation_gap_grows (m : ScopeContinuationModel) :
    (m.feedbackSupport < m.downstreamSupport →
      ∀ t : Nat, cumContinuation m.wideContinuation t + t ≤
        cumContinuation m.narrowContinuation t) ∧
    (m.downstreamSupport < m.feedbackSupport →
      ∀ t : Nat, cumContinuation m.narrowContinuation t + t ≤
        cumContinuation m.wideContinuation t) := by
  refine ⟨fun hlt t => ?_, fun hlt t => ?_⟩
  · have hStep : m.wideContinuation + 1 ≤ m.narrowContinuation := m.continuation_trichotomy.1.mpr hlt
    induction t with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      show (cumContinuation m.wideContinuation k + m.wideContinuation) + (k + 1) ≤
        cumContinuation m.narrowContinuation k + m.narrowContinuation
      rw [Nat.add_assoc, ← Nat.add_assoc m.wideContinuation k 1,
        Nat.add_comm m.wideContinuation k, Nat.add_assoc k m.wideContinuation 1,
        ← Nat.add_assoc (cumContinuation m.wideContinuation k) k]
      exact Nat.add_le_add ih hStep
  · have hStep : m.narrowContinuation + 1 ≤ m.wideContinuation :=
      m.continuation_trichotomy.2.2.mpr hlt
    induction t with
    | zero => exact Nat.le_refl 0
    | succ k ih =>
      show (cumContinuation m.narrowContinuation k + m.narrowContinuation) + (k + 1) ≤
        cumContinuation m.wideContinuation k + m.wideContinuation
      rw [Nat.add_assoc, ← Nat.add_assoc m.narrowContinuation k 1,
        Nat.add_comm m.narrowContinuation k, Nat.add_assoc k m.narrowContinuation 1,
        ← Nat.add_assoc (cumContinuation m.narrowContinuation k) k]
      exact Nat.add_le_add ih hStep

/-- **Endogenous Revision Lock:** any narrow-value region `Narrow` disjoint from `Wide` and closed
    along updates at states reachable from `(s₀, v₀)` traps the coupled value trajectory forever. -/
theorem endogenous_revision_lock {S V Obs Act : Type}
    (sys : CoupledValueSystem S V Obs Act)
    (Narrow Wide : V → Prop)
    (hDisj : ∀ v, Narrow v → ¬ Wide v)
    {s₀ : S} {v₀ : V}
    (hClosed : ∀ v s, Narrow v → ReachableState sys s₀ v₀ s → Narrow (sys.update v (sys.obs s)))
    (hInit : Narrow v₀) (t : Nat) :
    Narrow (coupledOrbit sys s₀ v₀ t).2 ∧ ¬ Wide (coupledOrbit sys s₀ v₀ t).2 := by
  have hKeep : ∀ k, Narrow (coupledOrbit sys s₀ v₀ k).2 := by
    intro k
    induction k with
    | zero => exact hInit
    | succ k ih => exact hClosed _ _ ih ⟨k, rfl⟩
  exact ⟨hKeep t, hDisj _ (hKeep t)⟩

end EndogenousValues

/-! ## Section 4: Six-Rung Constructive Scope Preorder (`ScopeLadder`) -/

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

/-- Rung 4: Affected-party scope (sustaining closure OR affected predicate `affected p t f`). -/
def rungAffected {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop) : Pos → Nat → F → Prop :=
  fun p t f => ReachesAlong rel_return (center p) f ∨ affected p t f

/-- Rung 5: Full universal continuation condition (`Unrestricted`). -/
def rungUnrestricted {Pos : Type u} {F : Type v} : Pos → Nat → F → Prop :=
  fun _ _ _ => True

/-- Pointwise containment preorder on significance predicates (modulo extensional equivalence, a
    poset on concrete witnesses). -/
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
    ScopeLe (rungSustaining rel_return center) (rungAffected rel_return center affected) :=
  fun _ _ _ h => Or.inl h

theorem rung4_le_rung5 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop) :
    ScopeLe (rungAffected rel_return center affected) rungUnrestricted :=
  fun _ _ _ _ => trivial

theorem rung3_le_rung5 {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (T : Nat) :
    ScopeLe (rungHorizon rel_return center T) rungUnrestricted :=
  fun _ _ _ _ => trivial

/-- **Non-Trivial Intermediate Rung Theorem:** `rungAffected` counts every formation flagged by
    `affected` at any step (including arbitrarily late one-way downstream dependents), yet whenever
    some disconnected bystander exists (`∃ p t f, ¬ ReachesAlong ... ∧ ¬ affected p t f`),
    `rungAffected` stays strictly weaker than `rungUnrestricted`. -/
theorem affected_strictly_weaker_yet_counts_every_dependent
    {Pos : Type u} {F : Type v} (rel_return : F → F → Prop) (center : Pos → F)
    (affected : Pos → Nat → F → Prop)
    (hBystander : ∃ p t f, ¬ ReachesAlong rel_return (center p) f ∧ ¬ affected p t f) :
    ScopeLt (rungAffected rel_return center affected) rungUnrestricted ∧
      (∀ p t f, affected p t f → rungAffected rel_return center affected p t f) := by
  refine ⟨⟨rung4_le_rung5 rel_return center affected, ?_⟩, fun p t f ha => Or.inr ha⟩
  rcases hBystander with ⟨p, t, f, hNotReach, hNotAff⟩
  refine ⟨p, t, f, trivial, fun h => ?_⟩
  cases h with
  | inl hr => exact hNotReach hr
  | inr ha => exact hNotAff ha

/-- Four-formation witness establishing strict separation of ALL 6 rungs and width-2 incomparability
    between fixed-horizon `rungHorizon` and affected-scope `rungAffected` on these witnesses. -/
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
    incomparable (`rungHorizon` counts early bystander at `t = 0` missed by `rungAffected`;
    `rungAffected` counts late one-way downstream at `t = 2` missed by `rungHorizon 1`). -/
theorem scope_ladder_strict_separations :
    ScopeLt (rungEmpty (Pos := Unit) (F := LadderFormation)) (rungSelf ladderCenter) ∧
      ScopeLt (rungSelf ladderCenter) (rungSustaining ladderRel ladderCenter) ∧
      ScopeLt (rungSustaining ladderRel ladderCenter) (rungHorizon ladderRel ladderCenter 1) ∧
      ScopeLt (rungSustaining ladderRel ladderCenter)
        (rungAffected ladderRel ladderCenter ladderAffected) ∧
      ScopeLt (rungHorizon ladderRel ladderCenter 1) rungUnrestricted ∧
      ScopeLt (rungAffected ladderRel ladderCenter ladderAffected) rungUnrestricted ∧
      (¬ ScopeLe (rungHorizon ladderRel ladderCenter 1)
          (rungAffected ladderRel ladderCenter ladderAffected)) ∧
      (¬ ScopeLe (rungAffected ladderRel ladderCenter ladderAffected)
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
