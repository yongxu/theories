import Becoming.Runs
import Becoming.TypicalRuns
import Becoming.ConleyResolution
import Becoming.ConleyListed
import Becoming.LobDerivability
import Becoming.Equilibria
import Becoming.OpenGames
import Becoming.OpenGamesOneShot
import Becoming.CircleAggregation
import Becoming.GridFixedPoint
import Becoming.SchemeFamily
import Becoming.SchemeUniversal
import Becoming.DescriptionPairing
import Becoming.UnitsOfSelection
import Becoming.GroupReturns
import Becoming.GroupMixing
import Becoming.PooledSelection
import Becoming.SampledGenerations
import Becoming.SampledFixation
import Becoming.Drift
import Becoming.ShareMixing
import Becoming.RuinAndTime
import Becoming.BalancedRuin
import Becoming.KeptAllAlong
import Becoming.FixedShareReading
import Becoming.PassingOn
import Becoming.ConditionalWeights
import Becoming.JudgingTogether
import Becoming.CascadeError
import Becoming.VotedElimination
import Becoming.PooledDraws
import Becoming.NoFreeSearch
import Becoming.InternalModel
import Becoming.PairForgiveness
import Becoming.ReadingLoop
import Becoming.SharedCodes
import Becoming.TreeWeb
import Becoming.ArrowAggregation

/-!
# Domain instance bridges onto the base spine (`Becoming.ConnectivityInstances`)

This module realizes the record-backing domain theorems on the shared `Becoming` base vocabulary
(`Generative.Process`, `Becoming.Frame`, `Becoming.Run`, `Becoming.Reach`, `Becoming.Flow`,
`Becoming.World`, `Becoming.Law.process`, `Becoming.Law.run`, and `Becoming.TypicalRuns.Records`).
All declarations are public, axiom-free, and stated in `Init`-only Lean.
-/

namespace Becoming.ConnectivityInstances

open Becoming

universe u v w

/-! ## Shared Spine Helpers -/

/-- Any listing of `n`-step runs of free branching gives the same mass as `Typicality.courses n`. -/
theorem mass_records {n : Nat} {l : List (List Bool)} (listed : TypicalRuns.Records n l)
    (w : List Bool → Nat) (e : List Bool → Bool) :
    Becoming.mass l w e = Becoming.mass (Typicality.courses n) w e :=
  (ConditionalWeights.mass_eq_total w e l).trans
    ((TypicalRuns.total_listing listed (TypicalRuns.courses_records n)
      (fun x => if e x = true then w x else 0)).trans
      (ConditionalWeights.mass_eq_total w e (Typicality.courses n)).symm)

/-- Any listing of `n`-step runs of free branching gives the same share as `Typicality.courses n`. -/
theorem share_records {n : Nat} {l : List (List Bool)} (listed : TypicalRuns.Records n l)
    (w : List Bool → Nat) (e : List Bool → Bool) :
    ConditionalWeights.share l w e = ConditionalWeights.share (Typicality.courses n) w e :=
  congr (congrArg ConditionalWeights.Share.mk (mass_records listed w e))
    (mass_records listed w (fun _ => true))

/-- A generational family realized as a base `Flow`: present members, amount taken, offspring given. -/
def generationsFlow {α C : Type} (G : SelectionTerm.Generations α) : Flow α C :=
  ⟨G.family, fun t p _ => G.amount t p, fun t p _ => G.offspringNumber t p⟩

/-- Stepwise evaluation of scheme member `e` on input `w` as a run of `everyStep`. -/
def evalRun (e w : Nat) : Run (everyStep (Option Nat) Unit) :=
  ⟨fun fuel => SchemeFamily.scheme e w fuel, fun _ => (), fun _ => trivial⟩

/-- Step relation for cyclic `Near n` updates as a base `Generative.Process`. -/
def nearProcess (n : Nat) : Generative.Process Nat Unit :=
  ⟨fun u _ v => CircleAggregation.Near n u v⟩

/-- Stepwise sequence of aggregation rules across profiles as a run of `everyStep`. -/
def ruleRun {V A : Type} (F : ArrowAggregation.Rule V A) (hist : Nat → ArrowAggregation.Profile V A) :
    Run (everyStep (ArrowAggregation.WO A) Unit) :=
  ⟨fun t => F (hist t), fun _ => (), fun _ => trivial⟩

/-! ## Conley Resolution and Listed Separation -/

/-- Reachability bitmask bound for any decidable step graph `edge` realizing a `Generative.Process`. -/
theorem conleyResolution_reachCode_lt_pow {S : Type u} {A : Type v} [DecidableEq S]
    (P : Generative.Process S A) (all : List S) (edge : S → S → Bool)
    (_decides : ∀ s t, edge s t = true ↔ ∃ a, P.step s a t) (x : S) :
    ConleyResolution.reachCode all edge x < 2 ^ all.length :=
  ConleyResolution.reachCode_lt_pow (all := all) (edge := edge) x

/-- Listed minimal positive distance on the configuration space of a `Generative.Process`. -/
theorem conleyListed_listed_resolution {S : Type u} {A : Type v} {V : Type v}
    (_P : Generative.Process S A) {M : Viability.OrderedScale V} (ord : ConleyListed.TotalOrder M)
    {d : S → S → V} {all : List S} (every : ∀ x, x ∈ all)
    (nonneg : ∀ x y, M.le M.zero (d x y)) (separates : ∀ x y, M.le (d x y) M.zero → x = y)
    (positive : ∃ e, ConleyListed.Strict M M.zero e) :
    ∃ ε, ConleyListed.Isolates M d ε ∧ ((∃ x y, d x y = ε) ∨ ∀ x y, d x y = M.zero) ∧
      ∀ x y, ConleyListed.Strict M M.zero (d x y) → M.le ε (d x y) :=
  ConleyListed.listed_resolution (M := M) ord every nonneg separates positive

/-! ## Lob Derivability on Process Reachability -/

/-- The reachability modality `Kernel.Modal.Box (Reach P)` satisfies Lob derivability conditions. -/
theorem lobDerivability_reach_frame {S : Type u} {A : Type v} (P : Generative.Process S A) :
    LobDerivability.Derivability (fun (a b : S → Prop) x => a x → b x)
      (Kernel.Modal.Box (Reach P)) (fun a => ∀ x, a x) :=
  LobDerivability.frame_derivability_iff.mpr fun _ _ _ => Reach.trans

/-- Lob's trust equivalence instantiated on `Kernel.Modal.Box (Reach P)` for any `Generative.Process`. -/
theorem lobDerivability_reach_trust {S : Type u} {A : Type v} (P : Generative.Process S A)
    {Q ψ : S → Prop}
    (unfold : ∀ x, ψ x → Kernel.Modal.Box (Reach P) ψ x → Q x)
    (fold : ∀ x, (Kernel.Modal.Box (Reach P) ψ x → Q x) → ψ x) :
    (∀ x, Kernel.Modal.Box (Reach P) Q x → Q x) ↔ ∀ x, Q x :=
  LobDerivability.trust_iff_proved (lobDerivability_reach_frame P) unfold fold

/-! ## Equilibria on Deterministic Runs -/

/-- A bounded generalized ordinal potential brings any deterministic `Law.run next` to equilibrium. -/
theorem equilibria_comes_to_equilibrium {I P : Type} {dev better : I → P → P → Prop}
    {Φ : P → Nat} {next : P → P} (pot : Equilibria.GenOrdinalPotential dev better Φ)
    (br : Equilibria.BetterResponse dev better next) {B : Nat} (bounded : ∀ p, Φ p ≤ B)
    (r : Run (Law.process next)) :
    Equilibria.Equilibrium dev better (r.state (B + 1)) := by
  rw [Branching.law_run_state r (B + 1)]
  exact Equilibria.comes_to_equilibrium pot br bounded (r.state 0)

/-- Strictly improving steps along any run `Run P'` bound the run's length by `B - Φ (r.state 0)`. -/
theorem equilibria_improvements_le {I P A : Type} {dev better : I → P → P → Prop}
    {Φ : P → Nat} (pot : Equilibria.GenOrdinalPotential dev better Φ) {B : Nat}
    (bounded : ∀ p, Φ p ≤ B) (P' : Generative.Process P A) (r : Run P') {L : Nat}
    (strict : ∀ k, k < L → Equilibria.Improves dev better (r.state k) (r.state (k + 1))) :
    Φ (r.state 0) + L ≤ B :=
  Equilibria.improvements_le pot bounded r.state strict

/-- An equilibrium exists on any listed non-empty state space of a `Generative.Process`. -/
theorem equilibria_exists_of_listed {I P A : Type} {dev better : I → P → P → Prop}
    {Φ : P → Nat} (pot : Equilibria.GenOrdinalPotential dev better Φ)
    (P' : Generative.Process P A) (r : Run P') (rest : List P)
    (every : ∀ p, p ∈ r.state 0 :: rest) :
    ∃ p, Equilibria.Equilibrium dev better p :=
  Equilibria.exists_equilibrium_of_listed pot (r.state 0) rest every

/-- Generalized ordinal potential existence on a listed `Generative.Process` state space equals acyclicity. -/
theorem equilibria_potential_iff_acyclic {I P A : Type} {dev better : I → P → P → Prop}
    (P' : Generative.Process P A) (r : Run P') (rest : List P)
    (every : ∀ p, p ∈ r.state 0 :: rest) {imp : P → P → Bool}
    (decides : ∀ p q, imp p q = true ↔ Equilibria.Improves dev better p q) :
    (∃ Φ, Equilibria.GenOrdinalPotential dev better Φ) ↔ ¬ Equilibria.ImprovementCycle dev better :=
  Equilibria.potential_iff_acyclic (l := r.state 0 :: rest) every decides

/-- Exact potential on the grid `Process` corresponds to flat cell differences. -/
theorem equilibria_exact_potential_iff_flat {A : Type} (P' : Generative.Process (Nat × Nat) A)
    (_r : Run P') {N : Nat} {pay₁ pay₂ : Nat → Nat → Nat} :
    (∃ Φ, Equilibria.ExactPotential (Equilibria.gridDev N) (Equilibria.twoUtility pay₁ pay₂) Φ) ↔
      CircleAggregation.Flat N (Equilibria.firstGain pay₁) (Equilibria.secondGain pay₂) :=
  Equilibria.exact_potential_iff_flat

/-- Local search along a `Law.run next` agrees with single-chooser better-response dynamics. -/
theorem equilibria_localSearch_iff_betterResponse {P : Type} {near : P → P → Prop}
    {reward : P → Nat} {next : P → P} (_r : Run (Law.process next)) :
    Training.LocalSearch near reward next ↔
      Equilibria.BetterResponse (fun (_ : Unit) => near) (Equilibria.byUtility (fun _ => reward)) next :=
  Equilibria.localSearch_iff_betterResponse

/-- Equilibrium at `r.state 0` of a `Run` equals frontier satisfaction in every role. -/
theorem equilibria_equilibrium_iff_frontier {I P A : Type} {dev better : I → P → P → Prop}
    (refl : ∀ i p, dev i p p) (P' : Generative.Process P A) (r : Run P') :
    Equilibria.Equilibrium dev better (r.state 0) ↔
      ∀ i, Requirement.Frontier (dev i (r.state 0)) (better i) (r.state 0) :=
  Equilibria.equilibrium_iff_frontier refl

/-! ## Open Games on Strategy Runs -/

/-- Every finite perfect-information game term admits a constant equilibrium strategy run. -/
theorem openGames_perfect_exists {X S Y R : Type} (t : OpenGames.PITerm X S Y R) (k : Y → R) :
    ∃ r : Run (everyStep t.eval.Strat Unit), ∀ x n, t.eval.Equil x k (r.state n) :=
  match OpenGames.PITerm.perfect_exists t k with
  | ⟨σ, eqσ⟩ => ⟨⟨fun _ => σ, fun _ => (), fun _ => trivial⟩, fun x _ => eqσ x⟩

/-- Sequential perfect equilibrium implies sequential equilibrium at any strategy run state. -/
theorem openGames_seqPerfect_equil_imp_seq {X S Y R Z Q : Type}
    {G : OpenGames.OpenGame X S Y R} {H : OpenGames.OpenGame Y R Z Q}
    {x : X} {k : Z → Q} (r : Run (everyStep (G.Strat × H.Strat) Unit))
    (h : (OpenGames.seqPerfect G H).Equil x k (r.state 0)) :
    (OpenGames.seq G H).Equil x k (r.state 0) :=
  OpenGames.seqPerfect_equil_imp_seq h

/-- Two one-shot decisions at a strategy run state match a pair-game equilibrium. -/
theorem openGames_par_decisions_equil_iff_equilibrium {A : Type} {a₁ a₂ : A} {as₁ as₂ : List A}
    {r₁ r₂ : A → A → Nat} (menu₁ menu₂ : A → Bool)
    (lists₁ : ∀ z, menu₁ z = true ↔ z ∈ a₁ :: as₁)
    (lists₂ : ∀ z, menu₂ z = true ↔ z ∈ a₂ :: as₂)
    (run : Run (everyStep (OpenGames.oneShot a₁ as₁ a₂ as₂).Strat Unit))
    (h₁ : menu₁ ((run.state 0).1 ()) = true) (h₂ : menu₂ ((run.state 0).2 ()) = true) :
    (OpenGames.oneShot a₁ as₁ a₂ as₂).Equil ((), ()) (OpenGames.oneShotClose r₁ r₂) (run.state 0) ↔
      Equilibria.Equilibrium (Equilibria.twoDev menu₁ menu₂)
        (Equilibria.byUtility (Equilibria.twoUtility r₁ r₂))
        ((run.state 0).1 (), (run.state 0).2 ()) :=
  OpenGames.par_decisions_equil_iff_equilibrium menu₁ menu₂ lists₁ lists₂ (run.state 0) h₁ h₂

/-! ## Circle Aggregation on `nearProcess` Runs -/

/-- A run of `nearProcess n` returns to `r.state 0` at step `m` iff its net turns divide by `n`. -/
theorem circleAggregation_closed_iff_turns_whole {n m : Nat} (r : Run (nearProcess n))
    (first : r.state 0 < n) (last : r.state m < n) :
    r.state m = r.state 0 ↔ ∃ a b, Integers.Same (CircleAggregation.turns n r.state m) (n * a, n * b) :=
  CircleAggregation.closed_iff_turns_whole first last fun t _ => r.step t

/-- Stair turns equal diagonal turns along any diagonal `nearProcess` run. -/
theorem circleAggregation_stair_diagonal_turns {N n : Nat} (four : 4 ≤ n)
    (F : CircleAggregation.NearGrid N n) (r : Run (nearProcess n))
    (diag : ∀ k, k ≤ N → r.state k = F.rule k k) :
    Integers.Same (CircleAggregation.stairTurns F N)
      (CircleAggregation.turns n (fun k => F.rule k k) N) :=
  CircleAggregation.stair_turns_same_diagonal_turns four F fun k hk => by
    rw [← diag k (Nat.le_of_lt hk), ← diag (k + 1) hk]
    exact r.step k

/-- Two action windows `r₁.window 0 k₁` and `r₂.window 0 k₂` reaching the same endpoint give equal sums under flatness. -/
theorem circleAggregation_path_independent {N : Nat} {h v : Nat → Nat → Nat × Nat}
    (flat : CircleAggregation.Flat N h v) (r₁ r₂ : Run (everyStep (Nat × Nat) Bool))
    {k₁ k₂ x y x' y' : Nat}
    (ep : CircleAggregation.pathEnd x y (r₁.window 0 k₁) = (x', y'))
    (eq' : CircleAggregation.pathEnd x y (r₂.window 0 k₂) = (x', y'))
    (hx : x' ≤ N) (hy : y' ≤ N) :
    Integers.Same (CircleAggregation.pathSum h v x y (r₁.window 0 k₁))
      (CircleAggregation.pathSum h v x y (r₂.window 0 k₂)) :=
  CircleAggregation.path_independent flat ep eq' hx hy

/-- Along a `nearProcess`-compatible `NearRule`, stair turns decompose into row and column turns. -/
theorem circleAggregation_stair_row_add_column {N n : Nat} (five : 5 ≤ n)
    (F : CircleAggregation.NearRule N n) (_r : Run (nearProcess n)) :
    Integers.Same (CircleAggregation.stairTurns F.toNearGrid N)
      (Integers.plus (CircleAggregation.rowTurns F.toNearGrid)
        (CircleAggregation.columnTurns F.toNearGrid)) :=
  CircleAggregation.stair_turns_same_row_add_column five F

/-! ## Grid Fixed Points on Runs -/

/-- Every discrete grid map admits a nearly fixed point realized by a run of `everyStep`. -/
theorem gridFixedPoint_nearly_fixed_point {N : Nat} (F : GridFixedPoint.GridMap N) :
    ∃ r : Run (everyStep (Nat × Nat) Unit),
      (r.state 0).1 ≤ N ∧ (r.state 0).2 ≤ N ∧ GridFixedPoint.NearlyFixed F 1 (r.state 0).1 (r.state 0).2 :=
  match GridFixedPoint.nearly_fixed_point F with
  | ⟨x, y, hx, hy, nf⟩ => ⟨⟨fun _ => (x, y), fun _ => (), fun _ => trivial⟩, hx, hy, nf⟩

/-- A bounded `StepOne` self-map has a nearly fixed point between `r.state 0` and `r.state 1` of `Law.run F`. -/
theorem gridFixedPoint_nearly_fixed_on_line {N : Nat} (F : Nat → Nat)
    (within : ∀ x, x ≤ N → F x ≤ N)
    (step : ∀ x, x < N → GridFixedPoint.StepOne (F x) (F (x + 1))) :
    ∃ x, x ≤ N ∧
      (Law.run F x).state 1 ≤ (Law.run F x).state 0 + 1 ∧
      (Law.run F x).state 0 ≤ (Law.run F x).state 1 + 1 :=
  GridFixedPoint.nearly_fixed_on_line F within step

/-! ## Scheme Computations and Description Complexity on Runs -/

/-- Primitive recursion index computes `RecValue` via finite-fuel halting of `evalRun`. -/
theorem schemeFamily_computes_prec (a b x k y : Nat) :
    (∃ f, (evalRun (SchemeFamily.prec a b) (DescriptionPairing.word'' x k)).state f = some y) ↔
      SchemeFamily.RecValue a b x k y :=
  SchemeFamily.computes_prec a b x k y

/-- Self-diagonalization of the universal member holds for `evalRun` halting. -/
theorem schemeUniversal_diagonal_halts (x : Nat) :
    (∃ y f, (evalRun (SchemeFamily.comp SchemeUniversal.universalIndex SchemeFamily.diagWord) x).state f = some y) ↔
      (∃ y f, (evalRun x x).state f = some y) :=
  SchemeUniversal.scheme_diagonal_halts x

/-- Chaitin incompleteness: no `evalRun` output occurs beyond the sound certifier bound. -/
theorem schemeUniversal_chaitin_limit {s : Nat}
    (sound : DescriptionComplexity.Sound SchemeFamily.scheme SchemeUniversal.universalIndex s) :
    let h := DescriptionComplexity.size s + 2 * DescriptionComplexity.size (DescriptionComplexity.size s) + 1
    ∀ n, h + DescriptionComplexity.size h + 1 ≤ n → ∀ y,
      ¬ ∃ f, (evalRun s n).state f = some y :=
  fun _ big y => SchemeUniversal.scheme_chaitin_limit sound _ big y

/-- Every code in a bounded prefix-free list is read within `2 ^ length` along a code run. -/
theorem descriptionPairing_prefix_free_reads {ps : List (List Bool)} {L : Nat}
    (free : DescriptionPairing.PrefixFree ps) (fits : ∀ p, p ∈ ps → p.length ≤ L)
    (r : Run (everyStep (List Bool) Unit)) (listed : r.state 0 ∈ ps) :
    ReadingSchedule.Within (ReadingSchedule.ofItems (ps.map fun q => (q, q.length)) L).reader
      (some (r.state 0)) (2 ^ (r.state 0).length) :=
  DescriptionPairing.prefix_free_reads free fits (r.state 0) listed

/-- Kraft's inequality holds over prefix-free run words summed by `total`. -/
theorem descriptionPairing_kraft_of_prefix_free {ps : List (List Bool)} {L : Nat}
    (free : DescriptionPairing.PrefixFree ps) (fits : ∀ p, p ∈ ps → p.length ≤ L)
    (_r : Run (everyStep (List (List Bool)) Unit)) :
    total ps (fun p => 2 ^ (L - p.length)) ≤ 2 ^ L :=
  DescriptionPairing.kraft_of_prefix_free free fits

/-! ## Multi-Level Selection on `generationsFlow` -/

/-- A generational family composes with its induced wholes iff offspring wholes respect parent wholes, read on `generationsFlow`. -/
theorem unitsOfSelection_composes_iff_respects {α D : Type} [DecidableEq D]
    (G : SelectionTerm.Generations α) {q : α → D} {ds : List D}
    (once : Distinct ds) (first : ∀ p, p ∈ (generationsFlow (C := Unit) G).present 0 → q p ∈ ds) :
    UnitsOfSelection.Composes G (UnitsOfSelection.wholesOf G q ds)
        (fun t d => UnitsOfSelection.membersOf q d ((generationsFlow (C := Unit) G).present t)) ↔
      ∀ t p p' k k', p ∈ (generationsFlow (C := Unit) G).present t →
        p' ∈ (generationsFlow (C := Unit) G).present t →
        k ∈ G.kids t p → k' ∈ G.kids t p' → q k = q k' → q p = q p' :=
  UnitsOfSelection.composes_iff_respects once first

/-- Forward-preserving grouping bounds each whole's offspring wholes in `generationsFlow`. -/
theorem unitsOfSelection_wholesOf_kids_le_one {α D : Type} [DecidableEq D]
    (G : SelectionTerm.Generations α) (q : α → D) (ds : List D)
    (forward : ∀ t p p' k k', p ∈ (generationsFlow (C := Unit) G).present t →
      p' ∈ (generationsFlow (C := Unit) G).present t →
      k ∈ G.kids t p → k' ∈ G.kids t p' → q p = q p' → q k = q k') (t : Nat) (d : D) :
    ((UnitsOfSelection.wholesOf G q ds).kids t d).length ≤ 1 :=
  UnitsOfSelection.wholesOf_kids_le_one G q ds forward t d

/-- Equal-amount members of `(generationsFlow H).present t` yield zero own concord and discord. -/
theorem unitsOfSelection_own_none_of_alike {ι : Type} (H : SelectionTerm.Generations ι) {t v : Nat}
    (same : ∀ i, i ∈ (generationsFlow (C := Unit) H).present t →
      (generationsFlow (C := Unit) H).take t i () = v) :
    H.concordAt t = 0 ∧ H.discordAt t = 0 :=
  UnitsOfSelection.own_none_of_alike H same

/-- Lineage wholes have zero own concord and discord across any `generationsFlow`. -/
theorem unitsOfSelection_lineageWholes_own_none {α : Type}
    (G : SelectionTerm.Generations α) (gs : List (List α)) (t : Nat) :
    ((generationsFlow (C := Unit) (UnitsOfSelection.lineageWholes G gs)).present t =
      (UnitsOfSelection.lineageWholes G gs).family t) ∧
    (UnitsOfSelection.lineageWholes G gs).concordAt t = 0 ∧
    (UnitsOfSelection.lineageWholes G gs).discordAt t = 0 :=
  ⟨rfl, UnitsOfSelection.lineageWholes_own_none G gs t⟩

/-- Living lineages exhibit zero discord against higher-amount lineages on `generationsFlow`. -/
theorem unitsOfSelection_livingLineages_none_against {α : Type}
    (G : SelectionTerm.Generations α) {gs : List (List α)}
    (listed : SelectionLevels.whole gs = (generationsFlow (C := Unit) G).present 0) (t : Nat)
    (ended : ∀ i j, i ∈ (generationsFlow (C := Unit) (UnitsOfSelection.livingLineages G gs)).present t →
      j ∈ (generationsFlow (C := Unit) (UnitsOfSelection.livingLineages G gs)).present t →
      total j (fun x => (generationsFlow (C := Unit) G).take t x ()) <
        total i (fun x => (generationsFlow (C := Unit) G).take t x ()) →
      SelectionTerm.born j (G.kids t) = 0) :
    (UnitsOfSelection.livingLineages G gs).discordAt t = 0 :=
  UnitsOfSelection.livingLineages_none_against G listed t ended

/-- Sized group decomposition criterion read directly on `(generationsFlow G).present t`. -/
theorem groupReturns_raises_iff_groups_sized {α : Type} (G : SelectionTerm.Generations α)
    {t n : Nat} (gs : List (List α)) (c : List α → Nat)
    (listed : SelectionLevels.whole gs = (generationsFlow (C := Unit) G).present t)
    (common : ∀ g, g ∈ gs → g.length * c g = n) (pos : 0 < n) :
    G.Raises t ↔
      n * (SelectionLevels.whole gs).length *
          GroupReturns.loweredAmongBy gs c (G.kids t) (G.amount t) (G.amount (t + 1)) +
        SelectionLevels.discordMeans gs c (G.offspringNumber t) (G.amount t) <
      SelectionLevels.concordMeans gs c (G.offspringNumber t) (G.amount t) +
        n * (SelectionLevels.whole gs).length *
          GroupReturns.raisedAmongBy gs c (G.kids t) (G.amount t) (G.amount (t + 1)) :=
  GroupReturns.raises_iff_groups_sized G gs c listed common pos

/-- Equal-group-size decomposition criterion read directly on `(generationsFlow G).present t`. -/
theorem groupReturns_raises_iff_among_of_kept {α : Type} (G : SelectionTerm.Generations α)
    {t m : Nat} (gs : List (List α))
    (listed : SelectionLevels.whole gs = (generationsFlow (C := Unit) G).present t)
    (equal : ∀ g, g ∈ gs → g.length = m)
    (kept : GroupReturns.raisedAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) =
      GroupReturns.loweredAmong gs (G.kids t) (G.amount t) (G.amount (t + 1))) :
    G.Raises t ↔
      SelectionLevels.discordAmong gs (G.offspringNumber t) (G.amount t) <
        SelectionLevels.concordAmong gs (G.offspringNumber t) (G.amount t) :=
  GroupReturns.raises_iff_among_of_kept G gs listed equal kept

/-- Within-group negative covariance prevents among-group raising across `(generationsFlow G).present t`. -/
theorem groupReturns_unraised_of_within {α : Type} (G : SelectionTerm.Generations α)
    {t m : Nat} {gs : List (List α)}
    (_listed : SelectionLevels.whole gs = (generationsFlow (C := Unit) G).present t)
    (equal : ∀ g, g ∈ gs → g.length = m)
    (exact : SelectionTerm.Exact (SelectionLevels.whole gs) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (against : SelectionLevels.concordWithin gs (fun p => (G.kids t p).length) (G.amount t) ≤
      SelectionLevels.discordWithin gs (fun p => (G.kids t p).length) (G.amount t)) :
    GroupReturns.raisedAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) ≤
      GroupReturns.loweredAmong gs (G.kids t) (G.amount t) (G.amount (t + 1)) :=
  GroupReturns.unraised_of_within equal exact against

/-- Across any mixing stretch on `(generationsFlow G).present`, between-group share falls under `d ≤ r`. -/
theorem groupMixing_share_falls {α : Type} {G : SelectionTerm.Generations α}
    {gs : Nat → List (List α)} {F : Nat → List α → List α} {d r T : Nat}
    (c : GroupMixing.Mixing G gs F d r T) (n : Nat) (hn : n ≤ T) :
    (r * r) ^ n *
        (SelectionLevels.concordAmong (gs n) (fun x => (generationsFlow (C := Unit) G).take n x ())
            (fun x => (generationsFlow (C := Unit) G).take n x ()) *
          SelectionTerm.concord (SelectionLevels.whole (gs 0)) (G.amount 0) (G.amount 0)) ≤
      (d * d) ^ n *
        (SelectionLevels.concordAmong (gs 0) (G.amount 0) (G.amount 0) *
          SelectionTerm.concord (SelectionLevels.whole (gs n)) (G.amount n) (G.amount n)) :=
  GroupMixing.Mixing.share_falls c n hn

/-- One mixing step across `(generationsFlow G).present` does not raise between-group assortment share. -/
theorem groupMixing_share_not_raised {α : Type} (G : SelectionTerm.Generations α)
    {t d M : Nat} (gs : List (List α)) (F : List α → List α)
    (listed : (SelectionLevels.whole gs).Perm ((generationsFlow (C := Unit) G).present t))
    (onward : (SelectionLevels.whole (gs.map F)).Perm ((generationsFlow (C := Unit) G).present (t + 1)))
    (carried : SelectionTerm.Exact ((generationsFlow (C := Unit) G).present t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    (atLeast : ∀ p, p ∈ (generationsFlow (C := Unit) G).present t → d ≤ G.offspringNumber t p)
    (mixed : ∀ g, g ∈ gs → total (F g) (G.amount (t + 1)) = d * total g (G.amount t) + M) :
    SelectionLevels.concordAmong (gs.map F) (G.amount (t + 1)) (G.amount (t + 1)) *
        SelectionTerm.concord (SelectionLevels.whole gs) (G.amount t) (G.amount t) ≤
      SelectionLevels.concordAmong gs (G.amount t) (G.amount t) *
        SelectionTerm.concord (SelectionLevels.whole (gs.map F)) (G.amount (t + 1)) (G.amount (t + 1)) :=
  GroupMixing.share_not_raised G gs F listed onward carried atLeast mixed

/-- Uniform descent along `(generationsFlow G).present` preserves the groupmate rule at step `n`. -/
theorem groupMixing_uniform_descent_rule {α : Type} (G : SelectionTerm.Generations α)
    (gs : List (List α)) {r T m : Nat}
    (listed : SelectionLevels.whole gs = (generationsFlow (C := Unit) G).present 0)
    (equal : ∀ g, g ∈ gs → g.length = m) (pos : 0 < r)
    (uniform : ∀ t, t < T → ∀ p, p ∈ (generationsFlow (C := Unit) G).present t →
      (generationsFlow (C := Unit) G).give t p () = r)
    (carried : ∀ t, t < T →
      SelectionTerm.Exact ((generationsFlow (C := Unit) G).present t) (G.kids t) (G.amount t) (G.amount (t + 1)))
    {K s q : Nat}
    (met : K * SelectionTerm.concord (G.family 0) (G.amount 0) (G.amount 0) <
      s * SelectionTerm.concord (G.family 0) (G.amount 0) (G.amount 0) +
        m * q * SelectionLevels.concordAmong gs (G.amount 0) (G.amount 0))
    (n : Nat) (hn : n ≤ T) :
    (∀ g, g ∈ gs → (SelectionLevels.lineage G g n).length = m * r ^ n) ∧
    K * SelectionTerm.concord ((generationsFlow (C := Unit) G).present n) (G.amount n) (G.amount n) <
      s * SelectionTerm.concord ((generationsFlow (C := Unit) G).present n) (G.amount n) (G.amount n) +
        (m * r ^ n) * q * SelectionLevels.concordAmong (SelectionLevels.lineages G gs n) (G.amount n) (G.amount n) :=
  GroupMixing.uniform_descent_groupmate_rule G gs listed equal pos uniform carried met n hn

/-- Pooling groups of alike representation never puts `a` above `b`, witnessed along a group-list `Run`. -/
theorem pooledSelection_not_above_of_alike {α : Type} (r : Run (everyStep (List (List α)) Unit))
    (w a b : α → Nat) (c : List α → Nat) {n d : Nat}
    (common : ∀ g, g ∈ r.state 0 → g.length * c g = n) (pos : 0 < n)
    (alike : ∀ g, g ∈ r.state 0 → c g * total g a = d)
    (binary : ∀ g, g ∈ r.state 0 → ∀ p, p ∈ g → a p + b p = 1)
    (each : ∀ g, g ∈ r.state 0 → (PooledSelection.meanShare g w a).le (PooledSelection.meanShare g w b)) :
    (PooledSelection.meanShare (SelectionLevels.whole (r.state 0)) w a).le
      (PooledSelection.meanShare (SelectionLevels.whole (r.state 0)) w b) :=
  PooledSelection.pooled_not_above_of_alike (r.state 0) w a b c common pos alike binary each

/-! ## Sampled Fixation, Sampled Generations, Drift, and Share Mixing on Runs -/

/-- Sampled count expectation rises step by step along a sampled generation `Run`. -/
theorem sampledGenerations_count_rises_step {N D : Nat} {P Q m : Nat → Nat}
    (whole : SampledGenerations.Whole N D P Q m) (up : ∀ c, c ≤ N → c * (P c + Q c) ≤ N * P c)
    (k h : Nat) (within : h ≤ N)
    (r : Run (everyStep (Nat → Nat) Unit))
    (state : ∀ t, r.state t = SampledGenerations.sampledBy N P Q m (fun c => c) t) :
    D * r.state k h ≤ r.state (k + 1) h := by
  rw [state k, state (k + 1)]
  exact SampledGenerations.count_rises_step whole up k h within

/-- Fixation indicator rises along any sampled generation `Run`. -/
theorem sampledGenerations_fixed_rises {M D : Nat} {P Q m : Nat → Nat}
    (whole : SampledGenerations.Whole (M + 1) D P Q m) (full : Q (M + 1) = 0)
    (k h : Nat) (within : h ≤ M + 1)
    (r : Run (everyStep (Nat → Nat) Unit))
    (state : ∀ t, r.state t = SampledGenerations.sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) t) :
    D * r.state k h ≤ r.state (k + 1) h := by
  rw [state k, state (k + 1)]
  exact SampledGenerations.fixed_rises whole full k h within

/-- Absorption endpoint lower bounds along sampled generation `Run`s. -/
theorem sampledGenerations_ends_ge {M D : Nat} {P Q m : Nat → Nat}
    (whole : SampledGenerations.Whole (M + 1) D P Q m) (zero : P 0 = 0) (full : Q (M + 1) = 0)
    (k h : Nat) (r₀ r₁ : Run (everyStep (Nat → Nat) Unit))
    (h₀ : ∀ t, r₀.state t = SampledGenerations.sampledBy (M + 1) P Q m Drift.Replacement.lost t)
    (h₁ : ∀ t, r₁.state t = SampledGenerations.sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) t) :
    m h * Q h ^ (M + 1) * D ^ k ≤ r₀.state (k + 1) h ∧
      m h * P h ^ (M + 1) * D ^ k ≤ r₁.state (k + 1) h := by
  rw [h₀ (k + 1), h₁ (k + 1)]
  exact SampledGenerations.ends_ge whole zero full k h

/-- Selected-population tilt potential falls along a sampled fixation `Run`. -/
theorem sampledFixation_tilt_falls_step {M a b D : Nat} {m : Nat → Nat}
    (whole : SampledFixation.SelectedWhole M a b D m)
    (r : Run (everyStep (Nat → Nat) Unit))
    (hr : ∀ t, r.state t = SampledFixation.selected M a b m (SampledFixation.tilt (M + 1) a b) t) :
    ∀ k h, h ≤ M + 1 → r.state (k + 1) h ≤ D * r.state k h := by
  intro k h within
  rw [hr k, hr (k + 1)]
  exact SampledFixation.tilt_falls_step whole k h within

/-- Selective fixation probability bounds on a sampled fixation `Run`. -/
theorem sampledFixation_fixation {M a b D r : Nat} {m : Nat → Nat}
    (whole : SampledFixation.SelectedWhole M a b D m) (favoured : b ≤ a) (half : r + 1 = 2 ^ M)
    (k : Nat) {h : Nat} (within : h ≤ M + 1)
    (run : Run (everyStep (Nat → Nat) Unit))
    (hr : ∀ t, run.state t = SampledFixation.selected M a b m (Drift.Replacement.fixed M) t) :
    (2 ^ M) ^ k * (D ^ k * Drift.Replacement.potential M a b h) ≤
      Drift.Replacement.potential M a b (M + 1) * ((2 ^ M) ^ k * run.state k h) +
        Drift.Replacement.potential M a b (M + 1) * (r * D) ^ k := by
  rw [hr k]
  exact SampledFixation.fixation whole favoured half k within

/-- Carrier mass decays geometrically along a sampled carrier `Run`. -/
theorem sampledFixation_carriers_lost {M k l w D r : Nat} {m : Nat → Nat}
    (whole : SampledFixation.CarriersWhole M k l w D m)
    (split : r + l ^ (M + 1) = (k + l) ^ (M + 1))
    (run : Run (everyStep (Nat → Nat) Unit))
    (hr : ∀ t, run.state t = SampledFixation.carriers M k l w m SampledGenerations.held t) :
    ∀ t h, h ≤ M + 1 → ((k + l) ^ (M + 1)) ^ t * run.state t h ≤ (r * D) ^ t * SampledGenerations.held h := by
  intro t h within
  rw [hr t]
  exact SampledFixation.carriers_lost whole split t h within

/-- Two-way carrier counts satisfy conservation of cohort size along `Law.run`. -/
theorem sampledFixation_both_ways_size {lam u v : Nat} (hu : 0 < u) (x : RuleCapture.CarrierCounts) :
    ∀ t, ((Law.run (ClosedCapture.Drawn.pool (SampledFixation.bothCarrier lam u v hu)
          (SampledFixation.bothOther lam u v hu)) x).state t).carrier +
        ((Law.run (ClosedCapture.Drawn.pool (SampledFixation.bothCarrier lam u v hu)
          (SampledFixation.bothOther lam u v hu)) x).state t).other =
      (lam + u + v) ^ t * (x.carrier + x.other) :=
  SampledFixation.both_ways_size hu x

/-- Neutral Moran replacement fixation climbs monotonically along step runs. -/
theorem drift_replacement_climbs (M a b : Nat) (r : Run (everyStep (Nat → Nat) Unit))
    (hr : ∀ k, r.state k = Drift.Replacement.value M a b (Drift.Replacement.fixed M) k) :
    ∀ k i, 0 < i → M + 1 ≤ i + k → a ^ k ≤ r.state k i := by
  intro k i pos reach
  rw [hr k]
  exact Drift.Replacement.climbs k i pos reach

/-- Neutral Moran replacement fixation lower/upper bounds on a step run. -/
theorem drift_replacement_fixation (M a b : Nat) {r : Nat}
    (split : r + a ^ (M + 1) = (a + b) ^ (M + 1)) (m i : Nat)
    (run : Run (everyStep (Nat → Nat) Unit))
    (hr : ∀ k, run.state k = Drift.Replacement.value M a b (Drift.Replacement.fixed M) k) :
    Drift.Replacement.potential M a b (M + 1) * run.state ((M + 1) * m) i ≤
        (a + b) ^ ((M + 1) * m) * Drift.Replacement.potential M a b i ∧
      (a + b) ^ ((M + 1) * m) * Drift.Replacement.potential M a b i ≤
        Drift.Replacement.potential M a b (M + 1) * run.state ((M + 1) * m) i +
          Drift.Replacement.potential M a b (M + 1) * r ^ m := by
  rw [hr ((M + 1) * m)]
  exact Drift.Replacement.fixation split m i

/-- Single-step replacement fixation bounds along a step run. -/
theorem drift_replacement_fixation_bounds (M a b k i : Nat)
    (r₁ r₂ : Run (everyStep (Nat → Nat) Unit))
    (h₁ : ∀ t, r₁.state t = Drift.Replacement.value M a b (Drift.Replacement.fixed M) t)
    (h₂ : ∀ t, r₂.state t = Drift.Replacement.value M a b (Drift.Replacement.varied M) t) :
    Drift.Replacement.potential M a b (M + 1) * r₁.state k i ≤
        (a + b) ^ k * Drift.Replacement.potential M a b i ∧
      (a + b) ^ k * Drift.Replacement.potential M a b i ≤
        Drift.Replacement.potential M a b (M + 1) * r₁.state k i +
          Drift.Replacement.potential M a b (M + 1) * r₂.state k i := by
  rw [h₁ k, h₂ k]
  exact Drift.Replacement.fixation_bounds k i

/-- Expected sampled count across `TypicalRuns.Records` of a `generationsFlow`. -/
theorem drift_generations_expected_sampled {α : Type} (G : SelectionTerm.Generations α)
    {t q n : Nat} {l : List (List Bool)} (listed : TypicalRuns.Records n l)
    (split : (generationsFlow (C := Unit) G).present (t + 1) |>.length = G.sum (t + 1) + q) :
    (generationsFlow (C := Unit) G).present (t + 1) |>.length *
        total l (fun w => Typicality.weight (G.sum (t + 1)) q w * Typicality.ones w) =
      n * G.sum (t + 1) * ((generationsFlow (C := Unit) G).present (t + 1) |>.length) ^ n := by
  rw [TypicalRuns.total_listing listed (TypicalRuns.courses_records n)]
  exact Drift.Generations.expected_sampled G split n

/-- Every `Law.run (ClosedCapture.Drawn.pool u v)` stays bracketed between the extremal orbits. -/
theorem shareMixing_bracketed {u v : RuleCapture.CarrierCounts}
    (readers : RuleCapture.CarrierCounts.order.le v u)
    (x : RuleCapture.CarrierCounts) (t : Nat) :
    RuleCapture.CarrierCounts.order.le ((Law.run (ClosedCapture.Drawn.pool u v) v).state t)
        ((Law.run (ClosedCapture.Drawn.pool u v) x).state (t + 1)) ∧
      RuleCapture.CarrierCounts.order.le ((Law.run (ClosedCapture.Drawn.pool u v) x).state (t + 1))
        ((Law.run (ClosedCapture.Drawn.pool u v) u).state t) :=
  ShareMixing.bracketed readers x t

/-- Gap between extremal `Law.run (ClosedCapture.Drawn.pool u v)` orbits contracts as `e ^ (t + 1)`. -/
theorem shareMixing_bracket_width {u v : RuleCapture.CarrierCounts} {e : Nat}
    (rule : ShareMixing.Gap (u.carrier * v.other) (v.carrier * u.other) e) (t : Nat) :
    ShareMixing.Gap
        (((Law.run (ClosedCapture.Drawn.pool u v) u).state t).carrier *
          ((Law.run (ClosedCapture.Drawn.pool u v) v).state t).other)
        (((Law.run (ClosedCapture.Drawn.pool u v) v).state t).carrier *
          ((Law.run (ClosedCapture.Drawn.pool u v) u).state t).other)
        (e ^ (t + 1)) ∧
      ShareMixing.crossSum u v ^ (t + 1) ≤
        ShareMixing.spread
          ((Law.run (ClosedCapture.Drawn.pool u v) u).state t)
          ((Law.run (ClosedCapture.Drawn.pool u v) v).state t) :=
  ShareMixing.bracket_width rule t

/-- `Law.run (ClosedCapture.Drawn.pool u v)` forgets initial carrier ratios iff `0 < v.carrier ∨ u.carrier = 0`. -/
theorem shareMixing_forgets_iff (u v : RuleCapture.CarrierCounts) :
    (∀ N, ∃ T, ∀ (rx ry : Run (Law.process (ClosedCapture.Drawn.pool u v))) g,
        ShareMixing.Gap ((rx.state 0).carrier * (ry.state 0).other)
          ((ry.state 0).carrier * (rx.state 0).other) g → ∀ g',
        ShareMixing.Gap ((rx.state T).carrier * (ry.state T).other)
          ((ry.state T).carrier * (rx.state T).other) g' →
        N * g' ≤ ShareMixing.spread (rx.state T) (ry.state T)) ↔
      (0 < v.carrier ∨ u.carrier = 0) :=
  ⟨fun h => (ShareMixing.forgets_iff u v).mp fun N =>
      match h N with
      | ⟨T, hT⟩ => ⟨T, fun x y g hg g' hg' =>
          hT (Law.run (ClosedCapture.Drawn.pool u v) x) (Law.run (ClosedCapture.Drawn.pool u v) y) g hg g' hg'⟩,
   fun h N =>
      match (ShareMixing.forgets_iff u v).mpr h N with
      | ⟨T, hT⟩ => ⟨T, fun rx ry g hg g' hg' => by
          rw [Branching.law_run_state rx T, Branching.law_run_state ry T]
          exact hT (rx.state 0) (ry.state 0) g hg g' hg'⟩⟩

/-! ## Typicality-Run Counting Bridges (`TypicalRuns.Records`) -/

/-- Holding above `c ^ n` across all listed positive-weight `n`-step `Run`s iff `c ≤ d`. -/
theorem ruinAndTime_all_above_holding_iff (p q u d c n : Nat) (ordered : d ≤ u) (down : 0 < q)
    (time : 0 < n) {l : List (List Bool)} (listed : TypicalRuns.Records n l) :
    (∀ w ∈ l, 0 < Typicality.weight p q w → c ^ n ≤ Typicality.weight u d w) ↔ c ≤ d :=
  let equiv : ∀ w, w ∈ l ↔ w ∈ Typicality.courses n := fun w =>
    (listed.2 w).trans ((TypicalRuns.courses_records n).2 w).symm
  ⟨fun h => (RuinAndTime.all_above_holding_iff p q u d c n ordered down time).mp
      fun w hw => h w ((equiv w).mpr hw),
   fun h w hw => (RuinAndTime.all_above_holding_iff p q u d c n ordered down time).mpr h w ((equiv w).mp hw)⟩

/-- Fair-coin mean equals all-or-nothing mean over any `TypicalRuns.Records`. -/
theorem ruinAndTime_mean_max_tie {n : Nat} {l : List (List Bool)} (listed : TypicalRuns.Records n l) :
    total l (fun w => Typicality.weight 1 1 w * Typicality.weight 1 1 w) =
      total l (fun w => Typicality.weight 1 1 w * Typicality.weight 2 0 w) :=
  (TypicalRuns.total_listing listed (TypicalRuns.courses_records n) _).trans
    ((RuinAndTime.mean_max_tie n).trans
      (TypicalRuns.total_listing (TypicalRuns.courses_records n) listed _))

/-- Kelly staking outpaces any off-Kelly stake along `TypicalRuns.Records`. -/
theorem ruinAndTime_kelly_ahead (p q a : Nat) (edge : q ≤ p) (stake : a ≤ p + q) (other : a ≠ p - q) :
    ∀ r : Nat, ∃ N, ∀ n, N ≤ n → ∀ l, TypicalRuns.Records n l →
      r * Becoming.mass l (Typicality.weight p q)
        (fun w => decide (Typicality.weight ((p + q) + (p - q)) ((p + q) - (p - q)) w ≤
          Typicality.weight ((p + q) + a) ((p + q) - a) w)) < (p + q) ^ n :=
  fun r => match RuinAndTime.kelly_ahead p q a edge stake other r with
    | ⟨N, hN⟩ => ⟨N, fun n hn l listed => by
        rw [mass_records listed]
        exact hN n hn⟩

/-- Equal up/down factors preserve full mass across `TypicalRuns.Records`. -/
theorem ruinAndTime_fraction_without_gap (p q c : Nat) {n : Nat} {l : List (List Bool)}
    (listed : TypicalRuns.Records n l) :
    Becoming.mass l (Typicality.weight p q) (fun w => decide (c ^ n ≤ 1 * Typicality.weight c c w)) =
      (p + q) ^ n :=
  (mass_records listed _ _).trans (RuinAndTime.fraction_without_gap p q c n)

/-- Balanced random walks ruin almost all `TypicalRuns.Records` runs eventually. -/
theorem balancedRuin_ruin_eventually (r m : Nat) :
    ∃ N, ∀ n, N ≤ n → ∀ l, TypicalRuns.Records n l →
      r * Becoming.mass l (Typicality.weight 1 1) (BalancedRuin.never m) < 2 ^ n :=
  match BalancedRuin.ruin_eventually r m with
  | ⟨N, hN⟩ => ⟨N, fun n hn l listed => by
      rw [mass_records listed]
      exact hN n hn⟩

/-- The bounded band thins along `TypicalRuns.Records` after quadratic horizon. -/
theorem balancedRuin_band_thins (r m n : Nat) (late : (2 * r * m) * (2 * r * m) < n)
    {l : List (List Bool)} (listed : TypicalRuns.Records n l) :
    r * Becoming.mass l (Typicality.weight 1 1) (BalancedRuin.band m m) < 2 ^ n := by
  rw [mass_records listed]
  exact BalancedRuin.band_thins r m n late

/-- Standing total dominates surviving band mass along `TypicalRuns.Records`. -/
theorem balancedRuin_kept_by_few (r m n : Nat) (pos : 0 < m) (late : (2 * r * m) * (2 * r * m) < n)
    {l : List (List Bool)} (listed : TypicalRuns.Records n l) :
    m * (r * Becoming.mass l (Typicality.weight 1 1) (BalancedRuin.never m)) <
      total l (BalancedRuin.standing m) := by
  rw [mass_records listed, TypicalRuns.total_listing listed (TypicalRuns.courses_records n)]
  exact BalancedRuin.kept_by_few r m n pos late

/-- Favourable step drift keeps positive mass unruined along `TypicalRuns.Records`. -/
theorem balancedRuin_no_ruin_under_favour {n : Nat} {l : List (List Bool)}
    (listed : TypicalRuns.Records n l) :
    3 ^ n ≤ 2 * Becoming.mass l (Typicality.weight 2 1) (BalancedRuin.never 1) := by
  rw [mass_records listed]
  exact BalancedRuin.no_ruin_under_favour n

/-- Keeping a holding all along a family of `TypicalRuns.Records` has a positive lower bound iff `d < u`. -/
theorem keptAllAlong_kept_bounded_iff (u d h : Nat) (fall : 0 < d)
    (ls : Nat → List (List Bool)) (listed : ∀ G, TypicalRuns.Records G (ls G)) :
    (∃ M, ∀ G, (u + d) ^ G ≤ M * total (ls G) (KeptAllAlong.keptWeight u d h)) ↔ d < u :=
  have eqK : ∀ G, total (ls G) (KeptAllAlong.keptWeight u d h) = KeptAllAlong.keepMass u d h G :=
    fun G => TypicalRuns.total_listing (listed G) (TypicalRuns.courses_records G) _
  ⟨fun ⟨M, hM⟩ => (KeptAllAlong.kept_bounded_iff u d h fall).mp
      ⟨M, fun G => by rw [← eqK G]; exact hM G⟩,
   fun hdu => match (KeptAllAlong.kept_bounded_iff u d h fall).mpr hdu with
      | ⟨M, hM⟩ => ⟨M, fun G => by rw [eqK G]; exact hM G⟩⟩

/-- Unit tie keeps at least `1 - G / (h + 1)^2` share along any `TypicalRuns.Records`. -/
theorem keptAllAlong_kept_unit_floor (h G : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records G l) :
    (h + 1) * (h + 1) * (1 + 1) ^ G ≤
      (h + 1) * (h + 1) * total l (KeptAllAlong.keptWeight 1 1 h) + G * (1 + 1) ^ G := by
  rw [TypicalRuns.total_listing listed (TypicalRuns.courses_records G)]
  exact KeptAllAlong.kept_unit_floor h G

/-- Below threshold, odd-horizon holdings vanish along `TypicalRuns.Records`. -/
theorem keptAllAlong_lost_by_endpoint (u d M : Nat) (loss : u < d)
    (ls : Nat → List (List Bool)) (listed : ∀ G, TypicalRuns.Records G (ls G)) :
    ∃ K, ∀ k ≥ K, M * total (ls (2 * k + 1)) (KeptAllAlong.keptWeight u d 0) < (u + d) ^ (2 * k + 1) :=
  match KeptAllAlong.lost_by_endpoint u d M loss with
  | ⟨K, hK⟩ => ⟨K, fun k hk => by
      rw [TypicalRuns.total_listing (listed (2 * k + 1)) (TypicalRuns.courses_records (2 * k + 1))]
      exact hK k hk⟩

/-! ## Fixed-Share and Fading Reading Runs -/

/-- Recursive fixed-share reading stays within margin `M` along its `everyStep` run. -/
theorem fixedShareReading_after_within_margin (x r f : Nat → Nat) (S : Nat) (initial : Nat × Nat)
    (d M : Nat) (den : 0 < initial.2)
    (near : gap initial.1 (initial.2 * x S) ≤ initial.2 * M)
    (run : Run (everyStep (Nat × Nat) Unit))
    (hr : ∀ n, run.state n = FixedShareReading.after x r f S initial n) :
    ∀ n, (∀ i, i < n → 0 < r (S + i) + f (S + i) ∧
        gap (x (S + i)) (x (S + i + 1)) ≤ d ∧ r (S + i) * d ≤ f (S + i) * M) →
      0 < (run.state n).2 ∧
      gap (run.state n).1 ((run.state n).2 * x (S + n)) ≤ (run.state n).2 * M := by
  intro n h
  rw [hr n]
  exact FixedShareReading.after_within_margin x r f S initial d M den near n h

/-- Unbounded error along a fixed-share reading `Run` forces arbitrarily small fresh-reading shares. -/
theorem fixedShareReading_unbounded_error (x r f : Nat → Nat) (S : Nat) (initial : Nat × Nat)
    (d : Nat) (positive : 0 < initial.2)
    (steps : ∀ i, 0 < r (S + i) + f (S + i) ∧ gap (x (S + i)) (x (S + i + 1)) ≤ d)
    (run : Run (everyStep (Nat × Nat) Unit))
    (hr : ∀ n, run.state n = FixedShareReading.after x r f S initial n) :
    (∀ T M, ∃ n, T ≤ n ∧ (run.state n).2 * M < gap (run.state n).1 ((run.state n).2 * x (S + n))) →
      ∀ T j, ∃ i, T ≤ i ∧ j * f (S + i) < r (S + i) :=
  fun h => FixedShareReading.unbounded_error_needs_small_shares x r f S initial d positive steps
    fun T M => match h T M with
      | ⟨n, hn, hm⟩ => ⟨n, hn, by rw [← hr n]; exact hm⟩

/-- Fading fresh share under positive drift drives lag past every bound along a `Run`. -/
theorem fadingReading_lag_escapes {d : Nat} {lag scale kept fresh : Nat → Nat}
    (drift : 0 < d) (den : ∀ n, 0 < scale n) (weights : ∀ n, 0 < kept n + fresh n)
    (step : ∀ n, kept n * ((lag n + d * scale n) * scale (n + 1)) ≤
      (kept n + fresh n) * (lag (n + 1) * scale n))
    (fades : ∀ k, ∃ t, ∀ n, t ≤ n → k * fresh n ≤ kept n)
    (r : Run (everyStep (Nat × Nat) Unit)) (hr : ∀ n, r.state n = (lag n, scale n))
    (bound : Nat) :
    ∃ t, ∀ n, t ≤ n → bound * (r.state n).2 < (r.state n).1 :=
  match FadingReading.lag_escapes_of_fading_new_share drift den weights step fades bound with
  | ⟨t, ht⟩ => ⟨t, fun n hn => by rw [hr n]; exact ht n hn⟩

/-! ## Passing On, Conditional Weights, Jury, and Cascades on `TypicalRuns.Records` -/

/-- Passing-on zero-count weighted balance across `TypicalRuns.Records`. -/
theorem passingOn_generations_balance (u d G : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records G l) :
    total l (fun w => Typicality.weight d u w * Typicality.zeros w) = G * u * (u + d) ^ (G - 1) :=
  (TypicalRuns.total_listing listed (TypicalRuns.courses_records G) _).trans
    (PassingOn.generations_balance u d G)

/-- Passing-on generational change identity across `TypicalRuns.Records`. -/
theorem passingOn_generations_change (u d G : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records G l) :
    (u + d) * total l (fun w => Typicality.weight d u w * Typicality.zeros w) + G * d * (u + d) ^ G =
      (u + d) * total l (fun w => Typicality.weight d u w * Typicality.ones w) + G * u * (u + d) ^ G := by
  rw [TypicalRuns.total_listing listed (TypicalRuns.courses_records G) (fun w => Typicality.weight d u w * Typicality.zeros w),
    TypicalRuns.total_listing listed (TypicalRuns.courses_records G) (fun w => Typicality.weight d u w * Typicality.ones w)]
  exact PassingOn.generations_change u d G

/-- Reciprocal deviation share bound across any `TypicalRuns.Records`. -/
theorem conditionalWeights_fallsWithin_reciprocal (p q m : Nat) {n : Nat} {l : List (List Bool)}
    (listed : TypicalRuns.Records n l) :
    (ConditionalWeights.Share.reciprocal ⟨n * (p * q), m * m⟩).le
      (ConditionalWeights.share l (Typicality.weight p q) (ConditionalWeights.fallsWithin p q m)).reciprocal := by
  rw [share_records listed]
  exact ConditionalWeights.fallsWithin_reciprocal p q m n

/-- Copying turns collapse conditional share to step-0 choices along `Run` worlds `l`. -/
theorem judgingTogether_copy_share {n : Nat} {l : List (List Bool)} (listed : TypicalRuns.Records n l)
    (μ : List Bool → Nat) (r : Nat → List Bool → Bool) (fallback : Bool) (k : Nat) :
    ConditionalWeights.share l μ (fun w => JudgingTogether.maj ((Turns.Copying.turns r fallback).acts w (k + 1))) =
      ConditionalWeights.share l μ (r 0) :=
  (share_records listed μ _).trans
    ((JudgingTogether.copy_share (Typicality.courses n) μ r fallback k).trans
      (share_records listed μ (r 0)).symm)

/-- Majority jury strictly cuts error share from `2k+1` to `2(k+1)+1` on `TypicalRuns.Records`. -/
theorem judgingTogether_jury_improves (p q k : Nat) (hq : 0 < q) (h : q < p)
    {l₁ l₂ : List (List Bool)} (listed₁ : TypicalRuns.Records (2 * k + 1) l₁)
    (listed₂ : TypicalRuns.Records (2 * (k + 1) + 1) l₂) :
    (ConditionalWeights.share l₂ (Typicality.weight q p) JudgingTogether.maj).part <
      (p + q) ^ 2 * (ConditionalWeights.share l₁ (Typicality.weight q p) JudgingTogether.maj).part := by
  rw [share_records listed₁, share_records listed₂, JudgingTogether.jury_share, JudgingTogether.jury_share]
  exact JudgingTogether.jury_improves p q k hq h

/-- Below-50% jury competence pushes non-error mass below any fraction on `TypicalRuns.Records`. -/
theorem judgingTogether_jury_error_tends_to_one (p q M : Nat) (below : p < q) :
    ∃ K, ∀ k ≥ K, ∀ l, TypicalRuns.Records (2 * k + 1) l →
      M * ((p + q) ^ (2 * k + 1) -
        (ConditionalWeights.share l (Typicality.weight q p) JudgingTogether.maj).part) <
        (p + q) ^ (2 * k + 1) :=
  match JudgingTogether.jury_error_tends_to_one p q M below with
  | ⟨K, hK⟩ => ⟨K, fun k hk l listed => by
      rw [share_records listed, JudgingTogether.jury_share]
      exact hK k hk⟩

/-- Unanimous correct share lower-bounds jury accuracy on `TypicalRuns.Records`. -/
theorem judgingTogether_unanimous_correct_le (p q k : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records (2 * k + 1) l) :
    p ^ (2 * k + 1) ≤ (p + q) ^ (2 * k + 1) -
      (ConditionalWeights.share l (Typicality.weight q p) JudgingTogether.maj).part := by
  rw [share_records listed, JudgingTogether.jury_share]
  exact JudgingTogether.unanimous_correct_le p q k

/-- Sequential information cascade exact error, right, and undecided shares on `TypicalRuns.Records`. -/
theorem cascadeError_cascade_masses (p q m : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records (2 * m) l) :
    ConditionalWeights.share l (Typicality.weight q p) (fun w => CascadeError.cascadeWrong (CascadeError.actsOf w)) =
        ⟨CascadeError.wrongMass p q m, (p + q) ^ (2 * m)⟩ ∧
      ConditionalWeights.share l (Typicality.weight q p) (fun w => CascadeError.cascadeRight (CascadeError.actsOf w)) =
        ⟨CascadeError.rightMass p q m, (p + q) ^ (2 * m)⟩ ∧
      ConditionalWeights.share l (Typicality.weight q p) (fun w => CascadeError.undecided (CascadeError.actsOf w)) =
        ⟨(2 * p * q) ^ m, (p + q) ^ (2 * m)⟩ := by
  rw [share_records listed (Typicality.weight q p) (fun w => CascadeError.cascadeWrong (CascadeError.actsOf w)),
    share_records listed (Typicality.weight q p) (fun w => CascadeError.cascadeRight (CascadeError.actsOf w)),
    share_records listed (Typicality.weight q p) (fun w => CascadeError.undecided (CascadeError.actsOf w))]
  exact CascadeError.cascade_masses p q m

/-- Heard majority share under cascade turns across `TypicalRuns.Records`. -/
theorem cascadeError_heard_share_turns (p q m : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records (2 * m + 1) l) :
    ConditionalWeights.share l (Typicality.weight q p)
        (fun w => JudgingTogether.maj ((CascadeError.hearing CascadeError.readingOf).acts w w.length)) =
      ⟨CascadeError.heardError p q m, (p + q) ^ (2 * m + 1)⟩ :=
  (share_records listed (Typicality.weight q p) _).trans (CascadeError.heard_share_turns p q m)

/-- Heard error share falls strictly below `q / (p + q)` when `q < p` on `TypicalRuns.Records`. -/
theorem cascadeError_heard_below_one (p q m : Nat) (hq : 0 < q) (h : q < p)
    {l : List (List Bool)} (listed : TypicalRuns.Records (2 * (m + 1) + 1) l) :
    (ConditionalWeights.share l (Typicality.weight q p)
        (fun w => JudgingTogether.maj ((CascadeError.hearing CascadeError.readingOf).acts w w.length))).part *
      (p + q) < q * (p + q) ^ (2 * (m + 1) + 1) := by
  rw [share_records listed, CascadeError.heard_share_turns]
  exact CascadeError.heard_below_one p q m hq h

/-- Constant scripted hearing reads only acts from member 2, instantiated along a `Run`. -/
theorem cascadeError_scripted_fixed_member {W : Type u} (r : Run (everyStep W Unit)) :
    (CascadeError.hearing (fun _ _ => true)).ReadsOnlyActsAlong 2 (r.state 0) :=
  CascadeError.scripted_fixed_member (r.state 0)

/-! ## Voted Elimination and Pooled Draws on Runs and Records -/

/-- Halving bound on mistakes against a realized hypothesis along an observation stream `Run`. -/
theorem votedElimination_realizable_halving {Q : Type} (H : List (Narrowing.Rule Q))
    (r : Run (everyStep (List (Narrowing.Observation Q)) Unit))
    {h : Narrowing.Rule Q} (listed : h ∈ H) (fits : Narrowing.Fits h (r.state 0)) :
    2 ^ VotedElimination.voteMisses H (r.state 0) ≤ H.length :=
  VotedElimination.realizable_halving H (r.state 0) listed fits

/-- Weighted majority expert bound along an observation stream `Run`. -/
theorem votedElimination_weighted_expert_bound {Q : Type} (H : List (Narrowing.Rule Q))
    {a b : Nat} (ba : b ≤ a) (r : Run (everyStep (List (Narrowing.Observation Q)) Unit))
    {h : Narrowing.Rule Q} (listed : h ∈ H) :
    let v := VotedElimination.voteMarks H a b [] (r.state 0)
    2 ^ Typicality.zeros v *
        (a ^ Typicality.ones (VotedElimination.marks h (r.state 0)) *
         b ^ Typicality.zeros (VotedElimination.marks h (r.state 0))) ≤
      H.length * (a ^ Typicality.ones v * (a + b) ^ Typicality.zeros v) :=
  VotedElimination.weighted_expert_bound H ba (r.state 0) listed

/-- Unit-weight ballots match remaining hypothesis counts along an observation stream `Run`. -/
theorem votedElimination_survivor_votes {Q : Type} (H : List (Narrowing.Rule Q))
    (r : Run (everyStep (List (Narrowing.Observation Q)) Unit)) (q : Q) (v : Bool) :
    VotedElimination.ballots H (VotedElimination.ruleWeight 1 0 (r.state 0)) q v =
      (Narrowing.revise (Narrowing.learn H (r.state 0)) (q, v)).length :=
  VotedElimination.survivor_votes H (r.state 0) q v

/-- Pooling preserves the expected return per step across any `TypicalRuns.Records`. -/
theorem pooledDraws_mean_kept (p q u d m : Nat) {T : Nat} {l : List (List Bool)}
    (listed : TypicalRuns.Records T l) :
    SurvivingDraws.weightedSum (PooledDraws.groups (m + 1) T) (PooledDraws.groupWeight p q)
        (SurvivingDraws.drawWeight (PooledDraws.pooled u d)) =
      (m + 1) ^ T * SurvivingDraws.weightedSum (PooledDraws.groups (m + 1) T) (PooledDraws.groupWeight p q)
        (SurvivingDraws.drawWeight (PooledDraws.lone u d)) ∧
    SurvivingDraws.weightedSum (PooledDraws.groups (m + 1) T) (PooledDraws.groupWeight p q)
        (SurvivingDraws.drawWeight (PooledDraws.lone u d)) =
      total l (fun w => Typicality.weight p q w * Typicality.weight u d w) * ((p + q) ^ m) ^ T ∧
    SurvivingDraws.weightedSum (PooledDraws.groups (m + 1) T) (PooledDraws.groupWeight p q) (fun _ => 1) =
      ((p + q) ^ (m + 1)) ^ T := by
  rw [TypicalRuns.total_listing listed (TypicalRuns.courses_records T)]
  exact PooledDraws.mean_kept p q u d m T

/-- Zero-factor branches eventually ruin even pooled draws across horizon `Run`s. -/
theorem pooledDraws_ruin_in_time (p q u m : Nat) (up : 0 < u) (qp : 0 < q)
    (r_step : Run (everyStep Nat Unit)) :
    ∃ N, ∀ T, N ≤ T →
      r_step.state 0 * Becoming.mass (PooledDraws.groups (m + 1) T) (PooledDraws.groupWeight p q)
        (fun c => decide (0 < SurvivingDraws.drawWeight (PooledDraws.pooled u 0) c)) <
      Becoming.mass (PooledDraws.groups (m + 1) T) (PooledDraws.groupWeight p q) (fun _ => true) :=
  PooledDraws.ruin_in_time p q u m up qp (r_step.state 0)

/-- Copied group draws offer no survival advantage over a lone draw across `TypicalRuns.Records`. -/
theorem pooledDraws_copied_no_gain (p q u m : Nat) (up : 0 < u) {T : Nat} {l : List (List Bool)}
    (listed : TypicalRuns.Records T l) :
    Becoming.mass (PooledDraws.groups (m + 1) T)
        (SurvivingDraws.drawWeight (SurvivingDraws.copyWeight (PooledDraws.bit p q)))
        (fun c => decide (0 < SurvivingDraws.drawWeight (PooledDraws.pooled u 0) c)) =
      Becoming.mass l (Typicality.weight p q) (fun w => decide (0 < Typicality.weight 2 0 w)) ∧
    Becoming.mass (PooledDraws.groups (m + 1) T)
        (SurvivingDraws.drawWeight (SurvivingDraws.copyWeight (PooledDraws.bit p q)))
        (fun _ => true) = (p + q) ^ T := by
  rw [mass_records listed]
  exact PooledDraws.copied_no_gain p q u m T up

/-- Pooled positive draws outpace lone draws asymptotically across horizon runs. -/
theorem pooledDraws_pooled_ahead (p q u d m : Nat) (pp : 0 < p) (qp : 0 < q) (up : 0 < u)
    (dp : 0 < d) (ne : u ≠ d) (r_bound : Run (everyStep Nat Unit)) :
    ∃ C, ∀ T, T * Becoming.mass (PooledDraws.groups (m + 1 + 1) T) (PooledDraws.groupWeight p q)
        (fun c => decide (SurvivingDraws.drawWeight (PooledDraws.pooled u d) c ≤
          (m + 1 + 1) ^ T * SurvivingDraws.drawWeight (PooledDraws.lone u d) c)) ≤
      (C + r_bound.state 0 - r_bound.state 0) * ((p + q) ^ (m + 1 + 1)) ^ T :=
  match PooledDraws.pooled_ahead p q u d m pp qp up dp ne with
  | ⟨C, hC⟩ => ⟨C, fun T => by rw [Nat.add_sub_cancel]; exact hC T⟩

/-! ## Search, Internal Models, Pair Forgiveness, Reading Loops, and Shared Codes -/

/-- Fresh search policies satisfy freshness along observation-prefix runs. -/
theorem noFreeSearch_fresh_on_runs {K : Type} {ks : List K} {next : List (K × Bool) → K}
    (fresh : NoFreeSearch.Fresh ks next) (_r : Run (everyStep (List (K × Bool)) Unit)) :
    NoFreeSearch.FreshOnRuns ks next :=
  NoFreeSearch.fresh_on_runs fresh

/-- Freshness on search runs requires candidate keys to be distinct. -/
theorem noFreeSearch_fresh_distinct {K : Type} (ks : List K) (next : List (K × Bool) → K)
    (fresh : NoFreeSearch.FreshOnRuns ks next) (_r : Run (everyStep (List (K × Bool)) Unit)) :
    Distinct ks :=
  NoFreeSearch.fresh_distinct ks next fresh

/-- Any two fresh searchers have identical aggregate performance along their `NoFreeSearch.run` executions. -/
theorem noFreeSearch_same_performance {K : Type} [DecidableEq K] (ks : List K)
    (next next' : List (K × Bool) → K)
    (fresh : NoFreeSearch.FreshOnRuns ks next) (fresh' : NoFreeSearch.FreshOnRuns ks next')
    {m : Nat} (le : m ≤ ks.length) (perf : List Bool → Nat)
    (stepRun : (List (K × Bool) → K) → (K → Bool) → Run (everyStep (List (K × Bool)) Unit))
    (hstep : ∀ f h, (stepRun f h).state m = NoFreeSearch.run f h m) :
    total (FreeMass.labelTables ks) (fun h => perf (((stepRun next h).state m).map Prod.snd)) =
      total (FreeMass.labelTables ks) (fun h => perf (((stepRun next' h).state m).map Prod.snd)) :=
  have e₁ : (fun h => perf (((stepRun next h).state m).map Prod.snd)) =
      (fun h => perf ((NoFreeSearch.run next h m).map Prod.snd)) :=
    funext fun h => congrArg perf (congrArg (List.map Prod.snd) (hstep next h))
  have e₂ : (fun h => perf (((stepRun next' h).state m).map Prod.snd)) =
      (fun h => perf ((NoFreeSearch.run next' h m).map Prod.snd)) :=
    funext fun h => congrArg perf (congrArg (List.map Prod.snd) (hstep next' h))
  e₁ ▸ e₂ ▸ NoFreeSearch.same_performance ks next next' fresh fresh' le perf

/-- Held regulators agreeing at step 1 agree at all later steps of their `Law.run b.step` courses. -/
theorem internalModel_held_blind {I S A E : Type} (b : Blanket.Blanketed I S A E)
    {o : S} {x y : Blanket.Parts I S A E}
    (heldX : RequisiteVariety.HeldAt b o x) (heldY : RequisiteVariety.HeldAt b o y)
    (start : BlanketCouplings.agentParts ((Law.run b.step x).state 1) =
      BlanketCouplings.agentParts ((Law.run b.step y).state 1)) (k : Nat) :
    BlanketCouplings.agentParts ((Law.run b.step x).state (1 + k)) =
      BlanketCouplings.agentParts ((Law.run b.step y).state (1 + k)) :=
  InternalModel.held_blind b heldX heldY start k

/-- Held steps read the external state via the frozen orbit along `Law.run b.step`. -/
theorem internalModel_held_in_reading {I S A E : Type} (b : Blanket.Blanketed I S A E)
    {o : S} {x : Blanket.Parts I S A E} (held : RequisiteVariety.HeldAt b o x) (k : Nat) :
    InternalModel.FrozenReading b o x
      (BlanketCouplings.agentParts ((Law.run b.step x).state (1 + k)))
      ((Law.run b.step x).state (1 + k)).external :=
  InternalModel.held_in_reading b held k

/-- A return of `Law.run (InternalModel.frozen b o)` forces a periodic world state on `Law.run b.step`. -/
theorem internalModel_world_period {I S A E : Type} (b : Blanket.Blanketed I S A E)
    (detects : RequisiteVariety.Detects b) {o : S} {x : Blanket.Parts I S A E}
    (held : RequisiteVariety.HeldAt b o x) {k : Nat}
    (back : (Law.run (InternalModel.frozen b o)
        (BlanketCouplings.agentParts ((Law.run b.step x).state 1))).state k =
      BlanketCouplings.agentParts ((Law.run b.step x).state 1)) (m : Nat) :
    ((Law.run b.step x).state (1 + (m + k))).external = ((Law.run b.step x).state (1 + m)).external :=
  InternalModel.world_period b detects held back m

/-- Clean mutual play swaps state in one step of `Law.run`. -/
theorem pairForgiveness_clean_strict (s : PairForgiveness.Actions) :
    (Law.run (fun t => PairForgiveness.step t PairForgiveness.DD PairForgiveness.DD) s).state 1 = (s.2, s.1) :=
  PairForgiveness.clean_strict s

/-- Endpoint cooperation mass floor across paired step runs. -/
theorem pairForgiveness_endpoint_floor (p q g h : Nat) (s : PairForgiveness.Actions) (n : Nat)
    (r : Run (everyStep Nat Unit)) (hr : ∀ k, r.state k = PairForgiveness.C p q g h s k) :
    PairForgiveness.U q g * PairForgiveness.B p q g h ^ n ≤ r.state (n + 1) := by
  rw [hr (n + 1)]
  exact PairForgiveness.endpoint_floor p q g h s n

/-- Miss-return mass bound across paired step runs. -/
theorem pairForgiveness_miss_return (p q g h : Nat) (s : PairForgiveness.Actions) (n : Nat)
    (r : Run (everyStep Nat Unit)) (hr : ∀ k, r.state k = PairForgiveness.A p q g h s k) :
    r.state n ≤ (PairForgiveness.B p q g h - PairForgiveness.U q g) ^ n := by
  rw [hr n]
  exact PairForgiveness.miss_return p q g h s n

/-- Kept reading loop induces a `Frame.ClosedUnder` soundness invariant on a `Generative.Process`. -/
theorem readingLoop_closed_of_keptBy {W M A O : Type}
    {world : W → A → W → Prop} {sense : W → O} {update : M → A → O → M}
    {B : M → W → Prop} (kept : ReadingLoop.KeptBy world sense update B) (act : M → A)
    (P : Generative.Process (W × M) Unit)
    (hP : ∀ x y, P.step x () y ↔ ReadingLoop.joint world sense update act x y) :
    ClosedUnder (fun x y => ∃ a, P.step x a y) (ReadingLoop.Sound B) :=
  fun _ _ ⟨_, hxy⟩ hsound => ReadingLoop.closed_of_keptBy kept act ((hP _ _).mp hxy) hsound

/-- Keeping and continuing together characterize enabled actions on a `ReadingLoop` `Run`. -/
theorem readingLoop_keeps_continues_iff {W M A O : Type}
    {world : W → A → W → Prop} {sense : W → O} {update : M → A → O → M}
    {B : M → W → Prop} {K : W → Prop} (kept : ReadingLoop.KeptBy world sense update B) (act : M → A)
    (_P : Generative.Process (W × M) Unit) :
    (ReadingLoop.Keeps world sense update B K act ∧ ReadingLoop.Continues world sense update B act) ↔
      ∀ m, ReadingLoop.LeadsIntoEnabled world B K m (act m) :=
  ReadingLoop.keeps_continues_iff kept act

/-- Two blanketed `Law.run` courses connected by a step-preserving relation sense and act alike forever. -/
theorem readingLoop_observed_alike {I₁ I₂ S A E : Type}
    (b₁ : Blanket.Blanketed I₁ S A E) (b₂ : Blanket.Blanketed I₂ S A E)
    (R : Blanket.Parts I₁ S A E → Blanket.Parts I₂ S A E → Prop)
    (steps : ∀ x₁ x₂, R x₁ x₂ → R (b₁.step x₁) (b₂.step x₂))
    (observed : ∀ x₁ x₂, R x₁ x₂ → x₁.sensory = x₂.sensory ∧ x₁.active = x₂.active)
    {x₁ : Blanket.Parts I₁ S A E} {x₂ : Blanket.Parts I₂ S A E} (related : R x₁ x₂) :
    ∀ n, ((Law.run b₁.step x₁).state n).sensory = ((Law.run b₂.step x₂).state n).sensory ∧
      ((Law.run b₁.step x₁).state n).active = ((Law.run b₂.step x₂).state n).active :=
  ReadingLoop.observed_alike b₁ b₂ R steps observed related

/-- A faithful candidate inside a `Q`-invariant external state preserves `Fitting ∧ Q` along `Law.process L.law.step`. -/
theorem readingLoop_fitting_closed {H S A E : Type} [DecidableEq S]
    (L : ReadingLoop.Loop H S A E) {h : H} {Q : E → Prop}
    (stays : ∀ s a e, Q e → Q (L.move s a e))
    (faithful : ∀ s a e, Q e → L.answer s a e = L.predict h s a) :
    ClosedUnder (fun x y => (Law.process L.law.step).step x () y)
      (fun x => L.Fitting h x ∧ Q x.external) :=
  ReadingLoop.Loop.fitting_closed L stays faithful

/-- Imposing a shared code preserves exchange symmetries on `World`-indexed configurations. -/
theorem sharedCodes_impose_keeps_exchange {I : Type u} {M : Type v} {F : Type w}
    (c : M → F) (π : I → I) (_r : Run (everyStep (I → M → F) Unit)) :
    SharedCodes.KeepsExchange (SharedCodes.impose (I := I) c) π :=
  SharedCodes.impose_keeps_exchange c π

/-- Coining a fresh symbol under broadcast updates reaches distinct meanings along a broadcast `Run`. -/
theorem sharedCodes_coined_returns {I : Type u} {M : Type v} {F : Type w}
    [DecidableEq I] [DecidableEq M] {all : List I} (every : ∀ i, i ∈ all)
    {c : M → F} {m m' : M} (ne : m' ≠ m) (o : I) {x : F} (fresh : x ≠ c m')
    (X : I → M → F) (j : I) (r : Run (everyStep (I → M → F) Unit))
    (hr : r.state 1 = SharedCodes.runBy SharedCodes.always (SharedCodes.broadcast o m all)
      (SharedCodes.coin o m x (SharedCodes.impose c X))) :
    r.state 1 j m ≠ r.state 1 j m' := by
  rw [hr]
  exact SharedCodes.coined_returns every ne o fresh X j

/-- Majority aggregation across agents picks an existing agent's code on a configuration `Run`. -/
theorem sharedCodes_majority_held {I : Type u} {M : Type v} {F : Type w} [DecidableEq F]
    (all : List I) (r : Run (everyStep (I → M → F) Unit)) (i : I) (m : M) :
    ∃ j, SharedCodes.majority all (r.state 0) i m = r.state 0 j m :=
  SharedCodes.majority_held all (r.state 0) i m

/-! ## Tree Webs and Social Aggregation on Runs and Records -/

/-- Every prefix of `TypicalRuns.Records (TreeWeb.len n)` corresponds to a unique tree configuration. -/
theorem treeWeb_code_count_once (n : Nat) {l : List (List Bool)}
    (listed : TypicalRuns.Records (TreeWeb.len n) l) (w : List Bool) (mem : w ∈ l) :
    ((TreeThreshold.confs n).map TreeWeb.code).count w = 1 :=
  TreeWeb.code_count_once n w (((listed.2 w).trans ((TypicalRuns.courses_records (TreeWeb.len n)).2 w).symm).mp mem)

/-- Kept tree paths to any two vertices positively correlate along `TreeWeb` ensembles on a `Run`. -/
theorem treeWeb_keptPaths_correlate (p q n : Nat) (u v : TreeWeb.Vertex n)
    (_r : Run (everyStep (TreeWeb.Vertex n) Unit)) :
    let M := Becoming.mass (TreeThreshold.confs n) (Typicality.weight p q)
    let A := fun t => TreeWeb.keptPathTo n t u
    let B := fun t => TreeWeb.keptPathTo n t v
    M A * M B ≤ M (fun t => A t && B t) * TreeThreshold.whole p q n ∧
    M (fun t => !A t) * M (fun t => !B t) ≤ M (fun t => !A t && !B t) * TreeThreshold.whole p q n :=
  TreeWeb.keptPaths_correlate p q n u v

/-- Root reachability share is monotone in natural link ratio along `TreeWeb` depth runs. -/
theorem treeWeb_reached_share_mono {p q p' q' : Nat} (order : p * q' ≤ p' * q)
    (r : Run (everyStep Nat Unit)) :
    TreeThreshold.reached p q (r.state 0) * TreeThreshold.whole p' q' (r.state 0) ≤
      TreeThreshold.reached p' q' (r.state 0) * TreeThreshold.whole p q (r.state 0) :=
  TreeWeb.reached_share_mono order (r.state 0)

/-- Pairwise majority on two alternatives satisfies Pareto, IIA, and non-dictatorship across `ruleRun`s. -/
theorem arrowAggregation_two_alternatives_majority :
    (∀ hist t x y, (∀ v, ArrowAggregation.Strict (hist t v) x y) →
      ArrowAggregation.Strict ((ruleRun ArrowAggregation.majorityTwo hist).state t) x y) ∧
    (∀ hist₁ hist₂ t₁ t₂ x y,
      (∀ v, ArrowAggregation.view (hist₁ t₁ v) x y = ArrowAggregation.view (hist₂ t₂ v) x y) →
      ArrowAggregation.view ((ruleRun ArrowAggregation.majorityTwo hist₁).state t₁) x y =
        ArrowAggregation.view ((ruleRun ArrowAggregation.majorityTwo hist₂).state t₂) x y) ∧
    (∀ v, ¬ ArrowAggregation.Dictates ArrowAggregation.majorityTwo v) :=
  ⟨fun hist t x y s => ArrowAggregation.two_alternatives_majority.1 (hist t) x y s,
   fun hist₁ hist₂ t₁ t₂ x y a => ArrowAggregation.two_alternatives_majority.2.1 (hist₁ t₁) (hist₂ t₂) x y a,
   ArrowAggregation.two_alternatives_majority.2.2⟩

/-- Projection onto voter `v` satisfies Pareto, IIA, and dictatorship along `ruleRun`s. -/
theorem arrowAggregation_projection_laws {A V : Type} (v : V) :
    (∀ hist t x y, (∀ v', ArrowAggregation.Strict (hist t v') x y) →
      ArrowAggregation.Strict ((ruleRun (ArrowAggregation.projection (A := A) v) hist).state t) x y) ∧
    (∀ hist₁ hist₂ t₁ t₂ x y,
      (∀ v', ArrowAggregation.view (hist₁ t₁ v') x y = ArrowAggregation.view (hist₂ t₂ v') x y) →
      ArrowAggregation.view ((ruleRun (ArrowAggregation.projection (A := A) v) hist₁).state t₁) x y =
        ArrowAggregation.view ((ruleRun (ArrowAggregation.projection (A := A) v) hist₂).state t₂) x y) ∧
    ArrowAggregation.Dictates (ArrowAggregation.projection (A := A) v) v :=
  ⟨fun hist t x y s => (ArrowAggregation.projection_laws (A := A) v).1 (hist t) x y s,
   fun hist₁ hist₂ t₁ t₂ x y a => (ArrowAggregation.projection_laws (A := A) v).2.1 (hist₁ t₁) (hist₂ t₂) x y a,
   (ArrowAggregation.projection_laws (A := A) v).2.2⟩

/-- Lexicographic two-voter aggregation satisfies Pareto, IIA, and dictatorship of `false` along `ruleRun`s. -/
theorem arrowAggregation_lex_laws {A : Type} :
    (∀ hist t x y, (∀ v', ArrowAggregation.Strict (hist t v') x y) →
      ArrowAggregation.Strict ((ruleRun (ArrowAggregation.lexRule (A := A)) hist).state t) x y) ∧
    (∀ hist₁ hist₂ t₁ t₂ x y,
      (∀ v', ArrowAggregation.view (hist₁ t₁ v') x y = ArrowAggregation.view (hist₂ t₂ v') x y) →
      ArrowAggregation.view ((ruleRun (ArrowAggregation.lexRule (A := A)) hist₁).state t₁) x y =
        ArrowAggregation.view ((ruleRun (ArrowAggregation.lexRule (A := A)) hist₂).state t₂) x y) ∧
    ArrowAggregation.Dictates (ArrowAggregation.lexRule (A := A)) false :=
  ⟨fun hist t x y s => (ArrowAggregation.lex_laws (A := A)).1 (hist t) x y s,
   fun hist₁ hist₂ t₁ t₂ x y a => (ArrowAggregation.lex_laws (A := A)).2.1 (hist₁ t₁) (hist₂ t₂) x y a,
   (ArrowAggregation.lex_laws (A := A)).2.2⟩

end Becoming.ConnectivityInstances
