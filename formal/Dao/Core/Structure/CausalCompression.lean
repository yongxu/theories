import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.Carrier
import Dao.Core.Structure.SurgicalIntervention
import Dao.Core.Kernel.Continuation

set_option genInjectivity false

/-!
# Causal Compression, Minimal Quotients & Open Codebook Limits

**Main theorem.** `minimalCausalQuotientUniversal`: given a map `qMin` whose fibers are the
`CausalEquiv` classes under `ModularWriteIsolated`, every causally closed quotient refines
`qMin`, `qMin` itself is a causal quotient (and a `ModularSurgicalQuotient` when equipped with a
section), and it satisfies the pairwise-separation size lower bound.

Constructive (`Init` + `Dao.Core.*` only) mathematical core of causal compression,
reusing `Dao.Core.Kernel.{Arithmetic, Unfolding, Observation, Fixpoint, Openness, Boundaries,
Continuation}` and `Dao.Core.Structure.{Carrier, SurgicalIntervention, OrderAndCycles}` without
duplication:

1. **`CausalCompressionSystem` & `CompressionPoint`:**
   Bundles carrier, passive and surgical dynamics (`ModularSystem`, `doStep`, `passiveStep`),
   causal-scope write-isolation (`ModularWriteIsolated`), target observable `eval`, quotient map
   `quot`, and description/metabolic cost ledger; `CompressionPoint` adds a zero-blackbox
   constructive unfolding/section, causal & surgical closure, and reuse leverage accounting.
2. **Coarsest Causal Quotient & Cross-Context Pareto Frontier (`minimalCausalQuotientUniversal`,
   `paretoFrontierNoGlobalCodebook`):**
   - `CausalEquiv` via `Fixpoint.Gfp` bisimulation over `eval`, `passiveStep`, and admissible
     `doStep` interventions;
   - Given a map `qMin` whose fibers are the classes of `CausalEquiv` (a premise): every causally
     closed quotient refines it, factors onto it when that quotient has a section, and obeys the
     `OrderAndCycles.cardLowerBoundOfPairwiseSep` size bound;
   - If two codebooks `a`, `b` each miss the budget of a context where the other meets it, no total
     order is safe (`OrderAndCycles.totalRefutesCrossedRelations`), neither of the two meets both
     budgets, and both lie on `Observation.Frontier` of `{a, b}`. Other codebooks are not treated.
3. **Metabolic Coalescence Leverage Threshold (`coalescenceLeverageThresholdIff`):**
   Exact subtraction-free `Nat` characterization of `c_def + k * c_ref + c_drift < k * c_inline`
   in terms of positive per-use gain `c_ref < c_inline` and minimal reuse count
   `(c_def + c_drift) / (c_inline - c_ref) + 1 ≤ k`.
4. **Hierarchical `L0 -> L1 -> L2` Compression (`hierarchicalCompressionBeatsFlat`):**
   If `cDef1 + b + r * cRef1 < r * b` and `cDef2 + r * cRef1 + m * cRef2 < m * (r * cRef1)`, the
   cost of 2-level nested compression is below each of three flat costs (uncompressed `L0`,
   `L1`-only, `L2`-only).
5. **Constructive Alpha Representation Invariance (`alphaRepresentationInvariance`):**
   Using `SituationOperator.CarrierBijection` directly (zero Mathlib `Equiv`), simultaneous label
   bijections (`σS`, `σQ`, `σI`, `σO`) preserve causal fidelity, passive & surgical closure,
   `ModularWriteIsolated`, `CausalEquiv`, metabolic/MDL costs, and Pareto frontiers identically.
6. **Four Counterexamples (Razors) & a List of Limits (`noUltimateStaticCodebook`):**
   - `degenerateConstantNotFaithful`: collapsing to `Unit` destroys distinction (`FiberSplit`);
   - `coCauseCorrelationTornBySurgery`: `ConfoundedRoosterModel` passively closed, torn by `do(X ← true)`;
   - `zeroLeverageAliasNotOptimal`: alias with zero/negative net savings dominated by unfolding;
   - `crossedContextNoSingleOptimalCodebook`: one 2-by-2 cost table, no codebook fits both contexts;
   - `noUltimateStaticCodebook`: seven separate facts in one conjunction. They are pigeonhole
     collisions (`natPigeonholeBounded`), the diagonal gap (`gapUnsaid`), no complete family of
     predicates, no finite stock for infinitely many pairwise distinct patterns,
     `Unfolds.neverReturns`, blindness of a sound prefix monitor (`soundPrefixMonitorPassesBad`),
     and a pair: the Boolean `unfolding` is an `Unfolds`, and every extension built by
     `openByProbe` breaks sealing. It does not say which compression is optimal, and it
     is not one claim about codebooks.

All definitions and theorems depend only on `Init` and `Dao.Core.*`.
Not proved (Rule 2 / `验 ⊭` / `独 ⊭`): whether any empirical system realizes a given
`CausalCompressionSystem` or `ModularWriteIsolated` scope.
-/

namespace Dao.Core.Structure.CausalCompression

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Core.WenSemantics.SituationOperator
open Dao.Core.Structure.SurgicalIntervention

universe u v w z q x u' v' w' q' x'

/-! ## 1. `CausalCompressionSystem`, `CausalEquiv` & `CompressionPoint` -/

/-- Causal compression system bundling carrier `S`, quotient carrier `Q`, modular surgical
channels `Idx`, dynamics (`modular`, `sys`), surgical scope (`causalScope`, `interventions`),
readout `eval : S → Out`, quotient map `quot : S → Q`, and description/metabolic costs. -/
structure CausalCompressionSystem
    (S : Type u) (Q : Type x) (Idx : Type v) (Val : Idx → Type w) (Mech : Type z) (Out : Type q) where
  modular : ModularSystem S Idx Val Mech
  sys : Idx → Mech
  causalScope : Idx → Idx → Prop
  interventions : Idx → Mech → Prop
  eval : S → Out
  quot : S → Q
  codebookCost : Nat
  evalStepCost : S → Nat
  compressedStepCost : Q → Nat

/-- Underlying causal faithfulness and closure predicate for any candidate quotient `q : S → Q'`
over the dynamics, surgical interventions, and readout of `C`. -/
structure IsCausalQuotient
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    {Q' : Type x'} (q : S → Q') : Prop where
  evalClosed : ∀ s t, q s = q t → C.eval s = C.eval t
  passiveClosed : PassiveClosed q (passiveStep C.modular C.sys)
  surgicalClosed : SurgicalFiberClosure q C.modular C.sys C.interventions

/-- `C` itself is a causally and surgically faithful compression system when its own `C.quot`
satisfies `IsCausalQuotient C C.quot` and `C.modular` obeys `ModularWriteIsolated`. -/
def CausalCompressionSystem.IsFaithful
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) : Prop :=
  IsCausalQuotient C C.quot ∧
    ModularWriteIsolated C.modular C.sys C.causalScope C.interventions

/-- Monotone bisimulation step operator on `S × S → Prop` for `eval`, passive dynamics, and
all admissible surgical interventions `do(i ← m')`. -/
def causalBisimStep
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    (R : S × S → Prop) (p : S × S) : Prop :=
  C.eval p.1 = C.eval p.2 ∧
  R (passiveStep C.modular C.sys p.1, passiveStep C.modular C.sys p.2) ∧
  ∀ i m', C.interventions i m' →
    R (doStep C.modular C.sys i m' p.1, doStep C.modular C.sys i m' p.2)

theorem causalBisimStepMono
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) :
    MonotoneOp (causalBisimStep C) :=
  fun _ _ hSub _ ⟨hEval, hPass, hDo⟩ =>
    ⟨hEval, hSub _ hPass, fun i m' hi => hSub _ (hDo i m' hi)⟩

/-- Greatest causal & surgical bisimulation (`Gfp`) over `C`: two states are causally equivalent
iff no observation, passive transition, or admissible surgical intervention separates them. -/
def CausalEquiv
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) (s t : S) : Prop :=
  Gfp (causalBisimStep C) (s, t)

theorem causalEquivRefl
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) (s : S) : CausalEquiv C s s :=
  ⟨fun p => p.1 = p.2,
   fun _ hEq => ⟨congrArg C.eval hEq, congrArg (passiveStep C.modular C.sys) hEq,
     fun i m' _ => congrArg (doStep C.modular C.sys i m') hEq⟩,
   rfl⟩

theorem causalEquivSymm
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) {s t : S}
    (h : CausalEquiv C s t) : CausalEquiv C t s := by
  rcases h with ⟨K, hPost, hst⟩
  refine ⟨fun p => K (p.2, p.1), ?_, hst⟩
  intro ⟨a, b⟩ hab
  have hStep := hPost (b, a) hab
  exact ⟨hStep.1.symm, hStep.2.1, fun i m' hi => hStep.2.2 i m' hi⟩

theorem causalEquivTrans
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) {s t r : S}
    (h1 : CausalEquiv C s t) (h2 : CausalEquiv C t r) : CausalEquiv C s r := by
  rcases h1 with ⟨K₁, hPost₁, hst⟩
  rcases h2 with ⟨K₂, hPost₂, htr⟩
  let K : S × S → Prop := fun p => ∃ y, K₁ (p.1, y) ∧ K₂ (y, p.2)
  refine ⟨K, ?_, ⟨t, hst, htr⟩⟩
  intro ⟨a, c⟩ ⟨b, hab, hbc⟩
  have s1 := hPost₁ (a, b) hab
  have s2 := hPost₂ (b, c) hbc
  exact ⟨s1.1.trans s2.1,
    ⟨passiveStep C.modular C.sys b, s1.2.1, s2.2.1⟩,
    fun i m' hi => ⟨doStep C.modular C.sys i m' b, s1.2.2 i m' hi, s2.2.2 i m' hi⟩⟩

theorem causalEquivFixed
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) {s t : S} :
    CausalEquiv C s t ↔ causalBisimStep C (Gfp (causalBisimStep C)) (s, t) :=
  gfpFixed (causalBisimStepMono C) (s, t)

/-- Any causally closed quotient `q` refines `CausalEquiv C`: `q s = q t → CausalEquiv C s t`. -/
theorem causalQuotientRefinesCausalEquiv
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out) {Q' : Type x'} (q : S → Q')
    (hq : IsCausalQuotient C q) {s t : S} (hEq : q s = q t) :
    CausalEquiv C s t := by
  have hPassFunc : ∀ a b, q a = q b → q (passiveStep C.modular C.sys a) = q (passiveStep C.modular C.sys b) :=
    (passiveClosedIffFiberFunctional q (passiveStep C.modular C.sys)).mp hq.passiveClosed
  refine ⟨fun p => q p.1 = q p.2, ?_, hEq⟩
  intro ⟨a, b⟩ hab
  exact ⟨hq.evalClosed a b hab, hPassFunc a b hab, fun i m' hi => hq.surgicalClosed i m' hi a b hab⟩

/-- **Zero-Blackbox Compression Point (`CompressionPoint`):**
A named reusable causal abstraction over `C` carrying:
1. **Zero-blackbox constructive unfolding**: explicit `unfold : Code → Body`, `encode : S → Code`,
   `sectionMap : Code → S`, and transparent `decodeBody : Body → Out` recovering `eval` without
   any hidden blackbox;
2. **Causal closure + surgical isolation**: `IsCausalQuotient C encode` and `ModularWriteIsolated`;
3. **Reuse leverage accounting**: `uses` (`k`), `inlineCost` (`c_inline`), `defCost` (`c_def`),
   `refCost` (`c_ref`), `driftCost` (`c_drift`), and net leverage certificate. -/
structure CompressionPoint
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    (Code : Type u') (Body : Type v') where
  encode : S → Code
  sectionMap : Code → S
  sectionBack : ∀ c : Code, encode (sectionMap c) = c
  unfold : Code → Body
  decodeBody : Body → Out
  zeroBlackboxSound : ∀ s : S, decodeBody (unfold (encode s)) = C.eval s
  causalClosed : IsCausalQuotient C encode
  writeIsolated : ModularWriteIsolated C.modular C.sys C.causalScope C.interventions
  uses : Nat
  inlineCost : Nat
  defCost : Nat
  refCost : Nat
  driftCost : Nat
  earnsLeverage : defCost + uses * refCost + driftCost < uses * inlineCost

/-- Total inline unfolding cost `k * c_inline` across `k` occurrences. -/
def inlineTotalCost (k cInline : Nat) : Nat := k * cInline

/-- Total coalesced cost `c_def + k * c_ref + c_drift` for a compression point used `k` times. -/
def coalescedTotalCost (cDef k cRef cDrift : Nat) : Nat := cDef + k * cRef + cDrift

/-- Strict metabolic/MDL coalescence condition: coalesced cost is strictly below inline cost. -/
def EarnsCoalescence (k cInline cDef cRef cDrift : Nat) : Prop :=
  coalescedTotalCost cDef k cRef cDrift < inlineTotalCost k cInline

/-- Net metabolic savings (`inlineTotalCost - coalescedTotalCost`). -/
def netCoalescenceSavings (k cInline cDef cRef cDrift : Nat) : Nat :=
  inlineTotalCost k cInline - coalescedTotalCost cDef k cRef cDrift

theorem CompressionPoint.positiveNetSavings
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    {C : CausalCompressionSystem S Q Idx Val Mech Out}
    {Code : Type u'} {Body : Type v'}
    (P : CompressionPoint C Code Body) :
    1 ≤ netCoalescenceSavings P.uses P.inlineCost P.defCost P.refCost P.driftCost :=
  subPosOfLt P.earnsLeverage

/-! ## 2. Mother Theorem 1: Universal Minimal Causal Quotient & Cross-Context Pareto Frontier -/

/-- **Mother Theorem 1a (`minimalCausalQuotientUniversal`, P1 construction, `0` axioms):**
For a fixed dynamical + surgical system `C` with `ModularWriteIsolated`:
1. Every causally closed quotient `q : S → Q'` refines `CausalEquiv C`;
2. Any realization `qMin : S → QMin` of `CausalEquiv C` (`qMin s = qMin t ↔ CausalEquiv C s t`)
   is itself causally closed (`IsCausalQuotient C qMin`) and induces a `ModularSurgicalQuotient`
   whenever `qMin` admits a section `secMin`;
3. **Universal property**: `qMin` factors uniquely through any causally closed quotient `q` with a
   section `sec` (`∀ s, qMin s = (qMin ∘ sec) (q s)`), and any two realizations have identical kernels;
4. **Cardinality minimality**: for any finite `CausalEquiv`-separated transversal `reps : List S`,
   every causally closed quotient `q` mapping `reps` into `ys : List Q'` obeys `reps.length ≤ ys.length`. -/
@[pillar P1 construction, refines Dao.Core.Structure.SurgicalIntervention.surgicalQuotientExistsIff]
theorem minimalCausalQuotientUniversal
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    (hIso : ModularWriteIsolated C.modular C.sys C.causalScope C.interventions)
    {QMin : Type u'} (qMin : S → QMin)
    (hRealizes : ∀ s t, qMin s = qMin t ↔ CausalEquiv C s t) :
    (∀ {Q' : Type x'} (q : S → Q'), IsCausalQuotient C q → ∀ s t, q s = q t → qMin s = qMin t) ∧
    IsCausalQuotient C qMin ∧
    (∀ secMin : QMin → S, (∀ k, qMin (secMin k) = k) →
      ModularSurgicalQuotient qMin C.modular C.sys C.causalScope C.interventions) ∧
    (∀ {Q' : Type x'} (q : S → Q') (sec : Q' → S),
      IsCausalQuotient C q → (∀ k, q (sec k) = k) →
      ∃ factor : Q' → QMin,
        (∀ s, qMin s = factor (q s)) ∧
        (∀ g : Q' → QMin, (∀ s, qMin s = g (q s)) → ∀ k, g k = factor k)) ∧
    (∀ {Q' : Type x'} (q : S → Q') {reps : List S} {ys : List Q'},
      IsCausalQuotient C q → DistinctUnder (CausalEquiv C) reps →
      (∀ s, s ∈ reps → q s ∈ ys) →
      reps.length ≤ ys.length) := by
  have hCoarsest : ∀ {Q' : Type x'} (q : S → Q'), IsCausalQuotient C q →
      ∀ s t, q s = q t → qMin s = qMin t :=
    fun q hq s t hEq => (hRealizes s t).mpr (causalQuotientRefinesCausalEquiv C q hq hEq)
  have hEvalMin : ∀ s t, qMin s = qMin t → C.eval s = C.eval t := fun s t hEq =>
    ((causalEquivFixed C).mp ((hRealizes s t).mp hEq)).1
  have hPassMin : PassiveClosed qMin (passiveStep C.modular C.sys) :=
    (passiveClosedIffFiberFunctional qMin (passiveStep C.modular C.sys)).mpr fun s t hEq =>
      (hRealizes _ _).mpr ((causalEquivFixed C).mp ((hRealizes s t).mp hEq)).2.1
  have hSurgMin : SurgicalFiberClosure qMin C.modular C.sys C.interventions :=
    fun i m' hi s t hEq =>
      (hRealizes _ _).mpr (((causalEquivFixed C).mp ((hRealizes s t).mp hEq)).2.2 i m' hi)
  have hIsQuotMin : IsCausalQuotient C qMin := ⟨hEvalMin, hPassMin, hSurgMin⟩
  refine ⟨@hCoarsest, hIsQuotMin, ?_, ?_, ?_⟩
  · intro secMin hBack
    exact (surgicalQuotientExistsIff qMin secMin hBack C.modular C.sys C.causalScope C.interventions).mpr
      ⟨hSurgMin, hIso⟩
  · intro Q' q sec hq hBack
    refine ⟨fun k => qMin (sec k), ?_, ?_⟩
    · intro s
      exact hCoarsest q hq s (sec (q s)) (hBack (q s)).symm
    · intro g hg k
      exact (congrArg g (hBack k)).symm.trans (hg (sec k)).symm
  · intro Q' q reps ys hq hSep hCover
    exact cardLowerBoundOfPairwiseSep
      (causalEquivRefl C) (fun h => causalEquivSymm C h) hSep q hCover
      (fun x y _ _ hEq => causalQuotientRefinesCausalEquiv C q hq hEq)

/-- Pareto dominance between codebooks over a context family `C` with per-context cost `cost`. -/
def ParetoBetter {Ctx : Type u} {CB : Type v}
    (cost : Ctx → CB → Nat) (b a : CB) : Prop :=
  (∀ c, cost c b ≤ cost c a) ∧ ∃ c, cost c b < cost c a

/-- **Mother Theorem 1b (`paretoFrontierNoGlobalCodebook`, P3 obstruction, `0` axioms):**
Whenever two contexts `c₁, c₂` cross on two eligible codebooks `a, b` (`live c₁ a ∧ ¬ live c₁ b`
and `live c₂ b ∧ ¬ live c₂ a`, i.e. `cost c x ≤ budget c`):
1. By `OrderAndCycles.totalRefutesCrossedRelations`, no total ranking `le` (or scalar score)
   preserves feasibility across both contexts;
2. With `cost c₁ a < cost c₁ b` and `cost c₂ b < cost c₂ a`, neither `a` nor `b` Pareto-dominates
   the other, and on `{a, b}` both belong to `Observation.Frontier`. Neither of these two codebooks
   meets both budgets. Other codebooks are not treated. -/
@[pillar P3 obstruction, refines Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations]
theorem paretoFrontierNoGlobalCodebook {Ctx : Type u} {CB : Type v}
    (cost : Ctx → CB → Nat) (budget : Ctx → Nat)
    (le : CB → CB → Prop) (hTotal : ∀ x y, le x y ∨ le y x)
    {c₁ c₂ : Ctx} {a b : CB}
    (h1A : cost c₁ a ≤ budget c₁) (h1nB : ¬ cost c₁ b ≤ budget c₁)
    (h2B : cost c₂ b ≤ budget c₂) (h2nA : ¬ cost c₂ a ≤ budget c₂) :
    ¬ SafeOrder (fun c x => cost c x ≤ budget c) le ∧
    ¬ ParetoBetter cost b a ∧
    ¬ ParetoBetter cost a b ∧
    Frontier (fun x => x = a ∨ x = b) (ParetoBetter cost) a ∧
    Frontier (fun x => x = a ∨ x = b) (ParetoBetter cost) b ∧
    ¬ ∃ g : CB, (g = a ∨ g = b) ∧ cost c₁ g ≤ budget c₁ ∧ cost c₂ g ≤ budget c₂ := by
  have hNoTotal : ¬ SafeOrder (fun c x => cost c x ≤ budget c) le :=
    totalRefutesCrossedRelations (fun c x => cost c x ≤ budget c) le hTotal h1A h1nB h2B h2nA
  have hBlt1 : budget c₁ < cost c₁ b := Nat.gt_of_not_le h1nB
  have hAlt2 : budget c₂ < cost c₂ a := Nat.gt_of_not_le h2nA
  have h1Lt : cost c₁ a < cost c₁ b := Nat.lt_of_le_of_lt h1A hBlt1
  have h2Lt : cost c₂ b < cost c₂ a := Nat.lt_of_le_of_lt h2B hAlt2
  have hNotBA : ¬ ParetoBetter cost b a := fun ⟨hAll, _⟩ =>
    Nat.not_le_of_gt h1Lt (hAll c₁)
  have hNotAB : ¬ ParetoBetter cost a b := fun ⟨hAll, _⟩ =>
    Nat.not_le_of_gt h2Lt (hAll c₂)
  have hNotAA : ¬ ParetoBetter cost a a := fun ⟨_, c, hLt⟩ => Nat.lt_irrefl _ hLt
  have hNotBB : ¬ ParetoBetter cost b b := fun ⟨_, c, hLt⟩ => Nat.lt_irrefl _ hLt
  refine ⟨hNoTotal, hNotBA, hNotAB, ⟨Or.inl rfl, ?_⟩, ⟨Or.inr rfl, ?_⟩, ?_⟩
  · intro x hx
    cases hx with
    | inl hEq => exact hEq ▸ hNotAA
    | inr hEq => exact hEq ▸ hNotBA
  · intro x hx
    cases hx with
    | inl hEq => exact hEq ▸ hNotAB
    | inr hEq => exact hEq ▸ hNotBB
  · rintro ⟨g, hOr, hg1, hg2⟩
    cases hOr with
    | inl hEq => exact h2nA (hEq ▸ hg2)
    | inr hEq => exact h1nB (hEq ▸ hg1)

/-! ## 3. Mother Theorem 2: Exact Metabolic Coalescence Leverage Threshold -/

private theorem mulLeMulLeftNat (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b :=
  Nat.mul_le_mul_left k h

/-- **Mother Theorem 2 (`coalescenceLeverageThresholdIff`, P2 construction, `0` axioms):**
Exact `Nat` arithmetic characterization (zero subtraction bugs) of when coalescing a composite
structure into a `CompressionPoint` strictly saves cost (`c_def + k * c_ref + c_drift < k * c_inline`):
1. Unconditional threshold equivalence:
   `EarnsCoalescence k cInline cDef cRef cDrift ↔ (cRef < cInline ∧ (cDef + cDrift) / (cInline - cRef) + 1 ≤ k)`;
2. Subtraction-free gain equivalence whenever `cRef ≤ cInline`:
   `EarnsCoalescence k cInline cDef cRef cDrift ↔ cDef + cDrift < k * (cInline - cRef)`;
3. Zero/negative per-use savings impossibility: if `cInline ≤ cRef`, coalescence never pays off. -/
@[pillar P2 construction]
theorem coalescenceLeverageThresholdIff (k cInline cDef cRef cDrift : Nat) :
    (EarnsCoalescence k cInline cDef cRef cDrift ↔
      (cRef < cInline ∧ (cDef + cDrift) / (cInline - cRef) + 1 ≤ k)) ∧
    (cRef ≤ cInline →
      (EarnsCoalescence k cInline cDef cRef cDrift ↔ cDef + cDrift < k * (cInline - cRef))) ∧
    (cInline ≤ cRef → ¬ EarnsCoalescence k cInline cDef cRef cDrift) := by
  have hDiffEquiv : cRef ≤ cInline →
      (EarnsCoalescence k cInline cDef cRef cDrift ↔ cDef + cDrift < k * (cInline - cRef)) := by
    intro hLe
    have hSplit : k * cInline = k * cRef + k * (cInline - cRef) := by
      rw [← Nat.mul_add, addSubOfLe hLe]
    have hRearr : coalescedTotalCost cDef k cRef cDrift = k * cRef + (cDef + cDrift) := by
      unfold coalescedTotalCost
      calc cDef + k * cRef + cDrift
          = (k * cRef + cDef) + cDrift := congrArg (· + cDrift) (Nat.add_comm cDef (k * cRef))
        _ = k * cRef + (cDef + cDrift) := Nat.add_assoc (k * cRef) cDef cDrift
    unfold EarnsCoalescence inlineTotalCost
    rw [hSplit, hRearr]
    exact addLtAddLeftIff
  have hNoGain : cInline ≤ cRef → ¬ EarnsCoalescence k cInline cDef cRef cDrift := by
    intro hGe hEarns
    unfold EarnsCoalescence coalescedTotalCost inlineTotalCost at hEarns
    have hMul : k * cInline ≤ k * cRef := mulLeMulLeftNat k hGe
    have hLe1 : k * cRef ≤ cDef + k * cRef := Nat.le_add_left _ _
    have hLe2 : cDef + k * cRef ≤ cDef + k * cRef + cDrift := Nat.le_add_right _ _
    exact Nat.not_lt_of_le (Nat.le_trans hMul (Nat.le_trans hLe1 hLe2)) hEarns
  refine ⟨?_, hDiffEquiv, hNoGain⟩
  constructor
  · intro hEarns
    cases Nat.lt_or_ge cRef cInline with
    | inr hGe => exact False.elim (hNoGain hGe hEarns)
    | inl hLt =>
      have hgPos : 0 < cInline - cRef := subPosOfLt hLt
      have hGainLt : cDef + cDrift < k * (cInline - cRef) :=
        (hDiffEquiv (Nat.le_of_lt hLt)).mp hEarns
      have hDecomp := divModDecomp hgPos (cDef + cDrift)
      refine ⟨hLt, ?_⟩
      cases Nat.lt_or_ge ((cDef + cDrift) / (cInline - cRef)) k with
      | inl hkGt => exact hkGt
      | inr hkLe =>
        have hMulLe : k * (cInline - cRef) ≤ ((cDef + cDrift) / (cInline - cRef)) * (cInline - cRef) :=
          Nat.mul_le_mul_right (cInline - cRef) hkLe
        have hLeSum : k * (cInline - cRef) ≤ cDef + cDrift := by
          calc k * (cInline - cRef)
              ≤ ((cDef + cDrift) / (cInline - cRef)) * (cInline - cRef) := hMulLe
            _ ≤ ((cDef + cDrift) / (cInline - cRef)) * (cInline - cRef) +
                  (cDef + cDrift) % (cInline - cRef) := Nat.le_add_right _ _
            _ = cDef + cDrift := hDecomp.1.symm
        exact False.elim (Nat.not_lt_of_le hLeSum hGainLt)
  · rintro ⟨hLt, hkMin⟩
    have hgPos : 0 < cInline - cRef := subPosOfLt hLt
    have hDecomp := divModDecomp hgPos (cDef + cDrift)
    have hGainLt : cDef + cDrift < k * (cInline - cRef) := by
      calc cDef + cDrift
          = ((cDef + cDrift) / (cInline - cRef)) * (cInline - cRef) +
              (cDef + cDrift) % (cInline - cRef) := hDecomp.1
        _ < ((cDef + cDrift) / (cInline - cRef)) * (cInline - cRef) + (cInline - cRef) :=
            Nat.add_lt_add_left hDecomp.2 _
        _ = ((cDef + cDrift) / (cInline - cRef) + 1) * (cInline - cRef) := by
            rw [Nat.succ_mul]
        _ ≤ k * (cInline - cRef) := Nat.mul_le_mul_right (cInline - cRef) hkMin
    exact (hDiffEquiv (Nat.le_of_lt hLt)).mpr hGainLt

/-! ## 4. Mother Theorem 3: Two-Level `L0 -> L1 -> L2` Cost Against Three Flat Costs -/

/-- Three flat (at-most-1-level) codebook strategies over a 2-level workload
(`m` outer occurrences, each expanding to `r` inner motifs, each of `b` `L0` primitives). -/
inductive FlatCodebookKind where
  | uncompressedL0
  | flatL1Only
  | flatL2Only
  deriving BEq, DecidableEq

/-- Total description + execution cost of each flat 1-level codebook strategy. -/
def flatCodebookCost (b r m cDef1 cRef1 cDef2 cRef2 : Nat) : FlatCodebookKind → Nat
  | .uncompressedL0 => m * (r * b)
  | .flatL1Only => (cDef1 + b) + m * (r * cRef1)
  | .flatL2Only => (cDef2 + r * b) + m * cRef2

/-- Total cost of 2-level nested hierarchical compression `L0 -> L1 -> L2`:
`L1` is defined once (`cDef1 + b`), `L2` is defined once over `L1` (`cDef2 + r * cRef1`),
and `m` outer occurrences reference `L2` (`m * cRef2`). -/
def hierarchicalTwoLevelCost (b r m cDef1 cRef1 cDef2 cRef2 : Nat) : Nat :=
  (cDef1 + b) + (cDef2 + r * cRef1) + m * cRef2

/-- **Mother Theorem 3 (`hierarchicalCompressionBeatsFlat`, P2 construction, `0` axioms):**
Whenever `L1` earns net reuse inside `L2` (`cDef1 + b + r * cRef1 < r * b`) and `L2` earns net
reuse across the `m` top-level invocations (`cDef2 + r * cRef1 + m * cRef2 < m * (r * cRef1)`),
the cost formula of 2-level nesting (`L0 -> L1 -> L2`) is strictly below each of three flat cost
formulas (`uncompressedL0`, `flatL1Only`, `flatL2Only`). Other codebooks are not treated. -/
@[pillar P2 construction, analogous_to Dao.Core.Structure.CoupledWeb.ziComposeEmergesMacroZi (deferred)]
theorem hierarchicalCompressionBeatsFlat (b r m cDef1 cRef1 cDef2 cRef2 : Nat)
    (hInner : cDef1 + b + r * cRef1 < r * b)
    (hOuter : cDef2 + r * cRef1 + m * cRef2 < m * (r * cRef1)) :
    (∀ strat : FlatCodebookKind,
      hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
        flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 strat) ∧
    (hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
      flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 .uncompressedL0) ∧
    (hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
      flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 .flatL1Only) ∧
    (hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
      flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 .flatL2Only) := by
  have hLtL1 : hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
      flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 .flatL1Only := by
    unfold hierarchicalTwoLevelCost flatCodebookCost
    rw [Nat.add_assoc (cDef1 + b) (cDef2 + r * cRef1) (m * cRef2)]
    exact Nat.add_lt_add_left hOuter (cDef1 + b)
  have hLtL2 : hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
      flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 .flatL2Only := by
    unfold hierarchicalTwoLevelCost flatCodebookCost
    have hRearr : (cDef1 + b) + (cDef2 + r * cRef1) + m * cRef2 =
        (cDef1 + b + r * cRef1) + cDef2 + m * cRef2 := by
      rw [Nat.add_comm cDef2 (r * cRef1), ← Nat.add_assoc (cDef1 + b) (r * cRef1) cDef2]
    rw [hRearr]
    have h1 : (cDef1 + b + r * cRef1) + cDef2 < r * b + cDef2 :=
      Nat.add_lt_add_right hInner cDef2
    have h2 : (cDef1 + b + r * cRef1) + cDef2 + m * cRef2 < r * b + cDef2 + m * cRef2 :=
      Nat.add_lt_add_right h1 (m * cRef2)
    rw [Nat.add_comm (r * b) cDef2] at h2
    exact h2
  have hLtL0 : hierarchicalTwoLevelCost b r m cDef1 cRef1 cDef2 cRef2 <
      flatCodebookCost b r m cDef1 cRef1 cDef2 cRef2 .uncompressedL0 := by
    have hmPos : 0 < m := by
      cases m with
      | zero =>
        rw [Nat.zero_mul, Nat.zero_mul] at hOuter
        exact False.elim (Nat.not_lt_zero _ hOuter)
      | succ k => exact Nat.succ_pos k
    have hmDecomp : ∃ m', m = m' + 1 := by
      cases m with
      | zero => exact False.elim (Nat.lt_irrefl 0 hmPos)
      | succ m' => exact ⟨m', rfl⟩
    rcases hmDecomp with ⟨m', rfl⟩
    have hrLe : r * cRef1 ≤ r * b :=
      Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left (r * cRef1) (cDef1 + b)) hInner)
    have hL1LtL0 : flatCodebookCost b r (m' + 1) cDef1 cRef1 cDef2 cRef2 .flatL1Only <
        flatCodebookCost b r (m' + 1) cDef1 cRef1 cDef2 cRef2 .uncompressedL0 := by
      unfold flatCodebookCost
      rw [Nat.succ_mul, Nat.succ_mul, Nat.add_comm (m' * (r * cRef1)) (r * cRef1),
          Nat.add_comm (m' * (r * b)) (r * b), ← Nat.add_assoc]
      have hStep1 : (cDef1 + b + r * cRef1) + m' * (r * cRef1) < r * b + m' * (r * cRef1) :=
        Nat.add_lt_add_right hInner (m' * (r * cRef1))
      have hStep2 : r * b + m' * (r * cRef1) ≤ r * b + m' * (r * b) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left m' hrLe) (r * b)
      exact Nat.lt_of_lt_of_le hStep1 hStep2
    exact Nat.lt_trans hLtL1 hL1LtL0
  refine ⟨?_, hLtL0, hLtL1, hLtL2⟩
  intro strat
  cases strat with
  | uncompressedL0 => exact hLtL0
  | flatL1Only => exact hLtL1
  | flatL2Only => exact hLtL2

/-- Concrete `0`-axiom witness for `hierarchicalCompressionBeatsFlat` at `(b=3, r=3, m=3)`
with unit def/ref costs (`hier = 11 < 13 = flatL1 = flatL2 < 27 = uncompressedL0`). -/
theorem hierarchicalCompressionWitness :
    hierarchicalTwoLevelCost 3 3 3 1 1 1 1 = 11 ∧
    flatCodebookCost 3 3 3 1 1 1 1 .uncompressedL0 = 27 ∧
    flatCodebookCost 3 3 3 1 1 1 1 .flatL1Only = 13 ∧
    flatCodebookCost 3 3 3 1 1 1 1 .flatL2Only = 13 ∧
    (∀ strat : FlatCodebookKind,
      hierarchicalTwoLevelCost 3 3 3 1 1 1 1 < flatCodebookCost 3 3 3 1 1 1 1 strat) := by
  have hMain := hierarchicalCompressionBeatsFlat 3 3 3 1 1 1 1
    (by decide) (by decide)
  exact ⟨rfl, rfl, rfl, rfl, hMain.1⟩

/-! ## 5. Mother Theorem 4: Alpha Representation Invariance (`CarrierBijection`) -/

/-- Transports a `CausalCompressionSystem` across simultaneous constructive bijections
`σS : CarrierBijection S S'`, `σQ : CarrierBijection Q Q'`, `σI : CarrierBijection Idx Idx'`,
and `σO : CarrierBijection Out Out'` (`Init`-only, zero Mathlib `Equiv`, zero `funext`). -/
def transportSystem
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    {S' : Type u'} {Q' : Type x'} {Idx' : Type v'} {Out' : Type q'}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    (σS : CarrierBijection S S')
    (σQ : CarrierBijection Q Q')
    (σI : CarrierBijection Idx Idx')
    (σO : CarrierBijection Out Out') :
    CausalCompressionSystem S' Q' Idx' (fun i' => Val (σI.invFun i')) Mech Out' where
  modular :=
    { channel := fun i' s' => C.modular.channel (σI.invFun i') (σS.invFun s')
      mech := fun i' => C.modular.mech (σI.invFun i')
      stepOf := fun sys' s' =>
        σS.toFun (C.modular.stepOf (fun i => sys' (σI.toFun i)) (σS.invFun s'))
      override := fun sys' i' m' j' =>
        C.modular.override (fun i => sys' (σI.toFun i)) (σI.invFun i') m' (σI.invFun j')
      overrideEq := fun sys' i' m' =>
        C.modular.overrideEq (fun i => sys' (σI.toFun i)) (σI.invFun i') m'
      overrideNe := fun sys' i' m' j' hne =>
        have hInvNe : σI.invFun j' ≠ σI.invFun i' := fun h =>
          hne ((σI.rightInv j').symm.trans ((congrArg σI.toFun h).trans (σI.rightInv i')))
        (C.modular.overrideNe (fun i => sys' (σI.toFun i)) (σI.invFun i') m' (σI.invFun j') hInvNe).trans
          (congrArg sys' (σI.rightInv j')) }
  sys := fun i' => C.sys (σI.invFun i')
  causalScope := fun i' j' => C.causalScope (σI.invFun i') (σI.invFun j')
  interventions := fun i' m' => C.interventions (σI.invFun i') m'
  eval := fun s' => σO.toFun (C.eval (σS.invFun s'))
  quot := fun s' => σQ.toFun (C.quot (σS.invFun s'))
  codebookCost := C.codebookCost
  evalStepCost := fun s' => C.evalStepCost (σS.invFun s')
  compressedStepCost := fun q' => C.compressedStepCost (σQ.invFun q')

/-- Constructive injectivity of `CarrierBijection.toFun` (`0` axioms). -/
theorem bijToFunInj {A : Type u} {B : Type v} (σ : CarrierBijection A B)
    {a₁ a₂ : A} (h : σ.toFun a₁ = σ.toFun a₂) : a₁ = a₂ :=
  (σ.leftInv a₁).symm.trans ((congrArg σ.invFun h).trans (σ.leftInv a₂))

/-- Constructive injectivity of `CarrierBijection.invFun` (`0` axioms). -/
theorem bijInvFunInj {A : Type u} {B : Type v} (σ : CarrierBijection A B)
    {b₁ b₂ : B} (h : σ.invFun b₁ = σ.invFun b₂) : b₁ = b₂ :=
  (σ.rightInv b₁).symm.trans ((congrArg σ.toFun h).trans (σ.rightInv b₂))

/-- **Mother Theorem 4 (`alphaRepresentationInvariance`, P1 construction, `0` axioms):**
Under ANY constructive symbol/state/channel/output bijection `(σS, σQ, σI, σO)` (with pointwise
extensional `stepOf` and `override`, avoiding `funext`):
1. `C.quot` faithfulness (`IsCausalQuotient`) is preserved identically;
2. `ModularWriteIsolated` is preserved identically;
3. Minimal causal equivalence `CausalEquiv` is preserved identically;
4. Description/metabolic costs (`codebookCost`, `evalStepCost`, `compressedStepCost`) are invariant;
5. Cross-context Pareto optimality (`ParetoBetter` and `Frontier`) is invariant under codebook
   relabelling `σCB : CarrierBijection CB CB'`. -/
@[pillar P1 construction, analogous_to Dao.Core.WenSemantics.SituationOperator.refinesLabelSwapEquiv (deferred)]
theorem alphaRepresentationInvariance
    {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type z} {Out : Type q}
    {S' : Type u'} {Q' : Type x'} {Idx' : Type v'} {Out' : Type q'}
    (C : CausalCompressionSystem S Q Idx Val Mech Out)
    (hStepExt : ∀ sys₁ sys₂ : Idx → Mech, (∀ i, sys₁ i = sys₂ i) →
      ∀ s, C.modular.stepOf sys₁ s = C.modular.stepOf sys₂ s)
    (hOverExt : ∀ sys₁ sys₂ : Idx → Mech, (∀ i, sys₁ i = sys₂ i) →
      ∀ i m' j, C.modular.override sys₁ i m' j = C.modular.override sys₂ i m' j)
    (σS : CarrierBijection S S')
    (σQ : CarrierBijection Q Q')
    (σI : CarrierBijection Idx Idx')
    (σO : CarrierBijection Out Out') :
    let C' := transportSystem C σS σQ σI σO
    (IsCausalQuotient C C.quot ↔ IsCausalQuotient C' C'.quot) ∧
    (ModularWriteIsolated C.modular C.sys C.causalScope C.interventions ↔
      ModularWriteIsolated C'.modular C'.sys C'.causalScope C'.interventions) ∧
    (∀ s t : S, CausalEquiv C s t ↔ CausalEquiv C' (σS.toFun s) (σS.toFun t)) ∧
    (C'.codebookCost = C.codebookCost ∧
      (∀ s, C'.evalStepCost (σS.toFun s) = C.evalStepCost s) ∧
      (∀ k, C'.compressedStepCost (σQ.toFun k) = C.compressedStepCost k)) ∧
    (∀ {Ctx CB CB' : Type u} (cost : Ctx → CB → Nat) (σCB : CarrierBijection CB CB')
      (eligible : CB → Prop) (a : CB),
      Frontier eligible (ParetoBetter cost) a ↔
        Frontier (fun b' => eligible (σCB.invFun b'))
          (ParetoBetter (fun c b' => cost c (σCB.invFun b'))) (σCB.toFun a)) := by
  intro C'
  have hPassEq : ∀ s' : S',
      passiveStep C'.modular C'.sys s' = σS.toFun (passiveStep C.modular C.sys (σS.invFun s')) := by
    intro s'
    exact congrArg σS.toFun (hStepExt _ C.sys (fun i => congrArg C.sys (σI.leftInv i)) (σS.invFun s'))
  have hDoEq : ∀ (i' : Idx') (m' : Mech) (s' : S'),
      doStep C'.modular C'.sys i' m' s' =
        σS.toFun (doStep C.modular C.sys (σI.invFun i') m' (σS.invFun s')) := by
    intro i' m' s'
    refine congrArg σS.toFun (hStepExt _ _ (fun i => ?_) (σS.invFun s'))
    exact (hOverExt _ C.sys (fun k => congrArg C.sys (σI.leftInv k)) (σI.invFun i') m'
      (σI.invFun (σI.toFun i))).trans (congrArg (C.modular.override C.sys (σI.invFun i') m') (σI.leftInv i))
  have hQuotIso : IsCausalQuotient C C.quot ↔ IsCausalQuotient C' C'.quot := by
    constructor
    · intro hQ
      have hPassF := (passiveClosedIffFiberFunctional C.quot (passiveStep C.modular C.sys)).mp hQ.passiveClosed
      refine ⟨?_, ?_, ?_⟩
      · intro s' t' hEq
        have hQEq : C.quot (σS.invFun s') = C.quot (σS.invFun t') := bijToFunInj σQ hEq
        exact congrArg σO.toFun (hQ.evalClosed _ _ hQEq)
      · refine (passiveClosedIffFiberFunctional C'.quot (passiveStep C'.modular C'.sys)).mpr ?_
        intro s' t' hEq
        have hQEq : C.quot (σS.invFun s') = C.quot (σS.invFun t') := bijToFunInj σQ hEq
        rw [hPassEq s', hPassEq t']
        show σQ.toFun (C.quot (σS.invFun (σS.toFun (passiveStep C.modular C.sys (σS.invFun s'))))) =
             σQ.toFun (C.quot (σS.invFun (σS.toFun (passiveStep C.modular C.sys (σS.invFun t')))))
        rw [σS.leftInv, σS.leftInv]
        exact congrArg σQ.toFun (hPassF _ _ hQEq)
      · intro i' m' hi' s' t' hEq
        have hQEq : C.quot (σS.invFun s') = C.quot (σS.invFun t') := bijToFunInj σQ hEq
        rw [hDoEq i' m' s', hDoEq i' m' t']
        show σQ.toFun (C.quot (σS.invFun (σS.toFun (doStep C.modular C.sys (σI.invFun i') m' (σS.invFun s'))))) =
             σQ.toFun (C.quot (σS.invFun (σS.toFun (doStep C.modular C.sys (σI.invFun i') m' (σS.invFun t')))))
        rw [σS.leftInv, σS.leftInv]
        exact congrArg σQ.toFun (hQ.surgicalClosed (σI.invFun i') m' hi' _ _ hQEq)
    · intro hQ'
      have hPassF' := (passiveClosedIffFiberFunctional C'.quot (passiveStep C'.modular C'.sys)).mp hQ'.passiveClosed
      refine ⟨?_, ?_, ?_⟩
      · intro s t hEq
        have hQEq : C'.quot (σS.toFun s) = C'.quot (σS.toFun t) := by
          show σQ.toFun (C.quot (σS.invFun (σS.toFun s))) = σQ.toFun (C.quot (σS.invFun (σS.toFun t)))
          rw [σS.leftInv s, σS.leftInv t, hEq]
        have hEv := hQ'.evalClosed (σS.toFun s) (σS.toFun t) hQEq
        change σO.toFun (C.eval (σS.invFun (σS.toFun s))) = σO.toFun (C.eval (σS.invFun (σS.toFun t))) at hEv
        rw [σS.leftInv s, σS.leftInv t] at hEv
        exact bijToFunInj σO hEv
      · refine (passiveClosedIffFiberFunctional C.quot (passiveStep C.modular C.sys)).mpr ?_
        intro s t hEq
        have hQEq : C'.quot (σS.toFun s) = C'.quot (σS.toFun t) := by
          show σQ.toFun (C.quot (σS.invFun (σS.toFun s))) = σQ.toFun (C.quot (σS.invFun (σS.toFun t)))
          rw [σS.leftInv s, σS.leftInv t, hEq]
        have hP := hPassF' (σS.toFun s) (σS.toFun t) hQEq
        rw [hPassEq (σS.toFun s), hPassEq (σS.toFun t)] at hP
        change σQ.toFun (C.quot (σS.invFun (σS.toFun (passiveStep C.modular C.sys (σS.invFun (σS.toFun s)))))) =
               σQ.toFun (C.quot (σS.invFun (σS.toFun (passiveStep C.modular C.sys (σS.invFun (σS.toFun t)))))) at hP
        rw [σS.leftInv s, σS.leftInv t] at hP
        rw [σS.leftInv (passiveStep C.modular C.sys s), σS.leftInv (passiveStep C.modular C.sys t)] at hP
        exact bijToFunInj σQ hP
      · intro i m' hi s t hEq
        have hQEq : C'.quot (σS.toFun s) = C'.quot (σS.toFun t) := by
          show σQ.toFun (C.quot (σS.invFun (σS.toFun s))) = σQ.toFun (C.quot (σS.invFun (σS.toFun t)))
          rw [σS.leftInv s, σS.leftInv t, hEq]
        have hHi' : C'.interventions (σI.toFun i) m' := by
          show C.interventions (σI.invFun (σI.toFun i)) m'
          rw [σI.leftInv i]
          exact hi
        have hD := hQ'.surgicalClosed (σI.toFun i) m' hHi' (σS.toFun s) (σS.toFun t) hQEq
        rw [hDoEq (σI.toFun i) m' (σS.toFun s), hDoEq (σI.toFun i) m' (σS.toFun t)] at hD
        change σQ.toFun (C.quot (σS.invFun (σS.toFun (doStep C.modular C.sys (σI.invFun (σI.toFun i)) m' (σS.invFun (σS.toFun s)))))) =
               σQ.toFun (C.quot (σS.invFun (σS.toFun (doStep C.modular C.sys (σI.invFun (σI.toFun i)) m' (σS.invFun (σS.toFun t)))))) at hD
        rw [σI.leftInv i, σS.leftInv s, σS.leftInv t] at hD
        rw [σS.leftInv (doStep C.modular C.sys i m' s), σS.leftInv (doStep C.modular C.sys i m' t)] at hD
        exact bijToFunInj σQ hD
  have hIsoEquiv : ModularWriteIsolated C.modular C.sys C.causalScope C.interventions ↔
      ModularWriteIsolated C'.modular C'.sys C'.causalScope C'.interventions := by
    constructor
    · rintro ⟨hRefl, hIso⟩
      refine ⟨fun i' => hRefl (σI.invFun i'), ?_⟩
      intro i' m' j' s' hi' hNotScope
      show C.modular.channel (σI.invFun j') (σS.invFun (doStep C'.modular C'.sys i' m' s')) =
           C.modular.channel (σI.invFun j') (σS.invFun (passiveStep C'.modular C'.sys s'))
      rw [hDoEq i' m' s', hPassEq s', σS.leftInv, σS.leftInv]
      exact hIso (σI.invFun i') m' (σI.invFun j') (σS.invFun s') hi' hNotScope
    · rintro ⟨hRefl', hIso'⟩
      refine ⟨fun i => ?_, ?_⟩
      · have hr := hRefl' (σI.toFun i)
        change C.causalScope (σI.invFun (σI.toFun i)) (σI.invFun (σI.toFun i)) at hr
        rwa [σI.leftInv i] at hr
      · intro i m' j s hi hNotScope
        have hi' : C'.interventions (σI.toFun i) m' := by
          show C.interventions (σI.invFun (σI.toFun i)) m'
          rw [σI.leftInv i]; exact hi
        have hNotScope' : ¬ C'.causalScope (σI.toFun i) (σI.toFun j) := by
          intro hSc
          change C.causalScope (σI.invFun (σI.toFun i)) (σI.invFun (σI.toFun j)) at hSc
          rw [σI.leftInv i, σI.leftInv j] at hSc
          exact hNotScope hSc
        have hCh := hIso' (σI.toFun i) m' (σI.toFun j) (σS.toFun s) hi' hNotScope'
        change C.modular.channel (σI.invFun (σI.toFun j)) (σS.invFun (doStep C'.modular C'.sys (σI.toFun i) m' (σS.toFun s))) =
               C.modular.channel (σI.invFun (σI.toFun j)) (σS.invFun (passiveStep C'.modular C'.sys (σS.toFun s))) at hCh
        rw [hDoEq (σI.toFun i) m' (σS.toFun s), hPassEq (σS.toFun s)] at hCh
        rw [σI.leftInv i, σI.leftInv j, σS.leftInv s] at hCh
        rw [σS.leftInv (doStep C.modular C.sys i m' s), σS.leftInv (passiveStep C.modular C.sys s)] at hCh
        exact hCh
  have hBisimEquiv : ∀ s t : S, CausalEquiv C s t ↔ CausalEquiv C' (σS.toFun s) (σS.toFun t) := by
    intro s t
    constructor
    · rintro ⟨K, hPost, hst⟩
      refine ⟨fun p' => K (σS.invFun p'.1, σS.invFun p'.2), ?_, ?_⟩
      · intro ⟨a', b'⟩ hab'
        have hStep := hPost (σS.invFun a', σS.invFun b') hab'
        refine ⟨congrArg σO.toFun hStep.1, ?_, ?_⟩
        · rw [hPassEq a', hPassEq b']
          show K (σS.invFun (σS.toFun (passiveStep C.modular C.sys (σS.invFun a'))),
                  σS.invFun (σS.toFun (passiveStep C.modular C.sys (σS.invFun b'))))
          rw [σS.leftInv, σS.leftInv]
          exact hStep.2.1
        · intro i' m' hi'
          rw [hDoEq i' m' a', hDoEq i' m' b']
          show K (σS.invFun (σS.toFun (doStep C.modular C.sys (σI.invFun i') m' (σS.invFun a'))),
                  σS.invFun (σS.toFun (doStep C.modular C.sys (σI.invFun i') m' (σS.invFun b'))))
          rw [σS.leftInv, σS.leftInv]
          exact hStep.2.2 (σI.invFun i') m' hi'
      · show K (σS.invFun (σS.toFun s), σS.invFun (σS.toFun t))
        rw [σS.leftInv s, σS.leftInv t]
        exact hst
    · rintro ⟨K', hPost', hst'⟩
      refine ⟨fun p => K' (σS.toFun p.1, σS.toFun p.2), ?_, hst'⟩
      intro ⟨a, b⟩ hab
      have hStep' := hPost' (σS.toFun a, σS.toFun b) hab
      have hEv : C.eval a = C.eval b := by
        have h0 := hStep'.1
        change σO.toFun (C.eval (σS.invFun (σS.toFun a))) = σO.toFun (C.eval (σS.invFun (σS.toFun b))) at h0
        rw [σS.leftInv a, σS.leftInv b] at h0
        exact bijToFunInj σO h0
      have hP : K' (σS.toFun (passiveStep C.modular C.sys a), σS.toFun (passiveStep C.modular C.sys b)) := by
        have h0 := hStep'.2.1
        rw [hPassEq (σS.toFun a), hPassEq (σS.toFun b), σS.leftInv a, σS.leftInv b] at h0
        exact h0
      refine ⟨hEv, hP, ?_⟩
      intro i m' hi
      have hi' : C'.interventions (σI.toFun i) m' := by
        show C.interventions (σI.invFun (σI.toFun i)) m'
        rw [σI.leftInv i]; exact hi
      have h0 := hStep'.2.2 (σI.toFun i) m' hi'
      rw [hDoEq (σI.toFun i) m' (σS.toFun a), hDoEq (σI.toFun i) m' (σS.toFun b),
          σI.leftInv i, σS.leftInv a, σS.leftInv b] at h0
      exact h0
  have hCosts : C'.codebookCost = C.codebookCost ∧
      (∀ s, C'.evalStepCost (σS.toFun s) = C.evalStepCost s) ∧
      (∀ k, C'.compressedStepCost (σQ.toFun k) = C.compressedStepCost k) :=
    ⟨rfl, fun s => congrArg C.evalStepCost (σS.leftInv s),
     fun k => congrArg C.compressedStepCost (σQ.leftInv k)⟩
  have hFrontier : ∀ {Ctx CB CB' : Type u} (cost : Ctx → CB → Nat) (σCB : CarrierBijection CB CB')
      (eligible : CB → Prop) (a : CB),
      Frontier eligible (ParetoBetter cost) a ↔
        Frontier (fun b' => eligible (σCB.invFun b'))
          (ParetoBetter (fun c b' => cost c (σCB.invFun b'))) (σCB.toFun a) := by
    intro Ctx CB CB' cost σCB eligible a
    constructor
    · rintro ⟨hElig, hBest⟩
      refine ⟨by show eligible (σCB.invFun (σCB.toFun a)); rw [σCB.leftInv a]; exact hElig, ?_⟩
      intro b' hb' ⟨hLe, c, hLt⟩
      have hLe' : ∀ ctx, cost ctx (σCB.invFun b') ≤ cost ctx a := fun ctx => by
        have h := hLe ctx
        change cost ctx (σCB.invFun b') ≤ cost ctx (σCB.invFun (σCB.toFun a)) at h
        rwa [σCB.leftInv a] at h
      have hLt' : cost c (σCB.invFun b') < cost c a := by
        change cost c (σCB.invFun b') < cost c (σCB.invFun (σCB.toFun a)) at hLt
        rwa [σCB.leftInv a] at hLt
      exact hBest (σCB.invFun b') hb' ⟨hLe', c, hLt'⟩
    · rintro ⟨hElig', hBest'⟩
      have hElig : eligible a := by
        change eligible (σCB.invFun (σCB.toFun a)) at hElig'
        rwa [σCB.leftInv a] at hElig'
      refine ⟨hElig, ?_⟩
      intro b hb ⟨hLe, c, hLt⟩
      have hb' : eligible (σCB.invFun (σCB.toFun b)) := by rw [σCB.leftInv b]; exact hb
      refine hBest' (σCB.toFun b) hb' ⟨fun ctx => ?_, c, ?_⟩
      · show cost ctx (σCB.invFun (σCB.toFun b)) ≤ cost ctx (σCB.invFun (σCB.toFun a))
        rw [σCB.leftInv b, σCB.leftInv a]; exact hLe ctx
      · show cost c (σCB.invFun (σCB.toFun b)) < cost c (σCB.invFun (σCB.toFun a))
        rw [σCB.leftInv b, σCB.leftInv a]; exact hLt
  exact ⟨hQuotIso, hIsoEquiv, hBisimEquiv, hCosts, hFrontier⟩

/-! ## 6. Four Sharp Anti-Counterexamples (Razors) -/

/-- Minimal 1-channel toggle system on `Bool` whose quotient collapses everything to `Unit`. -/
def degenerateConstantSystem :
    CausalCompressionSystem Bool Unit Unit (fun _ => Bool) (Bool → Bool) Bool where
  modular :=
    { channel := fun _ s => s
      mech := fun _ s => s
      stepOf := fun sys s => sys () s
      override := fun _ _ m' _ => m'
      overrideEq := fun _ _ _ => rfl
      overrideNe := fun _ _ _ _ hne => absurd rfl hne }
  sys _ s := s
  causalScope _ _ := True
  interventions _ _ := True
  eval s := s
  quot _ := ()
  codebookCost := 0
  evalStepCost _ := 1
  compressedStepCost _ := 0

/-- **Razor 1 (`degenerateConstantNotFaithful`, `0` axioms):**
Collapsing a 2-state system to `1` state (`Unit`) makes `PassiveClosed` and `SurgicalFiberClosure`
hold vacuously, yet introduces `FiberSplit` on `eval`, refuting `IsCausalQuotient`, every closed
certificate (`agreeRefutesClosedCert`), and every `Unit → Bool` decoder (`fiberSplitRefutesReadsOff`). -/
theorem degenerateConstantNotFaithful :
    PassiveClosed degenerateConstantSystem.quot
      (passiveStep degenerateConstantSystem.modular degenerateConstantSystem.sys) ∧
    SurgicalFiberClosure degenerateConstantSystem.quot degenerateConstantSystem.modular
      degenerateConstantSystem.sys degenerateConstantSystem.interventions ∧
    FiberSplit degenerateConstantSystem.quot (fun s => degenerateConstantSystem.eval s = true) ∧
    ¬ IsCausalQuotient degenerateConstantSystem degenerateConstantSystem.quot ∧
    ¬ degenerateConstantSystem.IsFaithful ∧
    (∀ cert : Bool → Prop,
      Closed (fun x y => degenerateConstantSystem.quot x = degenerateConstantSystem.quot y) cert →
      ¬ ((∀ s, degenerateConstantSystem.eval s = true → cert s) ∧
         (∀ s, cert s → degenerateConstantSystem.eval s = true))) ∧
    (¬ ∃ dec : Unit → Prop, ∀ s, (degenerateConstantSystem.eval s = true) ↔ dec (degenerateConstantSystem.quot s)) := by
  have hPass : PassiveClosed degenerateConstantSystem.quot
      (passiveStep degenerateConstantSystem.modular degenerateConstantSystem.sys) :=
    (passiveClosedIffFiberFunctional _ _).mpr fun _ _ _ => rfl
  have hSurg : SurgicalFiberClosure degenerateConstantSystem.quot degenerateConstantSystem.modular
      degenerateConstantSystem.sys degenerateConstantSystem.interventions :=
    fun _ _ _ _ _ _ => rfl
  have hSplit : FiberSplit degenerateConstantSystem.quot
      (fun s => degenerateConstantSystem.eval s = true) :=
    ⟨true, false, rfl, rfl, fun h => Bool.noConfusion h⟩
  have hNotQuot : ¬ IsCausalQuotient degenerateConstantSystem degenerateConstantSystem.quot :=
    fun hQ => Bool.noConfusion (hQ.evalClosed true false rfl)
  have hNotFaith : ¬ degenerateConstantSystem.IsFaithful :=
    fun hF => hNotQuot hF.1
  refine ⟨hPass, hSurg, hSplit, hNotQuot, hNotFaith, ?_, fiberSplitRefutesReadsOff hSplit⟩
  intro cert hClosed
  exact fiberSplitRefutesClosedCert hSplit cert hClosed

/-- Causal compression system wrapping `SurgicalIntervention.ConfoundedRoosterModel`. -/
def roosterCompressionSystem :
    CausalCompressionSystem (Bool × Bool × Bool) Bool RoosterChan (fun _ => Bool)
      ((Bool × Bool × Bool) → Bool) Bool where
  modular := ConfoundedRoosterModel
  sys := ConfoundedRoosterModel.mech
  causalScope := roosterScope
  interventions := roosterDoCrow
  eval s := s.2.2
  quot := roosterWindow
  codebookCost := 1
  evalStepCost _ := 3
  compressedStepCost _ := 1

/-- **Razor 2 (`coCauseCorrelationTornBySurgery`, `0` axioms):**
Reusing `SurgicalIntervention.passiveClosedNotEntailsSurgicalQuotient` on `ConfoundedRoosterModel`:
`roosterWindow` is 100% passively closed and `ModularWriteIsolated`, yet surgical intervention
`do(X ← true)` induces `FiberSplit`, refutes `SurgicalFiberClosure` and `ModularSurgicalQuotient`,
and proves `(true, true, true)` and `(false, false, false)` are NOT `CausalEquiv`. -/
theorem coCauseCorrelationTornBySurgery :
    PassiveClosed roosterCompressionSystem.quot
      (passiveStep roosterCompressionSystem.modular roosterCompressionSystem.sys) ∧
    ModularWriteIsolated roosterCompressionSystem.modular roosterCompressionSystem.sys
      roosterCompressionSystem.causalScope roosterCompressionSystem.interventions ∧
    FiberSplit roosterWindow
      (fun s => roosterWindow (doStep ConfoundedRoosterModel ConfoundedRoosterModel.mech .X
        (fun _ => true) s) = true) ∧
    ¬ SurgicalFiberClosure roosterCompressionSystem.quot roosterCompressionSystem.modular
      roosterCompressionSystem.sys roosterCompressionSystem.interventions ∧
    ¬ ModularSurgicalQuotient roosterCompressionSystem.quot roosterCompressionSystem.modular
      roosterCompressionSystem.sys roosterCompressionSystem.causalScope roosterCompressionSystem.interventions ∧
    ¬ roosterCompressionSystem.IsFaithful ∧
    ¬ CausalEquiv roosterCompressionSystem (true, true, true) (false, false, false) := by
  have hRooster := passiveClosedNotEntailsSurgicalQuotient
  have hNotFaith : ¬ roosterCompressionSystem.IsFaithful := fun hF =>
    hRooster.2.2.2.1 hF.1.surgicalClosed
  have hNotEquiv : ¬ CausalEquiv roosterCompressionSystem (true, true, true) (false, false, false) := by
    intro hEq
    have hEval : roosterCompressionSystem.eval (true, true, true) =
        roosterCompressionSystem.eval (false, false, false) :=
      ((causalEquivFixed roosterCompressionSystem).mp hEq).1
    exact Bool.noConfusion hEval
  exact ⟨hRooster.1, hRooster.2.1, hRooster.2.2.1, hRooster.2.2.2.1, hRooster.2.2.2.2,
    hNotFaith, hNotEquiv⟩

/-- **Razor 3 (`zeroLeverageAliasNotOptimal`, `0` axioms):**
1. Any alias with zero/negative per-use savings (`cInline ≤ cRef`) or zero uses never earns
   coalescence and is dominated by inline unfolding (`inlineTotalCost ≤ coalescedTotalCost`);
2. Concrete alias witness (`uses = 3, cInline = 2, cRef = 2, cDef = 1, cDrift = 0`) is strictly
   dominated in total cost (`6 < 7`) by direct unfolding. -/
theorem zeroLeverageAliasNotOptimal :
    (∀ k cInline cDef cRef cDrift, cInline ≤ cRef →
      ¬ EarnsCoalescence k cInline cDef cRef cDrift ∧
      inlineTotalCost k cInline ≤ coalescedTotalCost cDef k cRef cDrift) ∧
    (∀ cInline cDef cRef cDrift,
      ¬ EarnsCoalescence 0 cInline cDef cRef cDrift ∧
      inlineTotalCost 0 cInline ≤ coalescedTotalCost cDef 0 cRef cDrift) ∧
    (inlineTotalCost 3 2 < coalescedTotalCost 1 3 2 0 ∧
      ¬ EarnsCoalescence 3 2 1 2 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k cInline cDef cRef cDrift hLe
    have hNot : ¬ EarnsCoalescence k cInline cDef cRef cDrift :=
      (coalescenceLeverageThresholdIff k cInline cDef cRef cDrift).2.2 hLe
    have hDom : inlineTotalCost k cInline ≤ coalescedTotalCost cDef k cRef cDrift :=
      Nat.ge_of_not_lt hNot
    exact ⟨hNot, hDom⟩
  · intro cInline cDef cRef cDrift
    have hDom : inlineTotalCost 0 cInline ≤ coalescedTotalCost cDef 0 cRef cDrift := by
      unfold inlineTotalCost coalescedTotalCost
      rw [Nat.zero_mul]
      exact Nat.zero_le _
    exact ⟨Nat.not_lt_of_le hDom, hDom⟩
  · exact ⟨by decide, (coalescenceLeverageThresholdIff 3 2 1 2 0).2.2 (Nat.le_refl 2)⟩

/-- Per-context codebook cost table for `crossedContextNoSingleOptimalCodebook`. -/
def crossedCost : Bool → Bool → Nat
  | false, false => 1
  | false, true => 5
  | true, false => 5
  | true, true => 1

/-- **Razor 4 (`crossedContextNoSingleOptimalCodebook`, `0` axioms):**
One cost table, `crossedCost`, with two contexts, two codebooks and budget `2`: no total ranking is
context-safe, neither codebook dominates the other, both lie on the Pareto `Frontier`, and neither
meets the budget in both contexts. -/
theorem crossedContextNoSingleOptimalCodebook :
    (∀ le : Bool → Bool → Prop, (∀ x y, le x y ∨ le y x) →
      ¬ SafeOrder (fun c x => crossedCost c x ≤ 2) le) ∧
    ¬ ParetoBetter crossedCost true false ∧
    ¬ ParetoBetter crossedCost false true ∧
    Frontier (fun x => x = false ∨ x = true) (ParetoBetter crossedCost) false ∧
    Frontier (fun x => x = false ∨ x = true) (ParetoBetter crossedCost) true ∧
    ¬ ∃ g : Bool, crossedCost false g ≤ 2 ∧ crossedCost true g ≤ 2 := by
  have hCore : ∀ le : Bool → Bool → Prop, (∀ x y, le x y ∨ le y x) →
      ¬ SafeOrder (fun c x => crossedCost c x ≤ 2) le ∧
      ¬ ParetoBetter crossedCost true false ∧
      ¬ ParetoBetter crossedCost false true ∧
      Frontier (fun x => x = false ∨ x = true) (ParetoBetter crossedCost) false ∧
      Frontier (fun x => x = false ∨ x = true) (ParetoBetter crossedCost) true ∧
      ¬ ∃ g : Bool, (g = false ∨ g = true) ∧ crossedCost false g ≤ 2 ∧ crossedCost true g ≤ 2 :=
    fun le hTot =>
      paretoFrontierNoGlobalCodebook crossedCost (fun _ => 2) le hTot
        (c₁ := false) (c₂ := true) (a := false) (b := true)
        (by decide) (by decide) (by decide) (by decide)
  have hEx := hCore (fun _ _ => True) (fun _ _ => Or.inl trivial)
  refine ⟨fun le hTot => (hCore le hTot).1, hEx.2.1, hEx.2.2.1, hEx.2.2.2.1, hEx.2.2.2.2.1, ?_⟩
  rintro ⟨g, h0, h1⟩
  cases g with
  | false => exact absurd h1 (by decide)
  | true => exact absurd h0 (by decide)

/-! ## 7. Limits of Fixed Codebooks: Seven Separate Facts (`P1`, `P4`, `验 ⊭`) -/

/-- **Seven limits in one conjunction (`noUltimateStaticCodebook`, P4 obstruction):**
collects separate facts from `P1` pigeonhole (`natPigeonholeBounded`), the `P4` diagonal
(`gapUnsaid`, `claimsIncomplete`, `indexedStockUnheld`, `Unfolds.neverReturns`), and `验 ⊭`
(`soundPrefixMonitorPassesBad`). They are not combined into one claim about codebooks:
1. **`P1` Pigeonhole Loss**: any finite codebook capacity `C < M` forces collisions `code i = code j`
   (`i < j < M`), splitting `fun k => k = i` and refuting every `code`-closed certificate;
2. **`P4` Lawvere Diagonal & Open Unfolding**: for any static codebook `ψ : A → A → B` and
   fixed-point-free shift `f` (`Moves same f`), `gap f ψ` is unsaid; no finite static stock of
   `L` predicates covers an unbounded sequence of novel patterns (`indexedStockUnheld`); and no
   stage of an open unfolding `U` captures later stages (`Unfolds.neverReturns`);
3. **`验 ⊭` Finite-Prefix Blindness**: any sound finite-prefix codebook certifier passes a trace
   `tDriftLater` that breaks after prefix `T`;
4. **Two growing constructions (`openByProbe`, `unfoldingUnfolds`)**: the Boolean
   `unfolding` is an `Unfolds`, and the extension built from a given split and flag is not sealed
   (`¬ SealingConstraint`). Nothing is said about optimal compression. -/
@[pillar P4 obstruction, refines Dao.Core.Kernel.Openness.gapUnsaid]
-- [COMPAT INDEX / spliced_conjunction] Retained until Wen-Core spec migration.
theorem noUltimateStaticCodebook :
    (∀ (C M : Nat), C < M → ∀ code : Nat → Nat, (∀ i, i < M → code i < C) →
      ∃ i j, i < j ∧ j < M ∧ code i = code j ∧
        FiberSplit code (fun k => k = i) ∧
        (∀ cert : Nat → Prop, Closed (fun x y => code x = code y) cert →
          ¬ ((∀ k, k = i → cert k) ∧ (∀ k, cert k → k = i)))) ∧
    (∀ {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B},
      Moves same f → ∀ ψ : A → A → B, ¬ Says same ψ (gap f ψ)) ∧
    (∀ {A : Type u} (ψ : A → A → Prop), ¬ ∀ g : A → Prop, Says Iff ψ g) ∧
    (∀ {A : Type u} {B : Type v} {same : B → B → Prop},
      (∀ b b', same b b' → same b' b) →
      (∀ b b' b'', same b b' → same b' b'' → same b b'') →
      ∀ (L : Nat) (stock : Nat → A → B) (novel : Nat → A → B),
      (∀ m n, m < n → ¬ ∀ x, same (novel m x) (novel n x)) →
      ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (stock i x) (novel n x)) ∧
    (∀ {A : Type u} {B : Type v} {same : B → B → Prop} {f : B → B}
      {φ : Nat → A → A → B}, Unfolds same f φ →
      Moves same f → ∀ n k, ¬ ∀ g, Says same (φ (n + 1 + k)) g → Says same (φ n) g) ∧
    (∀ {Tr : Type u} {Q : Type v} (prefixOf : Nat → Tr → Q) (T : Nat)
      {DriftFree : Tr → Prop} {tSafe tDriftLater : Tr},
      prefixOf T tSafe = prefixOf T tDriftLater → DriftFree tSafe →
      ∀ monitor : Q → Bool, (∀ t, DriftFree t → monitor (prefixOf T t) = false) →
      monitor (prefixOf T tDriftLater) = false) ∧
    (Unfolds Eq (fun b => !b) unfolding ∧
      ∀ {O : OntologyStage.{u}} (split : DynamicFiberSplit O)
        (inSplitClass : O.Obs → Bool) (hIn : inSplitClass (O.obs split.stateA) = true),
        ¬ SealingConstraint (openByProbe split inSplitClass hIn).base) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C M hLt code hBound
    obtain ⟨i, j, hij, hj, hEq⟩ := natPigeonholeBounded C code
      (fun i hi => hBound i (Nat.lt_of_le_of_lt hi hLt))
    have hSplit : FiberSplit code (fun k => k = i) :=
      ⟨i, j, hEq, rfl, fun h => Nat.ne_of_lt hij h.symm⟩
    exact ⟨i, j, hij, Nat.lt_of_le_of_lt hj hLt, hEq, hSplit, fun cert hClosed =>
      fiberSplitRefutesClosedCert hSplit cert hClosed⟩
  · intro _ _ _ _ moves ψ
    exact gapUnsaid moves ψ
  · intro _ ψ
    exact claimsIncomplete ψ
  · intro _ _ _ hSymm hTrans L stock novel hDiff
    exact indexedStockUnheld hSymm hTrans L stock novel hDiff
  · intro _ _ _ _ _ U moves n k
    exact U.neverReturns moves n k
  · intro _ _ prefixOf T _ tSafe tDriftLater hAgree hSafe monitor hSound
    exact soundPrefixMonitorPassesBad prefixOf T hAgree hSafe monitor hSound
  · exact ⟨unfoldingUnfolds, fun split inSplitClass hIn =>
      openByProbeBreaksSealing split inSplitClass hIn⟩


/-- Clause 7 of `noUltimateStaticCodebook`: the Boolean `unfolding` is an `Unfolds` for negation,
and the extension built from a given split and flag breaks `SealingConstraint`. -/
theorem openByProbeUnfolding :
    Unfolds Eq (fun b => !b) unfolding ∧
      ∀ {O : OntologyStage.{u}} (split : DynamicFiberSplit O)
        (inSplitClass : O.Obs → Bool) (hIn : inSplitClass (O.obs split.stateA) = true),
        ¬ SealingConstraint (openByProbe split inSplitClass hIn).base :=
  ⟨unfoldingUnfolds, fun split inSplitClass hIn =>
    openByProbeBreaksSealing split inSplitClass hIn⟩

end Dao.Core.Structure.CausalCompression

/-! ## Downstream `Dao.Core.Kernel.Continuation` causal adapter (placed here to keep `Continuation`, `Guarantee`, `Handoff` independent of `CausalCompression`) -/

namespace Dao.Core.Kernel.Continuation

section Causal

open Dao.Core.Structure.CausalCompression
open Dao.Core.Structure.SurgicalIntervention

variable {S : Type u} {Q : Type x} {Idx : Type v} {Val : Idx → Type w} {Mech : Type y} {Out : Type z}
  (M : CausalCompressionSystem S Q Idx Val Mech Out)

/-- A passive step or a channel override together with its admissibility proof. -/
abbrev Input := Option {p : Idx × Mech // M.interventions p.1 p.2}

def causalStep (s : S) : Input M → S
  | none => passiveStep M.modular M.sys s
  | some p => doStep M.modular M.sys p.val.1 p.val.2 s

/-- Equality with each possible output encodes the readout using predicates. -/
theorem causalEquivIffSame (s t : S) :
    CausalEquiv M s t ↔ Same (causalStep M) (fun z r => M.eval r = z) s t := by
  constructor
  · refine sameOfClosed (CausalEquiv M) ?_ ?_ s t
    · intro x y e z
      have h := ((causalEquivFixed M).mp e).1
      exact ⟨fun hx => h.symm.trans hx, fun hy => h.trans hy⟩
    · intro x y e i
      have h := ((causalEquivFixed M).mp e).2
      cases i with
      | none => exact h.1
      | some p => exact h.2 p.val.1 p.val.2 p.property
  · intro e
    refine ⟨fun p => Same (causalStep M) (fun z r => M.eval r = z) p.1 p.2, ?_, e⟩
    intro p h
    exact ⟨(sameNow h (M.eval p.2)).mpr rfl, sameStep h none,
      fun i m hi => sameStep h (some ⟨(i, m), hi⟩)⟩

/-- The coinductive causal relation holds exactly when all finite experiments
return equal outputs, including experiments ending before any intervention. -/
theorem causalEquivIffOutputs (s t : S) :
    CausalEquiv M s t ↔ ∀ word : List (Input M),
      M.eval (word.foldl (causalStep M) s) = M.eval (word.foldl (causalStep M) t) := by
  apply (causalEquivIffSame M s t).trans
  constructor
  · intro h word
    exact (h (word, M.eval (word.foldl (causalStep M) t))).mpr rfl
  · intro h k
    exact ⟨fun hs => (h k.1).symm.trans hs, fun ht => (h k.1).trans ht⟩

end Causal

end Dao.Core.Kernel.Continuation
