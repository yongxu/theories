import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Core.Communication.Differences

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Endogenous Induction of Causal Write Graphs and Observation Windows

When a transition system is given on a product of coordinates without a preset dependency graph
or observation window, when is the causal write graph uniquely induced, when does passive
observation leave it non-unique, and what observation window is induced by physical
interior-exterior coupling?

**Main theorem.** `inducedWriteGraphExactMinIff`: lifting `Differences.followsIff` into
`WriteGraph`, on a full product carrier `I → V` with finitely supported
deterministic steps `next : A → (I → V) → I → V`, a drawing `(src, Touched)` fits the dynamics
(`Follows`) if and only if it contains every edge of `inducedWriteGraph next` and every
policy-controlled site of `inducedPolicyWrite next`; thus `(inducedWriteGraph next,
inducedPolicyWrite next)` is the unique minimal causal write graph.

**Main theorem.** `inducedWriteGraphCutIffNonInterference`: an `AirGapCut` in
`inducedWriteGraph next` separating `inducedPolicyWrite next` from `anchor` exists if and only if
`anchor` lies outside `WriteClosure`, and implies full-trace action non-interference at `anchor`
for `next` (matching `Differences.cutIff` over all systems adhering to the induced drawing).

**Main theorem.** `passiveMonistWriteGraphNonUniqueWall`: building on `Differences.eitherAccounts`,
without single-coordinate counterfactual intervention two write graphs with completely disjoint
edge sets both satisfy `Follows` on the same coupled process (whose passive runs are identical
from equal initial states), whereas the empty graph fails.

**Main theorem.** `interiorBisimLargestAndPrefixBlind`: on a deterministic coupled
interior-exterior system `(stepInt, stepExt)` over `Int × Ext`, interior-indistinguishable
exterior bisimulation (`InteriorBisim`) admits a coarsest equivalence relation `InteriorEq`
which is itself an `InteriorBisim`, preserves the actual multi-step coupled interior trace
prefix `interiorPrefix` at every horizon `T` and action stream `a`, and directly yields
`FiniteLog.PrefixSplit`, `SoundAlarm` failure, and `¬ ExactPrefixCert` for any external safety
predicate separating two `InteriorEq`-equivalent exterior states.

**Main theorem.** `oneStepObsNotImplyTwoStepPrefix`: concrete 2-bit sharpness witness showing
that 1-step interior transition agreement alone does NOT imply 2-step `interiorPrefix` agreement
when external states diverge—explaining why multi-step `InteriorBisim` is strictly necessary.

**Main theorem.** `causalGraphOriginConcreteWitness`: exhibits a concrete 3-coordinate system
separating an isolated anchor (induced `AirGapCut` + non-interference) from a single-edge
bridged anchor (induced `WriteClosure` + 3-step action interference).

## Source -> Transformation -> Cost Ledger and Dumb Baseline

- **Sources:** pre-factored product coordinate carrier `I → V`, finite dependence support, and
  single-coordinate counterfactual perturbation (`Differences.Turns`); or an explicit physical
  interior-exterior split `Int × Ext` with coupled step maps `(stepInt, stepExt)`.
- **Transformation:** counterfactual sensitivity extracts the unique minimal `WriteGraph` and
  `policyWrite` set (`Differences.followsIff`), and exterior bisimulation (`InteriorEq`) extracts
  the coarsest multi-step interior-indistinguishable external quotient.
- **Costs and walls:** dropping single-coordinate intervention immediately hits
  `passiveMonistWriteGraphNonUniqueWall` (gauge ambiguity, cf. `Differences.eitherAccounts`);
  external differences inside an `InteriorEq` class remain permanently invisible to every sound
  alarm over coupled interior prefixes (`FiniteLog.splitPassesBad`).
- **Dumb baseline check:** exhaustive single-coordinate bit-flipping recovers the exact same
  minimal graph as any sophisticated causal discovery procedure under full product intervention,
  and both fail identically under passive coupled observation.
-/

namespace Dao.Core.Communication.CausalGraphOrigin

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Communication.Differences

universe u v w

/-! ## 1. Product-Carrier Induced Write Graph and Uniqueness -/

/-- Deterministic product process induced by `next : A → (I → V) → I → V`. -/
def productProcess {I : Type u} {A : Type v} {V : Type w}
    (next : A → (I → V) → I → V) : Process (I → V) A where
  step s a t := ∀ i, t i = next a s i

/-- Causal write graph endogenously induced from single-coordinate counterfactual sensitivity
(`Differences.Turns`): edge `j → i` is present iff changing coordinate `j` alone can change
coordinate `i`'s next value under some action `a`. -/
def inducedWriteGraph {I : Type u} {A : Type v} {V : Type w}
    (next : A → (I → V) → I → V) : WriteGraph I where
  edge j i := ∃ a : A, Turns (fun s => next a s i) j

/-- Policy-controlled sites endogenously induced from action sensitivity: site `i` is touched iff
two actions can produce different next values at `i` from the same state `s`. -/
def inducedPolicyWrite {I : Type u} {A : Type v} {V : Type w}
    (next : A → (I → V) → I → V) (i : I) : Prop :=
  ∃ a b s, next a s i ≠ next b s i

/-- **Unique Minimal Causal Write Graph (`inducedWriteGraphExactMinIff`):**
on a full product carrier `I → V` where each coordinate reads from finitely many coordinates,
a drawing `(src, Touched)` satisfies `Follows` for `productProcess next` if and only if `src`
contains every edge of `inducedWriteGraph next` and `Touched` contains `inducedPolicyWrite next`. -/
theorem inducedWriteGraphExactMinIff {I : Type u} {A : Type v} {V : Type w}
    [DecidableEq I] [DecidableEq V]
    (next : A → (I → V) → I → V)
    (finite : ∀ a i, ∃ l : List I, ∀ s t, (∀ j, j ∈ l → s j = t j) → next a s i = next a t i)
    {src : I → List I} {Touched : I → Prop} [DecidablePred Touched] :
    Follows (productProcess next) (V := fun _ => V) (fun i s => s i) src Touched ↔
      (∀ j i, (inducedWriteGraph next).edge j i → j ∈ src i) ∧
      (∀ i, inducedPolicyWrite next i → Touched i) := by
  have h := followsIff next finite (src := src) (Touched := Touched)
  constructor
  · intro hF
    have ⟨hL, hT⟩ := h.mp hF
    exact ⟨fun j i ⟨a, hTurn⟩ => hL i a j hTurn, hT⟩
  · intro ⟨hG, hP⟩
    exact h.mpr ⟨fun i a j hTurn => hG j i ⟨a, hTurn⟩, hP⟩

/-- Minimality corollary: whenever `(src, Touched)` fits `productProcess next` and `G` lists all
edges of `src`, the induced write graph is a subgraph of `G` and `inducedPolicyWrite` is a
subset of `Touched`. -/
theorem inducedWriteGraphSubgraphOfAnyFitting {I : Type u} {A : Type v} {V : Type w}
    [DecidableEq I] [DecidableEq V]
    (next : A → (I → V) → I → V)
    (finite : ∀ a i, ∃ l : List I, ∀ s t, (∀ j, j ∈ l → s j = t j) → next a s i = next a t i)
    {src : I → List I} {Touched : I → Prop} [DecidablePred Touched]
    (hFit : Follows (productProcess next) (V := fun _ => V) (fun i s => s i) src Touched) :
    (∀ j i, (inducedWriteGraph next).edge j i → j ∈ src i) ∧
    (∀ i, inducedPolicyWrite next i → Touched i) :=
  (inducedWriteGraphExactMinIff next finite).mp hFit

/-! ## 2. Exact Bridge from Induced Write Graph to `AirGapCut` and Non-Interference -/

/-- **Induced Cut Duality and Full-Trace Action Non-Interference
(`inducedWriteGraphCutIffNonInterference`):**
given a finite drawing `src` that exactly realizes `inducedWriteGraph next` (modulo self-loops),
1. an `AirGapCut` separating `inducedPolicyWrite next` from `anchor` exists iff `anchor` lies
   outside `WriteClosure (inducedWriteGraph next) (inducedPolicyWrite next)`;
2. existence of that induced `AirGapCut` is equivalent to universal action non-interference over
   all systems adhering to `(src, inducedPolicyWrite next)` (`Differences.cutIff`);
3. in particular, whenever `¬ WriteClosure (inducedWriteGraph next) (inducedPolicyWrite next)
   anchor`, any two runs of `productProcess next` from the same initial state under arbitrary
   action sequences `a, b : Nat → A` agree at `anchor` at every step `n`. -/
theorem inducedWriteGraphCutIffNonInterference {I : Type u} {A : Type v} {V : Type w}
    [DecidableEq I] [DecidableEq V]
    (next : A → (I → V) → I → V)
    (finite : ∀ a i, ∃ l : List I, ∀ s t, (∀ j, j ∈ l → s j = t j) → next a s i = next a t i)
    {src : I → List I}
    (hDrawn : ∀ i j, j ∈ src i → j = i ∨ (inducedWriteGraph next).edge j i)
    (hListed : ∀ i j, (inducedWriteGraph next).edge j i → j ∈ src i)
    [DecidablePred (inducedPolicyWrite next)]
    (anchor : I) :
    (Nonempty (AirGapCut (inducedWriteGraph next) (inducedPolicyWrite next) anchor) ↔
      ¬ WriteClosure (inducedWriteGraph next) (inducedPolicyWrite next) anchor) ∧
    (Nonempty (AirGapCut (inducedWriteGraph next) (inducedPolicyWrite next) anchor) ↔
      ∀ (S : Type u) (W : I → Type) (P : Process S Bool) (see : ∀ i, S → W i)
        (a b : Nat → Bool) (x y : Nat → S) (n : Nat),
        Follows P see src (inducedPolicyWrite next) →
        Runs P a x n → Runs P b y n → x 0 = y 0 → see anchor (x n) = see anchor (y n)) ∧
    (¬ WriteClosure (inducedWriteGraph next) (inducedPolicyWrite next) anchor →
      ∀ (a b : Nat → A) (x y : Nat → I → V) (n : Nat),
        Runs (productProcess next) a x n →
        Runs (productProcess next) b y n →
        x 0 = y 0 →
        x n anchor = y n anchor) := by
  have hDual : Nonempty (AirGapCut (inducedWriteGraph next) (inducedPolicyWrite next) anchor) ↔
      ¬ WriteClosure (inducedWriteGraph next) (inducedPolicyWrite next) anchor :=
    (notWriteClosureIffNonemptyAirGapCut (inducedWriteGraph next)
      (inducedPolicyWrite next) anchor).symm
  have hCut : Nonempty (AirGapCut (inducedWriteGraph next) (inducedPolicyWrite next) anchor) ↔
      ∀ (S : Type u) (W : I → Type) (P : Process S Bool) (see : ∀ i, S → W i)
        (a b : Nat → Bool) (x y : Nat → S) (n : Nat),
        Follows P see src (inducedPolicyWrite next) →
        Runs P a x n → Runs P b y n → x 0 = y 0 → see anchor (x n) = see anchor (y n) :=
    cutIff hDrawn hListed
  have hFit : Follows (productProcess next) (V := fun _ => V) (fun i s => s i)
      src (inducedPolicyWrite next) :=
    (inducedWriteGraphExactMinIff next finite).mpr ⟨fun j i hE => hListed i j hE, fun _ h => h⟩
  refine ⟨hDual, hCut, ?_⟩
  intro hNotCl a b x y n hx hy hEq0
  have ⟨cut⟩ := hDual.mpr hNotCl
  exact cutKeeps cut hDrawn
    (fun k hk _ _ _ _ _ _ hs ht hLike =>
      hFit k hs ht hLike fun hW => (cut.policyDisjoint k hW hk).elim)
    hx hy (fun _ _ => by rw [hEq0]) anchor cut.anchorIn

/-! ## 3. Passive Coupled Non-Uniqueness Wall -/

/-- Two-site identity write graph where every site reads only from `false`. -/
def leftSourceGraph : WriteGraph Bool where
  edge j _ := j = false

/-- Two-site identity write graph where every site reads only from `true`. -/
def rightSourceGraph : WriteGraph Bool where
  edge j _ := j = true

/-- **Passive Coupled Non-Uniqueness Wall (`passiveMonistWriteGraphNonUniqueWall`):**
building on `Differences.eitherAccounts`, when coordinates are coupled (cannot be intervened on
independently), two write graphs `leftSourceGraph` and `rightSourceGraph` with completely disjoint
edge sets both fit the exact same coupled process (whose passive runs from equal initial states
are identically equal at every step `n`), while the empty graph does not fit. Hence passive
observation cannot uniquely induce a causal write graph. -/
theorem passiveMonistWriteGraphNonUniqueWall :
    let P : Process Bool Unit := ⟨fun s _ t => t = s⟩
    let see : Bool → Bool → Bool := fun _ s => s
    let srcL : Bool → List Bool := fun _ => [false]
    let srcR : Bool → List Bool := fun _ => [true]
    (∀ j i, ¬ (leftSourceGraph.edge j i ∧ rightSourceGraph.edge j i)) ∧
    (∀ i j, j ∈ srcL i ↔ leftSourceGraph.edge j i) ∧
    (∀ i j, j ∈ srcR i ↔ rightSourceGraph.edge j i) ∧
    Follows P (V := fun _ => Bool) see srcL (fun _ => False) ∧
    Follows P (V := fun _ => Bool) see srcR (fun _ => False) ∧
    ¬ Follows P (V := fun _ => Bool) see (fun _ => []) (fun _ => False) ∧
    (∀ (a b : Nat → Unit) (x y : Nat → Bool) (n : Nat),
      Runs P a x n → Runs P b y n → x 0 = y 0 → x n = y n) := by
  intro P see srcL srcR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ ⟨hL, hR⟩
    exact Bool.noConfusion (hL.symm.trans hR)
  · intro _ j
    refine ⟨?_, fun h => h ▸ List.Mem.head []⟩
    intro h
    cases h with
    | head => rfl
    | tail _ h' => nomatch h'
  · intro _ j
    refine ⟨?_, fun h => h ▸ List.Mem.head []⟩
    intro h
    cases h with
    | head => rfl
    | tail _ h' => nomatch h'
  · intro _ _ _ _ _ _ _ hs ht h _
    cases hs; cases ht
    exact h false (List.Mem.head [])
  · intro _ _ _ _ _ _ _ hs ht h _
    cases hs; cases ht
    exact h true (List.Mem.head [])
  · intro h
    exact Bool.noConfusion
      (h true (s := true) (t := false) (a := ()) (b := ()) rfl rfl (fun _ hj => nomatch hj)
        fun _ => rfl)
  · intro a b x y n hx hy h0
    induction n with
    | zero => exact h0
    | succ k ih =>
      have hStepX : x (k + 1) = x k := hx k (Nat.lt_succ_self k)
      have hStepY : y (k + 1) = y k := hy k (Nat.lt_succ_self k)
      have hPrev : x k = y k := ih (fun m hm => hx m (Nat.lt_succ_of_lt hm))
        (fun m hm => hy m (Nat.lt_succ_of_lt hm))
      exact hStepX.trans (hPrev.trans hStepY.symm)

/-! ## 4. Multi-Step Exterior Bisimulation and Coupled Interior Prefix Blindness -/

/-- Joint deterministic step of a coupled interior-exterior system on `Int × Ext`. -/
def coupledStep {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    (a : A) (s : Int × Ext) : Int × Ext :=
  (stepInt s.1 s.2 a, stepExt s.1 s.2 a)

/-- Coupled state at step `t` under action stream `a : Nat → A`. -/
def coupledState {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    (a : Nat → A) : Nat → Int × Ext → Int × Ext
  | 0, s => s
  | t + 1, s => coupledStep stepInt stepExt (a t) (coupledState stepInt stepExt a t s)

/-- Actual multi-step interior trace prefix `[i₀, i₁, ..., i_T]` produced by running the coupled
interior-exterior system `(stepInt, stepExt)` for `T` steps under action stream `a`. -/
def interiorPrefix {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    (a : Nat → A) : Nat → Int × Ext → List Int
  | 0, s => [s.1]
  | t + 1, s =>
    interiorPrefix stepInt stepExt a t s ++ [(coupledState stepInt stepExt a (t + 1) s).1]

/-- An exterior relation `R : Ext → Ext → Prop` is an **interior-indistinguishable exterior
bisimulation** (`InteriorBisim`) iff related external states induce identical one-step interior
transitions for all `(i, a)` AND remain related after every joint step. -/
def InteriorBisim {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    (R : Ext → Ext → Prop) : Prop :=
  ∀ e₁ e₂, R e₁ e₂ →
    ∀ i a, stepInt i e₁ a = stepInt i e₂ a ∧ R (stepExt i e₁ a) (stepExt i e₂ a)

/-- Coarsest (union-maximal) interior-indistinguishable exterior equivalence relation. -/
def InteriorEq {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    (e₁ e₂ : Ext) : Prop :=
  ∃ R : Ext → Ext → Prop, InteriorBisim stepInt stepExt R ∧ R e₁ e₂

/-- `InteriorEq` is itself an `InteriorBisim`, is an equivalence relation on `Ext`, and contains
every `InteriorBisim R` (making it the genuinely coarsest multi-step interior-indistinguishable
exterior quotient without requiring `propext` or `funext`). -/
theorem interiorEqIsCoarsestBisim {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext) :
    InteriorBisim stepInt stepExt (InteriorEq stepInt stepExt) ∧
    (∀ e, InteriorEq stepInt stepExt e e) ∧
    (∀ e₁ e₂, InteriorEq stepInt stepExt e₁ e₂ → InteriorEq stepInt stepExt e₂ e₁) ∧
    (∀ e₁ e₂ e₃, InteriorEq stepInt stepExt e₁ e₂ → InteriorEq stepInt stepExt e₂ e₃ →
      InteriorEq stepInt stepExt e₁ e₃) ∧
    (∀ R, InteriorBisim stepInt stepExt R →
      ∀ e₁ e₂, R e₁ e₂ → InteriorEq stepInt stepExt e₁ e₂) := by
  refine ⟨?_, ?_, ?_, ?_, fun R hR e₁ e₂ h => ⟨R, hR, h⟩⟩
  · intro e₁ e₂ ⟨R, hR, h12⟩ i a
    have ⟨hInt, hExt⟩ := hR e₁ e₂ h12 i a
    exact ⟨hInt, ⟨R, hR, hExt⟩⟩
  · intro e
    exact ⟨Eq, fun _ _ h _ _ => h ▸ ⟨rfl, rfl⟩, rfl⟩
  · intro e₁ e₂ ⟨R, hR, h12⟩
    refine ⟨fun x y => R y x, ?_, h12⟩
    intro x y hxy i a
    have ⟨hInt, hExt⟩ := hR y x hxy i a
    exact ⟨hInt.symm, hExt⟩
  · intro e₁ e₂ e₃ ⟨R₁, hR₁, h12⟩ ⟨R₂, hR₂, h23⟩
    refine ⟨fun x z => ∃ y, R₁ x y ∧ R₂ y z, ?_, ⟨e₂, h12, h23⟩⟩
    intro x z ⟨y, hxy, hyz⟩ i a
    have ⟨hInt₁, hExt₁⟩ := hR₁ x y hxy i a
    have ⟨hInt₂, hExt₂⟩ := hR₂ y z hyz i a
    exact ⟨hInt₁.trans hInt₂, ⟨stepExt i y a, hExt₁, hExt₂⟩⟩

private theorem interiorBisimPreservesCoupledState {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    {R : Ext → Ext → Prop} (hR : InteriorBisim stepInt stepExt R)
    (a : Nat → A) (i₀ : Int) {e₁ e₂ : Ext} (h12 : R e₁ e₂) :
    ∀ t : Nat,
      (coupledState stepInt stepExt a t (i₀, e₁)).1 =
        (coupledState stepInt stepExt a t (i₀, e₂)).1 ∧
      R (coupledState stepInt stepExt a t (i₀, e₁)).2
        (coupledState stepInt stepExt a t (i₀, e₂)).2
  | 0 => ⟨rfl, h12⟩
  | t + 1 => by
    have ⟨hIntPrev, hExtPrev⟩ := interiorBisimPreservesCoupledState stepInt stepExt hR a i₀ h12 t
    unfold coupledState coupledStep
    have ⟨hIntNext, hExtNext⟩ := hR _ _ hExtPrev (coupledState stepInt stepExt a t (i₀, e₁)).1 (a t)
    rw [hIntPrev] at hIntNext hExtNext ⊢
    exact ⟨hIntNext, hExtNext⟩

/-- Any `InteriorEq`-equivalent exterior states produce literally identical coupled interior
prefixes at EVERY horizon `T`, initial interior state `i₀`, and action stream `a`. -/
theorem interiorEqPreservesInteriorPrefix {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext)
    (a : Nat → A) (i₀ : Int) {e₁ e₂ : Ext} (hEq : InteriorEq stepInt stepExt e₁ e₂) :
    ∀ T : Nat,
      interiorPrefix stepInt stepExt a T (i₀, e₁) =
        interiorPrefix stepInt stepExt a T (i₀, e₂)
  | 0 => rfl
  | T + 1 => by
    obtain ⟨R, hR, h12⟩ := hEq
    have hPref := interiorEqPreservesInteriorPrefix stepInt stepExt a i₀ ⟨R, hR, h12⟩ T
    have hNext := (interiorBisimPreservesCoupledState stepInt stepExt hR a i₀ h12 (T + 1)).1
    unfold interiorPrefix
    rw [hPref, hNext]

/-- **Coarsest Exterior Bisimulation and Coupled Interior Prefix Blindness
(`interiorBisimLargestAndPrefixBlind`):**
on any coupled interior-exterior system `(stepInt, stepExt)`:
1. `InteriorEq` is the coarsest `InteriorBisim` equivalence relation;
2. for any two `InteriorEq`-equivalent exterior states `eGood, eBad` in domain `D` separated by
   an external safety predicate `Safe : Int × Ext → Prop`, at EVERY horizon `T` and EVERY action
   stream `a`, the actual coupled interior prefix `interiorPrefix stepInt stepExt a` exhibits
   `PrefixSplit`, EVERY sound alarm reading only `interiorPrefix` misses `(i₀, eBad)`, and
   `¬ ExactPrefixCert` holds. -/
theorem interiorBisimLargestAndPrefixBlind {Int : Type u} {Ext : Type v} {A : Type w}
    (stepInt : Int → Ext → A → Int) (stepExt : Int → Ext → A → Ext) :
    (InteriorBisim stepInt stepExt (InteriorEq stepInt stepExt) ∧
      ∀ R, InteriorBisim stepInt stepExt R →
        ∀ e₁ e₂, R e₁ e₂ → InteriorEq stepInt stepExt e₁ e₂) ∧
    (∀ (a : Nat → A) (D Safe : Int × Ext → Prop) (i₀ : Int) (eGood eBad : Ext),
      D (i₀, eGood) → D (i₀, eBad) →
      Safe (i₀, eGood) → ¬ Safe (i₀, eBad) →
      InteriorEq stepInt stepExt eGood eBad →
      ∀ T : Nat,
        PrefixSplit (interiorPrefix stepInt stepExt a) D Safe T ∧
        (∀ alarm : List Int → Bool, SoundAlarm (interiorPrefix stepInt stepExt a) D Safe T alarm →
          ∃ u, D u ∧ ¬ Safe u ∧ alarm (interiorPrefix stepInt stepExt a T u) = false) ∧
        ¬ ExactPrefixCert (interiorPrefix stepInt stepExt a) D Safe T) := by
  have hCoarse := interiorEqIsCoarsestBisim stepInt stepExt
  refine ⟨⟨hCoarse.1, hCoarse.2.2.2.2⟩, ?_⟩
  intro a D Safe i₀ eGood eBad hDG hDB hSG hNB hEq T
  have hSame : interiorPrefix stepInt stepExt a T (i₀, eGood) =
      interiorPrefix stepInt stepExt a T (i₀, eBad) :=
    interiorEqPreservesInteriorPrefix stepInt stepExt a i₀ hEq T
  have hSplit : PrefixSplit (interiorPrefix stepInt stepExt a) D Safe T :=
    ⟨(i₀, eGood), (i₀, eBad), hDG, hDB, hSame, hSG, hNB⟩
  exact ⟨hSplit, fun alarm hS => ⟨(i₀, eBad), hDB, hNB, by
    have hG := hS (i₀, eGood) hDG hSG
    rw [hSame] at hG
    exact hG⟩,
    splitRefutesExactCert hSplit⟩

/-- **Sharpness Counterexample (`oneStepObsNotImplyTwoStepPrefix`):**
1-step interior transition agreement does NOT imply 2-step interior prefix agreement when
external states evolve differently: on `Int = Bool`, `Ext = Bool × Bool` (where the second bit
is hidden at step 1 and copied into the first bit for step 2), `e₁ = (false, false)` and
`e₂ = (false, true)` agree identically on 1-step `stepInt` for all `(i, a)`, yet diverge at
step 2 of `interiorPrefix` (and are not `InteriorEq`). -/
theorem oneStepObsNotImplyTwoStepPrefix :
    let stepInt : Bool → (Bool × Bool) → Unit → Bool := fun _ e _ => e.1
    let stepExt : Bool → (Bool × Bool) → Unit → Bool × Bool := fun _ e _ => (e.2, e.2)
    let e₁ : Bool × Bool := (false, false)
    let e₂ : Bool × Bool := (false, true)
    (∀ i a, stepInt i e₁ a = stepInt i e₂ a) ∧
    interiorPrefix stepInt stepExt (fun _ => ()) 1 (false, e₁) =
      interiorPrefix stepInt stepExt (fun _ => ()) 1 (false, e₂) ∧
    interiorPrefix stepInt stepExt (fun _ => ()) 2 (false, e₁) ≠
      interiorPrefix stepInt stepExt (fun _ => ()) 2 (false, e₂) ∧
    ¬ InteriorEq stepInt stepExt e₁ e₂ := by
  intro stepInt stepExt e₁ e₂
  have hNe2 : interiorPrefix stepInt stepExt (fun _ => ()) 2 (false, e₁) ≠
      interiorPrefix stepInt stepExt (fun _ => ()) 2 (false, e₂) := by
    intro hEq
    -- Step-2 prefixes are `[false, false, false]` vs `[false, false, true]`
    have hTail1 : [false, false] = [false, true] := List.cons.inj hEq |>.2
    have hTail2 : [false] = [true] := List.cons.inj hTail1 |>.2
    exact Bool.noConfusion (List.cons.inj hTail2).1
  refine ⟨fun _ _ => rfl, rfl, hNe2, fun hBis => ?_⟩
  exact hNe2 (interiorEqPreservesInteriorPrefix stepInt stepExt (fun _ => ()) false hBis 2)

/-! ## 5. Concrete 3-Coordinate Witness Separating Isolated vs. Bridged Anchors -/

/-- Three-coordinate node labels for the concrete induced-graph witness. -/
inductive Node3 where
  | policy
  | relay
  | anchor
  deriving DecidableEq

/-- Isolated transition: action writes `.policy`, `.relay` copies `.policy`, `.anchor` keeps
itself unchanged. -/
def isolatedNext (a : Bool) (s : Node3 → Bool) : Node3 → Bool
  | .policy => a
  | .relay  => s .policy
  | .anchor => s .anchor

/-- Bridged transition: action writes `.policy`, `.relay` copies `.policy`, and `.anchor` copies
`.relay` (forming a 2-hop induced path `.policy → .relay → .anchor`). -/
def bridgedNext (a : Bool) (s : Node3 → Bool) : Node3 → Bool
  | .policy => a
  | .relay  => s .policy
  | .anchor => s .relay

private theorem isolatedFinite (a : Bool) (i : Node3) :
    ∃ l : List Node3, ∀ s t, (∀ j, j ∈ l → s j = t j) →
      isolatedNext a s i = isolatedNext a t i := by
  cases i with
  | policy => exact ⟨[], fun _ _ _ => rfl⟩
  | relay => exact ⟨[.policy], fun s t h => h .policy (List.Mem.head [])⟩
  | anchor => exact ⟨[.anchor], fun s t h => h .anchor (List.Mem.head [])⟩

private def isolatedSrc : Node3 → List Node3
  | .policy => []
  | .relay  => [.policy]
  | .anchor => [.anchor]

private theorem isolatedEdgeChar (j i : Node3) :
    (inducedWriteGraph isolatedNext).edge j i ↔
      (j = .policy ∧ i = .relay) ∨ (j = .anchor ∧ i = .anchor) := by
  constructor
  · rintro ⟨a, s, t, hOff, hNe⟩
    cases i with
    | policy => exact absurd rfl hNe
    | relay =>
      cases j with
      | policy => exact Or.inl ⟨rfl, rfl⟩
      | relay => exact absurd (hOff .policy (fun h => Node3.noConfusion h)) hNe
      | anchor => exact absurd (hOff .policy (fun h => Node3.noConfusion h)) hNe
    | anchor =>
      cases j with
      | anchor => exact Or.inr ⟨rfl, rfl⟩
      | policy => exact absurd (hOff .anchor (fun h => Node3.noConfusion h)) hNe
      | relay => exact absurd (hOff .anchor (fun h => Node3.noConfusion h)) hNe
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨false, fun _ => false, fun k => match k with | .policy => true | _ => false, ?_, Bool.noConfusion⟩
      intro k hk
      cases k with
      | policy => exact False.elim (hk rfl)
      | relay => rfl
      | anchor => rfl
    · refine ⟨false, fun _ => false, fun k => match k with | .anchor => true | _ => false, ?_, Bool.noConfusion⟩
      intro k hk
      cases k with
      | policy => rfl
      | relay => rfl
      | anchor => exact False.elim (hk rfl)

private theorem isolatedPolicyChar (i : Node3) :
    inducedPolicyWrite isolatedNext i ↔ i = .policy := by
  constructor
  · rintro ⟨a, b, s, hNe⟩
    cases i with
    | policy => rfl
    | relay => exact absurd rfl hNe
    | anchor => exact absurd rfl hNe
  · rintro rfl
    exact ⟨false, true, fun _ => false, Bool.noConfusion⟩

private theorem bridgedEdgePolicyRelay :
    (inducedWriteGraph bridgedNext).edge .policy .relay := by
  refine ⟨false, fun _ => false, fun k => match k with | .policy => true | _ => false, ?_, Bool.noConfusion⟩
  intro k hk
  cases k with
  | policy => exact False.elim (hk rfl)
  | relay => rfl
  | anchor => rfl

private theorem bridgedEdgeRelayAnchor :
    (inducedWriteGraph bridgedNext).edge .relay .anchor := by
  refine ⟨false, fun _ => false, fun k => match k with | .relay => true | _ => false, ?_, Bool.noConfusion⟩
  intro k hk
  cases k with
  | policy => rfl
  | relay => exact False.elim (hk rfl)
  | anchor => rfl

private theorem bridgedPolicyAtPolicy :
    inducedPolicyWrite bridgedNext .policy :=
  ⟨false, true, fun _ => false, Bool.noConfusion⟩

/-- **Concrete Witness (`causalGraphOriginConcreteWitness`):**
1. On `isolatedNext`, the induced write graph excludes `.anchor` from `WriteClosure`, admits an
   explicit `AirGapCut`, and forces full-trace action non-interference at `.anchor`.
2. On `bridgedNext`, the induced write graph derives the 2-hop path `.policy → .relay → .anchor`,
   putting `.anchor` inside `WriteClosure`, refuting every `AirGapCut`, and witnessing two action
   sequences from the same initial state that diverge at `.anchor` in 3 steps. -/
theorem causalGraphOriginConcreteWitness :
    (Nonempty (AirGapCut (inducedWriteGraph isolatedNext)
      (inducedPolicyWrite isolatedNext) .anchor) ∧
      ∀ (a b : Nat → Bool) (x y : Nat → Node3 → Bool) (n : Nat),
        Runs (productProcess isolatedNext) a x n →
        Runs (productProcess isolatedNext) b y n →
        x 0 = y 0 → x n .anchor = y n .anchor) ∧
    (WriteClosure (inducedWriteGraph bridgedNext) (inducedPolicyWrite bridgedNext) .anchor ∧
      ¬ Nonempty (AirGapCut (inducedWriteGraph bridgedNext)
        (inducedPolicyWrite bridgedNext) .anchor) ∧
      ∃ (a b : Nat → Bool) (x y : Nat → Node3 → Bool),
        Runs (productProcess bridgedNext) a x 3 ∧
        Runs (productProcess bridgedNext) b y 3 ∧
        x 0 = y 0 ∧ x 3 .anchor ≠ y 3 .anchor) := by
  have hIsoCut : AirGapCut (inducedWriteGraph isolatedNext)
      (inducedPolicyWrite isolatedNext) .anchor :=
    { shielded := fun k => k = .anchor
      anchorIn := rfl
      policyDisjoint := fun k hW hSh =>
        Node3.noConfusion (((isolatedPolicyChar k).mp hW).symm.trans hSh)
      backwardClosed := fun u hu v hEdge =>
        match (isolatedEdgeChar v .anchor).mp (hu ▸ hEdge) with
        | .inl ⟨_, hEq⟩ => Node3.noConfusion hEq
        | .inr ⟨hV, _⟩ => hV }
  have hIsoNotCl : ¬ WriteClosure (inducedWriteGraph isolatedNext)
      (inducedPolicyWrite isolatedNext) .anchor :=
    (notWriteClosureIffNonemptyAirGapCut _ _ _).mpr ⟨hIsoCut⟩
  have hDecPol : DecidablePred (inducedPolicyWrite isolatedNext) := fun i =>
    match i with
    | .policy => isTrue ((isolatedPolicyChar .policy).mpr rfl)
    | .relay => isFalse (fun h => by have := (isolatedPolicyChar .relay).mp h; exact Node3.noConfusion this)
    | .anchor => isFalse (fun h => by have := (isolatedPolicyChar .anchor).mp h; exact Node3.noConfusion this)
  have hDrawn : ∀ i j, j ∈ isolatedSrc i → j = i ∨ (inducedWriteGraph isolatedNext).edge j i := by
    intro i j hj
    cases i with
    | policy => nomatch hj
    | relay =>
      cases hj with
      | head => exact Or.inr ((isolatedEdgeChar .policy .relay).mpr (Or.inl ⟨rfl, rfl⟩))
      | tail _ h => nomatch h
    | anchor =>
      cases hj with
      | head => exact Or.inl rfl
      | tail _ h => nomatch h
  have hListed : ∀ i j, (inducedWriteGraph isolatedNext).edge j i → j ∈ isolatedSrc i := by
    intro i j hE
    rcases (isolatedEdgeChar j i).mp hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact List.Mem.head []
    · exact List.Mem.head []
  have hBridgeCl : WriteClosure (inducedWriteGraph bridgedNext)
      (inducedPolicyWrite bridgedNext) .anchor :=
    Or.inr ⟨.policy, bridgedPolicyAtPolicy,
      WriteReach.more bridgedEdgePolicyRelay (WriteReach.one bridgedEdgeRelayAnchor)⟩
  have hBridgeNoCut : ¬ Nonempty (AirGapCut (inducedWriteGraph bridgedNext)
      (inducedPolicyWrite bridgedNext) .anchor) :=
    fun hC => (notWriteClosureIffNonemptyAirGapCut _ _ _).mpr hC hBridgeCl
  let s0 : Node3 → Bool := fun _ => false
  let x : Nat → Node3 → Bool
    | 0 => s0
    | 1 => bridgedNext true s0
    | 2 => bridgedNext true (bridgedNext true s0)
    | _ + 3 => bridgedNext true (bridgedNext true (bridgedNext true s0))
  let y : Nat → Node3 → Bool := fun _ => s0
  have hx : Runs (productProcess bridgedNext) (fun _ => true) x 3 := by
    intro t ht
    cases t with
    | zero => intro k; rfl
    | succ t1 =>
      cases t1 with
      | zero => intro k; rfl
      | succ t2 =>
        cases t2 with
        | zero => intro k; rfl
        | succ _ => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 _) ht)
  have hy : Runs (productProcess bridgedNext) (fun _ => false) y 3 := by
    intro t _ k
    cases k <;> rfl
  refine ⟨⟨⟨hIsoCut⟩,
    (inducedWriteGraphCutIffNonInterference isolatedNext isolatedFinite hDrawn hListed .anchor).2.2
      hIsoNotCl⟩,
    ⟨hBridgeCl, hBridgeNoCut, fun _ => true, fun _ => false, x, y, hx, hy, rfl, Bool.noConfusion⟩⟩

end Dao.Core.Communication.CausalGraphOrigin
