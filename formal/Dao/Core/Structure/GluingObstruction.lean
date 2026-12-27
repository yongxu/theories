import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.ChoiceScope
import Dao.Core.Kernel.FiniteResponse
import Dao.Core.Kernel.ResponseDiagnosis
import Dao.Core.Kernel.FiniteReading

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Gluing Obstructions for Partial-Observation Multi-Agent Systems

**Main theorem.** `acyclicOverlapGluesGlobal`: on a tree-structured `OverlapSystem (Fin n) V`
whose constraints are supported on the tree (`SupportedOnTree`), parent-before-child elimination
yields a `GlobalSection`.
**Main theorem.** `cycleGluesIffHolonomyFixpoint`: a finite deterministic cycle glues globally if
and only if its composed cycle holonomy has a fixed point whose intermediate iterates stay inside
every vertex domain.

**See also.** `Dao.Core.Structure.HypergraphGluing` generalizes both theorems via
`Dao.Core.Structure.HypergraphGluing.joinTreeOfferIff` /
`Dao.Core.Structure.HypergraphGluing.acyclicOverlapGluesGlobalOfJoinTree` (recovering
`acyclicOverlapGluesGlobal`),
`Dao.Core.Structure.HypergraphGluing.relCycleGluesIffDiag` (generalizing
`cycleGluesIffHolonomyFixpoint` to non-deterministic relations),
`Dao.Core.Structure.HypergraphGluing.principalBundleGluesIffCyclesTrivial`, and
`Dao.Core.Structure.HypergraphGluing.parityGluesIffNoContradiction`.

**Proved inside this model:**
1. Finite/indexed patch-agent overlap systems (`OverlapSystem`, `LocalChoice`, `PairwiseCompat`,
   `GlobalSection`) with exact bridges to `HorizonAtlas` (`atlasToOverlap`,
   `pairwiseCompatAtlasIff`, `globalSectionAtlasIff`) and Rank-0 static rectangular factorization
   (`StaticRectOn`, `localPolicySolvableIffStaticRect`, `canShareImpliesLocalPolicy`).
2. `acyclicOverlapGlues`: constructive tree / parent-before-child elimination on
   `OverlapSystem (Fin n) V`. Its conclusion is only `TreeGlobalSection`: constraints of `S` off the
   parent→child edges are not checked. `acyclicOverlapGluesGlobal` adds the hypothesis that `S`
   itself is supported on the tree (`SupportedOnTree`) and concludes `GlobalSection S`.
3. `cycleGluesIffHolonomyFixpoint`: exact characterization of global compatibility on a finite
   deterministic cycle via a fixed point of the composed cycle holonomy whose intermediate iterates
   stay inside every vertex domain.
4. `threePartyXorCycleObstruction`: explicit 3-agent `Bool` inequality cycle where every 2-of-3
   subset admits a joint solution while no 3-party global solution exists, paired with an exact
   parity-gauge map into `HorizonAtlas.mobiusAtlas` and an adapter to
   `HorizonAtlas.mobiusTricycleLocallyValidNoGlobal`.
5. `asymmetricVisibilityIntersectionWitness`: the 4-situation, 2-agent asymmetric-visibility
   table from `docs/design/MATHEMATICAL-DIRECTION.zh.md §10` (joint visibility succeeds in 2
   messages; hiding the message from agent 2 rules out 2 messages and allows 3 messages under both
   `a2 = 0` and `a2 = 1`; intersecting agent 2's per-situation allowed sets before grouping yields
   a false positive).
6. `oneBitRepairsTableIff` (plus `binaryBitRestoresIff` and `k3NoSingleBitRepair`): exact
   characterization of when adding one shared 1-bit signal (`Bool`) gives a finite response table
   `(states, menu, ok)` a correct non-blocking response rule, reusing `FiniteResponse.repairIff`,
   `ResponseDiagnosis.supplementIff`, `ResponseDiagnosis.yesNoIff`, and `FiniteReading.extraIff`.
   These are not statements about `OverlapSystem` or `GlobalSection`; the XOR triangle of
   item 4 is not repaired by any bit (`noBitRepairsXor`).
7. Countermodels. For `acyclicOverlapGlues`: `droppingSerialExtBreaksGluing`,
   `droppingRootNonemptyBreaksGluing`, and `droppingParentLtBreaksTreeConclusion` each drop one
   premise and refute its tree conclusion. For `acyclicOverlapGluesGlobal`: `xorFin3DropsOnlyOff`
   drops only the off-tree clause of `SupportedOnTree`. `treeSectionWithoutGlobalSection` drops no
   premise of `acyclicOverlapGlues`: every hypothesis and the tree conclusion hold there, and only
   the stronger `GlobalSection` fails. For `cycleGluesIffHolonomyFixpoint`:
   `holonomyFixpointWithoutDomainStayInsufficient` drops domain-staying on intermediate iterates.

**External assumptions & scope:**
All results are pure discrete/combinatorial theorems over explicitly supplied finite tables,
domains, compatibility relations, and observation maps (`验 ⊭`, `独 ⊭`). They do not prove that a
real-world system obeys the modeled overlap graph, that a proposed signal is observable in time,
that agents share incentives, or that any learning process discovered the policy.

**Classical counterparts (no novelty claim):**
- Čech 0-cochains / sheaf gluing and discrete monodromy/holonomy (cf. `HorizonAtlas`,
  `CoveringAndGluing`).
- Tree-structured CSP backtrack-free consistency (Freuder 1982).
- Graph 2-coloring / odd-cycle parity obstruction ($C_3$ XOR-SAT inconsistency).
- Decentralized information patterns and team decision theory (Witsenhausen 1968; Marschak–Radner).
- Hypergraph 2-coloring / minimal separating bit codes for finite response tables.
-/

namespace Dao.Core.Structure.GluingObstruction

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.FiniteResponse
open Dao.Core.Kernel.ResponseDiagnosis
open Dao.Core.Kernel.FiniteReading
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.ChoiceScope

universe u v w x

/-! ## 1. Overlap Systems & Bridges to `HorizonAtlas` and `ChoiceScope` -/

/-- A patch/agent overlap system: each index `i : I` carries a local domain `dom i : V → Prop`,
and each ordered pair `(i, j)` carries a pairwise compatibility relation `compat i j`. -/
structure OverlapSystem (I : Type u) (V : Type v) where
  dom : I → V → Prop
  compat : I → I → V → V → Prop

/-- A local choice for agent/patch `i` lying inside `i`'s local domain. -/
structure LocalChoice {I : Type u} {V : Type v} (S : OverlapSystem I V) (i : I) where
  val : V
  mem : S.dom i val

/-- Every ordered pair of agents/patches admits compatible local choices. -/
def PairwiseCompat {I : Type u} {V : Type v} (S : OverlapSystem I V) : Prop :=
  ∀ i j : I, ∃ (x : LocalChoice S i) (y : LocalChoice S j), S.compat i j x.val y.val

/-- A global assignment lying in every local domain and satisfying every pairwise constraint. -/
def GlobalSection {I : Type u} {V : Type v} (S : OverlapSystem I V) : Prop :=
  ∃ g : I → V, (∀ i : I, S.dom i (g i)) ∧ (∀ i j : I, S.compat i j (g i) (g j))

/-- Every global section trivially restricts to compatible local choices on every pair. -/
theorem globalSectionImpliesPairwiseCompat {I : Type u} {V : Type v}
    {S : OverlapSystem I V} (h : GlobalSection S) : PairwiseCompat S := by
  obtain ⟨g, hDom, hCompat⟩ := h
  exact fun i j => ⟨⟨g i, hDom i⟩, ⟨g j, hDom j⟩, hCompat i j⟩

/-- View a `HorizonAtlas` as an `OverlapSystem` whose local values are sections `Claim → Val`,
whose domains are `A.admissible`, and whose compatibility is agreement on patch overlaps. -/
def atlasToOverlap {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : OverlapSystem Patch (Claim → Val) where
  dom k s := A.admissible k s
  compat k₁ k₂ s₁ s₂ := ∀ c : Claim, A.covers k₁ c → A.covers k₂ c → s₁ c = s₂ c

/-- Exact correspondence between pairwise compatibility of `atlasToOverlap A` and
`HorizonAtlas.PairwiseOverlapConsistent A`. -/
theorem pairwiseCompatAtlasIff {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) :
    PairwiseCompat (atlasToOverlap A) ↔ PairwiseOverlapConsistent A :=
  ⟨fun h k₁ k₂ =>
    let ⟨x, y, hc⟩ := h k₁ k₂
    ⟨⟨x.val, x.mem⟩, ⟨y.val, y.mem⟩, hc⟩,
   fun h k₁ k₂ =>
    let ⟨s₁, s₂, hc⟩ := h k₁ k₂
    ⟨⟨s₁.sec, s₁.valid⟩, ⟨s₂.sec, s₂.valid⟩, hc⟩⟩

/-- Exact correspondence between global sections of `atlasToOverlap A` and
`HorizonAtlas.GlobalSection A` under locality and a covering home-patch selector. -/
theorem globalSectionAtlasIff {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection (atlasToOverlap A) ↔ HorizonAtlas.GlobalSection A :=
  ⟨fun ⟨σ, hDom, hCompat⟩ =>
    HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov (fun k => ⟨σ k, hDom k⟩) hCompat,
   fun ⟨g, hg⟩ =>
    ⟨fun _ => g, fun k => hg k, fun _ _ _ _ _ => rfl⟩⟩

/-- Rank-0 static rectangular hull over a state subset `U` and joint relation `D`, mirroring the
rectangular condition of `Dao.Alignment.Theory.DecentralizedCompat.RectOn` without importing
Rank-3 Alignment modules. -/
def StaticRectOn {S : Type u} {I : Type v} {ObsI : I → Type w} {ActI : I → Type x}
    (obs : ∀ i : I, S → ObsI i)
    (U : S → Prop) (D : S → (∀ i : I, ActI i) → Prop)
    (s : S) (a : ∀ i : I, ActI i) : Prop :=
  ∀ i : I, ∃ s' a', U s' ∧ D s' a' ∧ obs i s' = obs i s ∧ a' i = a i

/-- Existence of a deterministic local-observation policy satisfying `ok` on all states in `U`. -/
def LocalPolicySolvable {S : Type u} {I : Type v} {ObsI : I → Type w} {ActI : I → Type x}
    (obs : ∀ i : I, S → ObsI i) (ok : S → (∀ i : I, ActI i) → Prop) (U : S → Prop) : Prop :=
  ∃ pi : ∀ i : I, ObsI i → ActI i, ∀ s, U s → ok s (fun i => pi i (obs i s))

/-- Constructive static rectangular factorization (Rank-0, zero `funext`, zero `Classical.choice`):
assuming `ok` depends only on the pointwise action profile, a deterministic local-observation
policy exists on `U` iff there exist a joint relation `D` and witness policy `pi` inside `D`
such that `ok` holds on the entire `StaticRectOn` hull of `D` over `U`. -/
theorem localPolicySolvableIffStaticRect
    {S : Type u} {I : Type v} {ObsI : I → Type w} {ActI : I → Type x}
    (obs : ∀ i : I, S → ObsI i)
    (ok : S → (∀ i : I, ActI i) → Prop)
    (okExt : ∀ s a b, (∀ i, a i = b i) → ok s a → ok s b)
    (U : S → Prop) :
    LocalPolicySolvable obs ok U ↔
      ∃ (D : S → (∀ i : I, ActI i) → Prop) (pi : ∀ i : I, ObsI i → ActI i),
        (∀ s, U s → D s (fun i => pi i (obs i s))) ∧
        (∀ s a, U s → StaticRectOn obs U D s a → ok s a) := by
  constructor
  · rintro ⟨pi, hOk⟩
    refine ⟨fun s a => ∀ i, a i = pi i (obs i s), pi, fun _ _ _ => rfl, ?_⟩
    intro s a hUs hRect
    refine okExt s (fun i => pi i (obs i s)) a ?_ (hOk s hUs)
    intro i
    obtain ⟨s', a', _, hD', hObsEq, hActEq⟩ := hRect i
    exact (congrArg (pi i) hObsEq.symm).trans ((hD' i).symm.trans hActEq)
  · rintro ⟨D, pi, hPiD, hClosed⟩
    exact ⟨pi, fun s hUs => hClosed s (fun i => pi i (obs i s)) hUs
      (fun i => ⟨s, fun j => pi j (obs j s), hUs, hPiD s hUs, rfl, rfl⟩)⟩

/-- Bridge from `ChoiceScope.CanShare`: on a single-agent (`PUnit`) constant-observation cell `U`,
`CanShare ok menu` yields a local policy inside `menu` whenever `U` is pointwise feasible. -/
theorem canShareImpliesLocalPolicy {S : Type u} {A : Type v}
    (ok : S → A → Prop) (menu : List A) (hNonempty : ∃ a, a ∈ menu)
    (hShare : CanShare ok menu) (U : S → Prop)
    (hFeas : ∀ s, U s → ∃ a ∈ menu, ok s a) :
    LocalPolicySolvable (I := PUnit) (ObsI := fun _ => PUnit) (ActI := fun _ => A)
      (fun _ _ => PUnit.unit) (fun s a => a PUnit.unit ∈ menu ∧ ok s (a PUnit.unit)) U := by
  obtain ⟨a, haMem, haGood⟩ := hShare hNonempty U hFeas
  exact ⟨fun _ _ => a, fun s hs => ⟨haMem, haGood s hs⟩⟩

/-! ## 2. Acyclic Tree / Elimination-Order Gluing (`acyclicOverlapGlues`) -/

/-- A finite parent-before-child rooted tree structure on `Fin n`: vertex `0` is the root and every
vertex `j` with `0 < j < n` has a unique parent `parent j < j`. -/
structure FiniteTreeOrder (n : Nat) where
  pos : 0 < n
  parent : (j : Nat) → 0 < j → j < n → Nat
  parentLt : ∀ j (hj0 : 0 < j) (hjn : j < n), parent j hj0 hjn < j

/-- Tree-restricted section on `OverlapSystem (Fin n) V`: `g` lies in every vertex domain and
satisfies `S.compat` along every parent→child tree edge. Constraints of `S` on all other pairs are
not checked, so this is weaker than `GlobalSection S`. -/
def TreeGlobalSection {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n) : Prop :=
  ∃ g : Fin n → V,
    (∀ i : Fin n, S.dom i (g i)) ∧
    (∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n),
      S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩
        (g ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩) (g ⟨j, hjn⟩))

/-- **Acyclic Overlap Gluing (`acyclicOverlapGlues`, Freuder 1982 tree-structured CSP):**
If an overlap system on `Fin n` admits a rooted parent-before-child tree ordering `T` with a
nonempty root domain and serial pairwise extension along every parent→child tree edge, then an
assignment compatible along the tree edges (`TreeGlobalSection`) exists constructively (zero
`Classical.choice`). Acyclicity is a property of `T`, not of `S`: `S` may carry further constraints
off the tree, and `GlobalSection S` can still fail (`treeSectionWithoutGlobalSection`). See
`acyclicOverlapGluesGlobal` for the version that concludes `GlobalSection S`. -/
theorem acyclicOverlapGlues {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n)
    (hRoot : ∃ x₀, S.dom ⟨0, T.pos⟩ x₀)
    (hSerial : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n) (x : V),
      S.dom ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, S.dom ⟨j, hjn⟩ y ∧
        S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩ x y) :
    TreeGlobalSection S T := by
  obtain ⟨x₀, hx₀⟩ := hRoot
  have build : ∀ k, 0 < k → k ≤ n →
      ∃ g : Fin n → V,
        (∀ i : Fin n, i.val < k → S.dom i (g i)) ∧
        (∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n), j < k →
          S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩
            (g ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩) (g ⟨j, hjn⟩)) := by
    intro k hk0 hkn
    induction k with
    | zero => exact False.elim (Nat.lt_irrefl 0 hk0)
    | succ m ih =>
      cases m with
      | zero =>
        refine ⟨fun _ => x₀, ?_, ?_⟩
        · intro i hi
          have hi0 : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
          have hFinEq : i = ⟨0, T.pos⟩ := Fin.ext hi0
          exact hFinEq ▸ hx₀
        · intro j hj0 _ hj1
          exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_of_lt hj0) hj1)
      | succ m' =>
        let kPrev := m' + 1
        have hkPrevPos : 0 < kPrev := Nat.succ_pos m'
        have hkPrevLtN : kPrev < n := Nat.lt_of_succ_le hkn
        obtain ⟨g, hDom, hEdge⟩ := ih hkPrevPos (Nat.le_of_lt hkPrevLtN)
        let p := T.parent kPrev hkPrevPos hkPrevLtN
        have hpLtPrev : p < kPrev := T.parentLt kPrev hkPrevPos hkPrevLtN
        have hpLtN : p < n := Nat.lt_trans hpLtPrev hkPrevLtN
        have hpDom : S.dom ⟨p, hpLtN⟩ (g ⟨p, hpLtN⟩) := hDom ⟨p, hpLtN⟩ hpLtPrev
        obtain ⟨y, hyDom, hyCompat⟩ := hSerial kPrev hkPrevPos hkPrevLtN (g ⟨p, hpLtN⟩) hpDom
        let g' : Fin n → V := fun i => if i.val = kPrev then y else g i
        have hg'Eq : ∀ (i : Fin n), i.val < kPrev → g' i = g i := by
          intro i hi
          exact if_neg (Nat.ne_of_lt hi)
        refine ⟨g', ?_, ?_⟩
        · intro i hi
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
          | inl hlt =>
            rw [hg'Eq i hlt]
            exact hDom i hlt
          | inr heq =>
            have hFinEq : i = ⟨kPrev, hkPrevLtN⟩ := Fin.ext heq
            subst hFinEq
            have : g' ⟨kPrev, hkPrevLtN⟩ = y := if_pos rfl
            rw [this]
            exact hyDom
        · intro j hj0 hjn hjLt
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjLt) with
          | inl hlt =>
            have hP := Nat.lt_trans (T.parentLt j hj0 hjn) hlt
            rw [hg'Eq ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ hP,
                hg'Eq ⟨j, hjn⟩ hlt]
            exact hEdge j hj0 hjn hlt
          | inr heq =>
            subst heq
            have hNew : g' ⟨kPrev, hkPrevLtN⟩ = y := if_pos rfl
            have hPar : g' ⟨p, hpLtN⟩ = g ⟨p, hpLtN⟩ := hg'Eq ⟨p, hpLtN⟩ hpLtPrev
            change S.compat ⟨p, hpLtN⟩ ⟨kPrev, hkPrevLtN⟩ (g' ⟨p, hpLtN⟩) (g' ⟨kPrev, hkPrevLtN⟩)
            rw [hPar, hNew]
            exact hyCompat
  obtain ⟨g, hDom, hEdge⟩ := build n T.pos (Nat.le_refl n)
  exact ⟨g, fun i => hDom i i.isLt, fun j hj0 hjn => hEdge j hj0 hjn hjn⟩

/-- `i` is the parent of `j` in the rooted tree order `T`. -/
def TreeEdge {n : Nat} (T : FiniteTreeOrder n) (i j : Fin n) : Prop :=
  ∃ hj0 : 0 < j.val, T.parent j.val hj0 j.isLt = i.val

/-- Being a tree edge is decided by comparing indices. -/
theorem treeEdgeOrNot {n : Nat} (T : FiniteTreeOrder n) (i j : Fin n) :
    TreeEdge T i j ∨ ¬ TreeEdge T i j :=
  match Nat.decLt 0 j.val with
  | isFalse h => .inr fun ⟨hj0, _⟩ => h hj0
  | isTrue hj0 =>
    match Nat.decEq (T.parent j.val hj0 j.isLt) i.val with
    | isTrue e => .inl ⟨hj0, e⟩
    | isFalse ne => .inr fun ⟨_, e⟩ => ne e

/-- The overlap system `S` constrains nothing beyond the tree edges of `T`: on the vertex domains,
each vertex is compatible with itself, each tree edge can be read in either direction, and distinct
vertices not joined by a tree edge are always compatible. -/
structure SupportedOnTree {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n) : Prop where
  self : ∀ i x, S.dom i x → S.compat i i x x
  symm : ∀ i j x y, TreeEdge T i j → S.dom i x → S.dom j y → S.compat i j x y → S.compat j i y x
  off : ∀ i j x y, i ≠ j → ¬ TreeEdge T i j → ¬ TreeEdge T j i →
    S.dom i x → S.dom j y → S.compat i j x y

/-- **Tree-Supported Overlap Gluing (`acyclicOverlapGluesGlobal`):**
If moreover `S` is supported on the tree `T`, the assignment built by `acyclicOverlapGlues`
satisfies every pairwise constraint of `S`, so `GlobalSection S` holds. -/
theorem acyclicOverlapGluesGlobal {n : Nat} {V : Type v}
    (S : OverlapSystem (Fin n) V) (T : FiniteTreeOrder n)
    (hSup : SupportedOnTree S T)
    (hRoot : ∃ x₀, S.dom ⟨0, T.pos⟩ x₀)
    (hSerial : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < n) (x : V),
      S.dom ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, S.dom ⟨j, hjn⟩ y ∧
        S.compat ⟨T.parent j hj0 hjn, Nat.lt_trans (T.parentLt j hj0 hjn) hjn⟩ ⟨j, hjn⟩ x y) :
    GlobalSection S := by
  obtain ⟨g, hDom, hEdge⟩ := acyclicOverlapGlues S T hRoot hSerial
  have hAlong : ∀ i j, TreeEdge T i j → S.compat i j (g i) (g j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ ⟨hj0, e⟩
    dsimp only at hj0 e
    subst e
    exact hEdge j hj0 hj
  refine ⟨g, hDom, fun i j => ?_⟩
  cases Nat.decEq i.val j.val with
  | isTrue e =>
    have hEq : i = j := Fin.ext e
    subst hEq
    exact hSup.self i (g i) (hDom i)
  | isFalse ne =>
    cases treeEdgeOrNot T i j with
    | inl hij => exact hAlong i j hij
    | inr hij =>
      cases treeEdgeOrNot T j i with
      | inl hji => exact hSup.symm j i (g j) (g i) hji (hDom j) (hDom i) (hAlong j i hji)
      | inr hji =>
        exact hSup.off i j (g i) (g j) (fun e => ne (congrArg Fin.val e)) hij hji (hDom i) (hDom j)

/-! ## 3. Deterministic Cycle Gluing & Holonomy Fixpoint (`cycleGluesIffHolonomyFixpoint`) -/

/-- Apply the first `k` deterministic transitions `step 0, …, step (k - 1)` starting at `x`. -/
def cycleIter {m : Nat} {V : Type v} (step : (k : Nat) → k < m + 1 → V → V) :
    (k : Nat) → k ≤ m + 1 → V → V
  | 0, _, x => x
  | k + 1, hk, x => step k hk (cycleIter step k (Nat.le_of_succ_le hk) x)

/-- Composed cycle holonomy `step m ∘ … ∘ step 0`. -/
def cycleHolonomy {m : Nat} {V : Type v} (step : (k : Nat) → k < m + 1 → V → V) (x : V) : V :=
  cycleIter step (m + 1) (Nat.le_refl _) x

/-- A global assignment on a cycle of `m + 1` vertices that lies in every vertex domain and obeys
every directed deterministic transition around the cycle (including the closing edge `m → 0`). -/
def CycleGlobalSection {m : Nat} {V : Type v}
    (dom : (k : Nat) → k < m + 1 → V → Prop)
    (step : (k : Nat) → k < m + 1 → V → V) : Prop :=
  ∃ g : (k : Nat) → k < m + 1 → V,
    (∀ k hk, dom k hk (g k hk)) ∧
    (∀ k (hk : k < m),
      g (k + 1) (Nat.succ_lt_succ hk) = step k (Nat.lt_succ_of_lt hk) (g k (Nat.lt_succ_of_lt hk))) ∧
    g 0 (Nat.zero_lt_succ m) = step m (Nat.lt_succ_self m) (g m (Nat.lt_succ_self m))

/-- **Cycle Gluing iff Holonomy Fixpoint (`cycleGluesIffHolonomyFixpoint`):**
On a finite cycle of `m + 1` deterministic transition constraints `step k` with vertex domains
`dom k`, a global compatible section exists **iff** the composed cycle holonomy has a fixed point
`x₀` whose intermediate iterates `cycleIter step k _ x₀` all stay inside `dom k`. -/
theorem cycleGluesIffHolonomyFixpoint {m : Nat} {V : Type v}
    (dom : (k : Nat) → k < m + 1 → V → Prop)
    (step : (k : Nat) → k < m + 1 → V → V) :
    CycleGlobalSection dom step ↔
      ∃ x₀ : V,
        (∀ k (hk : k < m + 1), dom k hk (cycleIter step k (Nat.le_of_lt hk) x₀)) ∧
        cycleHolonomy step x₀ = x₀ := by
  constructor
  · rintro ⟨g, hDom, hStep, hClose⟩
    have hTrack : ∀ k (hk : k < m + 1),
        cycleIter step k (Nat.le_of_lt hk) (g 0 (Nat.zero_lt_succ m)) = g k hk := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hjLtM : j < m := Nat.lt_of_succ_lt_succ hj
        have hPrev := ih (Nat.lt_succ_of_lt hjLtM)
        change step j (Nat.lt_succ_of_lt hjLtM)
          (cycleIter step j (Nat.le_of_lt (Nat.lt_succ_of_lt hjLtM))
            (g 0 (Nat.zero_lt_succ m))) = g (j + 1) hj
        rw [hPrev]
        exact (hStep j hjLtM).symm
    refine ⟨g 0 (Nat.zero_lt_succ m), ?_, ?_⟩
    · intro k hk
      rw [hTrack k hk]
      exact hDom k hk
    · change step m (Nat.lt_succ_self m)
        (cycleIter step m (Nat.le_of_lt (Nat.lt_succ_self m)) (g 0 (Nat.zero_lt_succ m))) =
        g 0 (Nat.zero_lt_succ m)
      rw [hTrack m (Nat.lt_succ_self m)]
      exact hClose.symm
  · rintro ⟨x₀, hStay, hFix⟩
    refine ⟨fun k hk => cycleIter step k (Nat.le_of_lt hk) x₀, hStay, fun _ _ => rfl, ?_⟩
    exact hFix.symm

/-- Fixed-point-free cycle holonomy immediately refutes global cycle gluing (mirroring
`HorizonAtlas.twistHolonomyRefutesGlobalSection`). -/
theorem cycleMovesRefutesGlobal {m : Nat} {V : Type v}
    (dom : (k : Nat) → k < m + 1 → V → Prop)
    (step : (k : Nat) → k < m + 1 → V → V)
    (hMoves : Moves Eq (cycleHolonomy step)) :
    ¬ CycleGlobalSection dom step := by
  intro hGlob
  obtain ⟨x₀, _, hFix⟩ := (cycleGluesIffHolonomyFixpoint dom step).mp hGlob
  exact hMoves x₀ hFix.symm

/-! ## 4. Three-Party XOR / Parity Cycle Obstruction & Möbius Adapter -/

/-- Pairwise-different constraint on the 3-cycle of `TriClaim` over `Bool` (`{0, 1}`). -/
def xorTriCompat : TriClaim → TriClaim → Bool → Bool → Prop
  | .v0, .v1, a, b => a ≠ b
  | .v1, .v0, a, b => a ≠ b
  | .v1, .v2, a, b => a ≠ b
  | .v2, .v1, a, b => a ≠ b
  | .v2, .v0, a, b => a ≠ b
  | .v0, .v2, a, b => a ≠ b
  | _, _, _, _ => True

/-- The 3-agent `{0, 1}` inequality-cycle overlap system. -/
def xorTriSystem : OverlapSystem TriClaim Bool where
  dom _ _ := True
  compat := xorTriCompat

/-- Exact parity-gauge embedding: any global solution of `xorTriSystem` yields a global section
of `HorizonAtlas.mobiusAtlas` by flipping the value at `v1`. -/
theorem xorTriGlobalImpliesMobius (h : GlobalSection xorTriSystem) :
    HorizonAtlas.GlobalSection mobiusAtlas := by
  obtain ⟨g, _, hCompat⟩ := h
  refine ⟨fun c => match c with | .v0 => g .v0 | .v1 => !(g .v1) | .v2 => g .v2, ?_⟩
  intro k
  cases k with
  | p0 =>
    change g .v0 = !(g .v1)
    have hne : g .v0 ≠ g .v1 := hCompat .v0 .v1
    cases h0 : g .v0 <;> cases h1 : g .v1 <;> rw [h0, h1] at hne
    · exact False.elim (hne rfl)
    · rfl
    · rfl
    · exact False.elim (hne rfl)
  | p1 =>
    change (!(g .v1)) = g .v2
    have hne : g .v1 ≠ g .v2 := hCompat .v1 .v2
    cases h1 : g .v1 <;> cases h2 : g .v2 <;> rw [h1, h2] at hne
    · exact False.elim (hne rfl)
    · rfl
    · rfl
    · exact False.elim (hne rfl)
  | p2 =>
    change g .v0 = !(g .v2)
    have hne : g .v2 ≠ g .v0 := hCompat .v2 .v0
    cases h2 : g .v2 <;> cases h0 : g .v0 <;> rw [h2, h0] at hne
    · exact False.elim (hne rfl)
    · rfl
    · rfl
    · exact False.elim (hne rfl)

/-- **Three-Party XOR Cycle Obstruction (`threePartyXorCycleObstruction`):**
On `xorTriSystem` (`a ≠ b`, `b ≠ c`, `c ≠ a` over `{0, 1}`):
1. `PairwiseCompat xorTriSystem` holds;
2. every 2-of-3 subset (omitting any single agent `skip`) admits a joint solution;
3. NO 3-party global solution exists (proved via `HorizonAtlas.mobiusTricycleLocallyValidNoGlobal`
   through the parity-gauge map `xorTriGlobalImpliesMobius`). -/
theorem threePartyXorCycleObstruction :
    PairwiseCompat xorTriSystem ∧
    (∀ skip : TriClaim, ∃ g : TriClaim → Bool,
      ∀ i j : TriClaim, i ≠ skip → j ≠ skip → xorTriCompat i j (g i) (g j)) ∧
    ¬ GlobalSection xorTriSystem := by
  refine ⟨?_, ?_, fun hG => mobiusTricycleLocallyValidNoGlobal.2.2.1 (xorTriGlobalImpliesMobius hG)⟩
  · intro i j
    cases i <;> cases j
    · exact ⟨⟨false, trivial⟩, ⟨false, trivial⟩, trivial⟩
    · exact ⟨⟨false, trivial⟩, ⟨true, trivial⟩, Bool.noConfusion⟩
    · exact ⟨⟨false, trivial⟩, ⟨true, trivial⟩, Bool.noConfusion⟩
    · exact ⟨⟨true, trivial⟩, ⟨false, trivial⟩, Bool.noConfusion⟩
    · exact ⟨⟨false, trivial⟩, ⟨false, trivial⟩, trivial⟩
    · exact ⟨⟨false, trivial⟩, ⟨true, trivial⟩, Bool.noConfusion⟩
    · exact ⟨⟨true, trivial⟩, ⟨false, trivial⟩, Bool.noConfusion⟩
    · exact ⟨⟨true, trivial⟩, ⟨false, trivial⟩, Bool.noConfusion⟩
    · exact ⟨⟨false, trivial⟩, ⟨false, trivial⟩, trivial⟩
  · intro skip
    cases skip with
    | v0 =>
      refine ⟨fun c => match c with | .v0 => false | .v1 => false | .v2 => true, ?_⟩
      intro i j hi hj
      cases i <;> cases j
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)
      · exact False.elim (hj rfl)
      · trivial
      · exact Bool.noConfusion
      · exact False.elim (hj rfl)
      · exact Bool.noConfusion
      · trivial
    | v1 =>
      refine ⟨fun c => match c with | .v0 => false | .v1 => false | .v2 => true, ?_⟩
      intro i j hi hj
      cases i <;> cases j
      · trivial
      · exact False.elim (hj rfl)
      · exact Bool.noConfusion
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)
      · exact Bool.noConfusion
      · exact False.elim (hj rfl)
      · trivial
    | v2 =>
      refine ⟨fun c => match c with | .v0 => false | .v1 => true | .v2 => false, ?_⟩
      intro i j hi hj
      cases i <;> cases j
      · trivial
      · exact Bool.noConfusion
      · exact False.elim (hj rfl)
      · exact Bool.noConfusion
      · trivial
      · exact False.elim (hj rfl)
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)
      · exact False.elim (hi rfl)

/-- Adapter lifting `HorizonAtlas.mobiusTricycleLocallyValidNoGlobal` directly into
`OverlapSystem` vocabulary via `atlasToOverlap`, `pairwiseCompatAtlasIff`, and
`globalSectionAtlasIff`. -/
theorem mobiusAtlasToOverlapObstruction :
    LocalTriviality mobiusAtlas ∧
    PairwiseCompat (atlasToOverlap mobiusAtlas) ∧
    ¬ GlobalSection (atlasToOverlap mobiusAtlas) ∧
    (∀ σ : (k : TriPatch) → LocalSection mobiusAtlas k,
      ¬ StaticXiang (patchForgetHorizon mobiusAtlas) (FlatSectionPred σ)) := by
  obtain ⟨hTriv, hPair, hNoGlob, hNoStatic⟩ := mobiusTricycleLocallyValidNoGlobal
  exact ⟨hTriv,
    (pairwiseCompatAtlasIff mobiusAtlas).mpr hPair,
    fun h => hNoGlob ((globalSectionAtlasIff mobiusAtlasLocal mobiusHome mobiusHomeCovers).mp h),
    hNoStatic⟩

/-! ## 5. Asymmetric-Visibility 4-Situation Witness (`MATHEMATICAL-DIRECTION.zh.md §10`) -/

/-- Four situations: `jia` (甲), `yi` (乙), `bing` (丙), `ding` (丁). -/
inductive AsymSit where
  | jia | yi | bing | ding

/-- Agent 1's 3-element action set `{0, 1, 2}`. -/
inductive AsymAct1 where
  | a0 | a1 | a2

/-- Allowed `(agent1, agent2)` action pairs (`Bool` encodes `0 = false`, `1 = true`):
- 甲 (`jia`):  `00` or `11`
- 乙 (`yi`):   `00` or `21`
- 丙 (`bing`): `10` or `01`
- 丁 (`ding`): `20` or `01`. -/
def asymOk : AsymSit → AsymAct1 → Bool → Prop
  | .jia,  .a0, false => True
  | .jia,  .a1, true  => True
  | .yi,   .a0, false => True
  | .yi,   .a2, true  => True
  | .bing, .a1, false => True
  | .bing, .a0, true  => True
  | .ding, .a2, false => True
  | .ding, .a0, true  => True
  | _, _, _ => False

/-- Per-situation allowed actions for agent 2 (existentially projecting out agent 1). -/
def asymAllowed2 (s : AsymSit) (a2 : Bool) : Prop :=
  ∃ act1 : AsymAct1, asymOk s act1 a2

private theorem pigeonholeBool3 {α : Type} (f : α → Bool) (x y z : α) :
    f x = f y ∨ f x = f z ∨ f y = f z := by
  cases f x <;> cases f y <;> cases f z
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)
  · exact .inl rfl
  · exact .inl rfl

private theorem asymAct1UniqueFalse {s₁ s₂ : AsymSit} {act₁ act₂ : AsymAct1}
    (h1 : asymOk s₁ act₁ false) (h2 : asymOk s₂ act₂ false) (heq : act₁ = act₂) :
    (s₁ = .bing → s₂ = .bing) ∧ (s₁ = .ding → s₂ = .ding) := by
  subst heq
  cases s₁ <;> cases s₂ <;> cases act₁
  all_goals first
    | exact False.elim h1
    | exact False.elim h2
    | exact ⟨fun _ => rfl, fun h => (by cases h)⟩
    | exact ⟨fun h => (by cases h), fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

private theorem asymAct1UniqueTrue {s₁ s₂ : AsymSit} {act₁ act₂ : AsymAct1}
    (h1 : asymOk s₁ act₁ true) (h2 : asymOk s₂ act₂ true) (heq : act₁ = act₂) :
    (s₁ = .jia → s₂ = .jia) ∧ (s₁ = .yi → s₂ = .yi) := by
  subst heq
  cases s₁ <;> cases s₂ <;> cases act₁
  all_goals first
    | exact False.elim h1
    | exact False.elim h2
    | exact ⟨fun _ => rfl, fun h => (by cases h)⟩
    | exact ⟨fun h => (by cases h), fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- **Asymmetric-Visibility Intersection Witness (`asymmetricVisibilityIntersectionWitness`):**
Mechanizes the 4-situation, 2-agent theorem from `docs/design/MATHEMATICAL-DIRECTION.zh.md §10`:
1. Joint visibility succeeds with **2** messages (`Bool`).
2. Hiding the message from agent 2 (fixed `a2 : Bool`) makes **2** messages impossible.
3. Hiding the message from agent 2 makes **3** messages (`AsymAct1`) achievable both with
   `a2 = false` (`0`) and with `a2 = true` (`1`).
4. Intersecting agent 2's per-situation allowed sets before grouping yields a false positive:
   both `false` and `true` appear allowed at every single situation, yet grouping `{jia, yi}`
   forces `a2 = false` while grouping `{bing, ding}` forces `a2 = true`, leaving an empty
   intersection across groups. -/
theorem asymmetricVisibilityIntersectionWitness :
    (∃ (msg : AsymSit → Bool) (f1 : Bool → AsymAct1) (f2 : Bool → Bool),
      ∀ s : AsymSit, asymOk s (f1 (msg s)) (f2 (msg s))) ∧
    (¬ ∃ (msg : AsymSit → Bool) (f1 : Bool → AsymAct1) (a2 : Bool),
      ∀ s : AsymSit, asymOk s (f1 (msg s)) a2) ∧
    (∃ (msg : AsymSit → AsymAct1) (f1 : AsymAct1 → AsymAct1),
      ∀ s : AsymSit, asymOk s (f1 (msg s)) false) ∧
    (∃ (msg : AsymSit → AsymAct1) (f1 : AsymAct1 → AsymAct1),
      ∀ s : AsymSit, asymOk s (f1 (msg s)) true) ∧
    (∀ a2 : Bool, ∀ s : AsymSit, asymAllowed2 s a2) ∧
    (¬ ∃ a2 : Bool,
      (∃ act1 : AsymAct1, asymOk .jia act1 a2 ∧ asymOk .yi act1 a2) ∧
      (∃ act1 : AsymAct1, asymOk .bing act1 a2 ∧ asymOk .ding act1 a2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Joint visibility: 2 messages ({jia,yi} ↦ 00, {bing,ding} ↦ 01)
    refine ⟨fun s => match s with | .jia => false | .yi => false | .bing => true | .ding => true,
      fun _ => .a0, id, ?_⟩
    intro s; cases s <;> trivial
  · -- 2. Blind agent 2: 2 messages impossible by 3-to-2 pigeonhole
    rintro ⟨msg, f1, a2, hOk⟩
    cases a2 with
    | false =>
      rcases pigeonholeBool3 msg .jia .bing .ding with hJB | hJD | hBD
      · exact nomatch (asymAct1UniqueFalse (hOk .bing) (hOk .jia) (congrArg f1 hJB.symm)).1 rfl
      · exact nomatch (asymAct1UniqueFalse (hOk .ding) (hOk .jia) (congrArg f1 hJD.symm)).2 rfl
      · exact nomatch (asymAct1UniqueFalse (hOk .bing) (hOk .ding) (congrArg f1 hBD)).1 rfl
    | true =>
      rcases pigeonholeBool3 msg .jia .yi .bing with hJY | hJB | hYB
      · exact nomatch (asymAct1UniqueTrue (hOk .jia) (hOk .yi) (congrArg f1 hJY)).1 rfl
      · exact nomatch (asymAct1UniqueTrue (hOk .jia) (hOk .bing) (congrArg f1 hJB)).1 rfl
      · exact nomatch (asymAct1UniqueTrue (hOk .yi) (hOk .bing) (congrArg f1 hYB)).2 rfl
  · -- 3a. Blind agent 2, 3 messages with a2 = false (0)
    refine ⟨fun s => match s with | .jia => .a0 | .yi => .a0 | .bing => .a1 | .ding => .a2,
      id, ?_⟩
    intro s; cases s <;> trivial
  · -- 3b. Blind agent 2, 3 messages with a2 = true (1)
    refine ⟨fun s => match s with | .jia => .a1 | .yi => .a2 | .bing => .a0 | .ding => .a0,
      id, ?_⟩
    intro s; cases s <;> trivial
  · -- 4a. False positive: both false and true are allowed individually at every situation
    intro a2 s
    cases a2 <;> cases s
    · exact ⟨.a0, trivial⟩
    · exact ⟨.a0, trivial⟩
    · exact ⟨.a1, trivial⟩
    · exact ⟨.a2, trivial⟩
    · exact ⟨.a1, trivial⟩
    · exact ⟨.a2, trivial⟩
    · exact ⟨.a0, trivial⟩
    · exact ⟨.a0, trivial⟩
  · -- 4b. True order: group {jia, yi} forces a2 = false; group {bing, ding} forces a2 = true
    rintro ⟨a2, ⟨act1, hJ, hY⟩, ⟨act2, hB, hD⟩⟩
    cases a2 <;> cases act1 <;> cases act2 <;> first | exact hJ | exact hY | exact hB | exact hD

/-! ## 6. One Added Bit for Finite Response Tables (`oneBitRepairsTableIff`)

These results are about a finite response table `(states, menu, ok)`, not about `OverlapSystem`. -/

/-- On a Boolean-valued map `bit : S → Bool`, an obstruction is split iff it contains both a
`false` row and a `true` row. -/
theorem obstructionSplitBoolIff {S : Type u} {A : Type v}
    {states : List S} {menu : List A} {ok : S → A → Prop}
    (b : Obstruction states menu ok) (bit : S → Bool) :
    b.Split bit ↔
      (∃ s, s ∈ b.rows ∧ bit s = false) ∧ (∃ t, t ∈ b.rows ∧ bit t = true) := by
  constructor
  · rintro ⟨s, ms, t, mt, hne⟩
    cases hs : bit s <;> cases ht : bit t
    · exact False.elim (hne (hs.trans ht.symm))
    · exact ⟨⟨s, ms, hs⟩, ⟨t, mt, ht⟩⟩
    · exact ⟨⟨t, mt, ht⟩, ⟨s, ms, hs⟩⟩
    · exact False.elim (hne (hs.trans ht.symm))
  · rintro ⟨⟨s, ms, hs⟩, ⟨t, mt, ht⟩⟩
    refine ⟨s, ms, t, mt, fun heq => ?_⟩
    exact Bool.noConfusion (hs.symm.trans (heq.trans ht))

/-- **1-Bit Signal and Non-Blocking Response Rules (`oneBitRepairsTableIff`):**
Given a finite response table `(states, menu, ok)` with base observation `see : S → E`,
adding a single shared 1-bit signal `bit : S → Bool` admits a correct non-blocking response rule
`f : E × Bool → Option A` **iff** `bit` takes both values (`false` and `true`) on every irreducible
obstruction left unsplit by `see`. Connects `FiniteResponse.repairIff` and
`FiniteResponse.supplementIff`. No `OverlapSystem` occurs: the statement does not say when a bit
restores a `GlobalSection`. -/
theorem oneBitRepairsTableIff {S : Type u} {A : Type v} {E : Type w}
    (states : List S) (menu : List A) (ok : S → A → Prop)
    (see : S → E) (bit : S → Bool)
    [DecidableEq E] [∀ s a, Decidable (ok s a)] :
    (∃ f : E × Bool → Option A,
      ∀ z, CorrectAt states menu ok (fun s => (see s, bit s)) z (f z)) ↔
      ∀ b : Obstruction states menu ok, Obstruction.Irreducible b → ¬ b.Split see →
        (∃ s, s ∈ b.rows ∧ bit s = false) ∧ (∃ t, t ∈ b.rows ∧ bit t = true) := by
  constructor
  · intro hRep b hIrr hHid
    have hSplit := (supplementIff (states := states) (menu := menu)
      (ok := ok) (see := see) (msg := bit)).mp
      ((repairIff states menu ok (fun s => (see s, bit s))).mp hRep) b hIrr hHid
    exact (obstructionSplitBoolIff b bit).mp hSplit
  · intro hBoth
    apply (repairIff states menu ok (fun s => (see s, bit s))).mpr
    exact (supplementIff (states := states) (menu := menu)
      (ok := ok) (see := see) (msg := bit)).mpr
      (fun b hIrr hHid => (obstructionSplitBoolIff b bit).mpr (hBoth b hIrr hHid))

/-- When a table is blocked under `see` (`¬ SplitsAll states menu ok see`), any 1-bit signal that
restores a non-blocking response rule must be strictly non-constant on `states` (the bit genuinely
carries distinguishing information; 0 bits do not suffice). -/
theorem restoringBitMustBeNonconstant {S : Type u} {A : Type v} {E : Type w}
    (states : List S) (menu : List A) (ok : S → A → Prop)
    (see : S → E) (bit : S → Bool)
    [DecidableEq E] [∀ s a, Decidable (ok s a)]
    (hBlocked : ¬ SplitsAll states menu ok see)
    (hRestored : ∃ f : E × Bool → Option A,
      ∀ z, CorrectAt states menu ok (fun s => (see s, bit s)) z (f z)) :
    (∃ s, s ∈ states ∧ bit s = false) ∧ (∃ t, t ∈ states ∧ bit t = true) := by
  -- Constructively extract an unsplit irreducible obstruction from a `solve` blockage.
  cases hSol : Dao.Core.Kernel.FiniteResponse.solve states menu ok see with
  | rule f hCorr =>
    exact False.elim (hBlocked ((repairIff states menu ok see).mp ⟨f, hCorr⟩))
  | blocked z b _ hSame =>
    let ⟨c, hSub, hIrr⟩ := Obstruction.shrink b
    have hHid : ¬ c.Split see :=
      c.notSplit (z := z) (fun s ms => hSame s (hSub s ms))
    obtain ⟨⟨s, ms, hs⟩, ⟨t, mt, ht⟩⟩ :=
      (oneBitRepairsTableIff states menu ok see bit).mp hRestored c hIrr hHid
    exact ⟨⟨s, c.listed s ms, hs⟩, ⟨t, c.listed t mt, ht⟩⟩

/-- **Binary 1-Bit Restoration (`binaryBitRestoresIff`):**
Direct bridge connecting `FiniteReading.extraIff` and `FiniteResponse.yesNoIff`: for a binary
decision `q : S → Bool` over `states`, a shared 1-bit signal `bit : S → Bool` restores a total
rule `d : E × Bool → Bool` iff it separates every same-reading conflict, iff `(see, bit)` splits
all obstructions of the `[false, true]` response table. -/
theorem binaryBitRestoresIff {S : Type u} {E : Type w} [DecidableEq E]
    (states : List S) (see : S → E) (q : S → Bool) (bit : S → Bool) :
    (∃ d : E × Bool → Bool, ∀ s : Row states, d (see s, bit s) = q s) ↔
      SplitsAll states [false, true] (fun s a => q s = a) (fun s => (see s, bit s)) := by
  constructor
  · intro hDec
    have hSep := (extraIff states see q bit).mp hDec
    apply (yesNoIff states q (fun s => (see s, bit s))).mpr
    intro s ms t mt hEq
    cases hqs : q s <;> cases hqt : q t
    · rfl
    · exact False.elim (hSep ⟨t, mt⟩ ⟨s, ms⟩ (congrArg Prod.fst hEq).symm hqt
        (by rw [hqs]; exact Bool.noConfusion) (congrArg Prod.snd hEq).symm)
    · exact False.elim (hSep ⟨s, ms⟩ ⟨t, mt⟩ (congrArg Prod.fst hEq) hqs
        (by rw [hqt]; exact Bool.noConfusion) (congrArg Prod.snd hEq))
    · rfl
  · intro hSplit
    have hDet := (yesNoIff states q (fun s => (see s, bit s))).mp hSplit
    apply (extraIff states see q bit).mpr
    intro a b hSee hqa hqb hBit
    have hEqQ := hDet a.val a.property b.val b.property (Prod.ext hSee hBit)
    exact hqb (hEqQ.symm.trans hqa)

/-- Diagonal acceptability relation for `k3NoSingleBitRepair`: state `s` accepts only action `s`. -/
def k3Ok : TriClaim → TriClaim → Prop
  | .v0, .v0 => True
  | .v1, .v1 => True
  | .v2, .v2 => True
  | _, _ => False

def k3OkDec : ∀ s a : TriClaim, Decidable (k3Ok s a)
  | .v0, .v0 => isTrue trivial
  | .v1, .v1 => isTrue trivial
  | .v2, .v2 => isTrue trivial
  | .v0, .v1 => isFalse (fun h => h)
  | .v0, .v2 => isFalse (fun h => h)
  | .v1, .v0 => isFalse (fun h => h)
  | .v1, .v2 => isFalse (fun h => h)
  | .v2, .v0 => isFalse (fun h => h)
  | .v2, .v1 => isFalse (fun h => h)

/-- **K₃ Witness Where NO Single Bit Suffices (`k3NoSingleBitRepair`):**
Three states `{v0, v1, v2}` under a blind reading (`see _ = ()`), three actions `{v0, v1, v2}`,
where state `s` accepts only action `s`. Every pair forms an irreducible 2-row obstruction, so by
pigeonhole on `Bool` no single shared bit `bit : TriClaim → Bool` restores a non-blocking response
rule. `K₃` is the conflict graph of this table; it is not the XOR triangle `xorTriSystem`. -/
theorem k3NoSingleBitRepair :
    ¬ ∃ (bit : TriClaim → Bool) (f : Unit × Bool → Option TriClaim),
      ∀ z, CorrectAt [.v0, .v1, .v2] [.v0, .v1, .v2] k3Ok
        (fun s => ((), bit s)) z (f z) := by
  letI : ∀ s a : TriClaim, Decidable (k3Ok s a) := k3OkDec
  rintro ⟨bit, f, hCorr⟩
  have hSplit := (repairIff [.v0, .v1, .v2] [.v0, .v1, .v2] k3Ok
    (fun s => ((), bit s))).mp ⟨f, hCorr⟩
  have mkPairSplit : ∀ x y : TriClaim, x ≠ y → bit x ≠ bit y := by
    intro x y hne
    let b : Obstruction [.v0, .v1, .v2] [.v0, .v1, .v2] k3Ok :=
      { rows := [x, y]
        listed := fun _ hs => by
          cases hs with
          | head => cases x <;> first | exact .head _ | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _))
          | tail _ ht =>
            cases ht with
            | head => cases y <;> first | exact .head _ | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _))
            | tail _ hm => cases hm
        bound := Nat.le_succ 2
        rejects := fun a _ => by
          cases x <;> cases y <;> cases a
          all_goals first
            | exact False.elim (hne rfl)
            | exact ⟨_, .head _, fun h => h⟩
            | exact ⟨_, .tail _ (.head _), fun h => h⟩
        occupied := ⟨.v0, .head _⟩ }
    obtain ⟨s, ms, t, mt, hApart⟩ := hSplit b
    intro hSame
    have hBitConst : ∀ u, u ∈ b.rows → ((), bit u) = ((), bit x) := by
      intro u mu
      cases mu with
      | head => rfl
      | tail _ mt' =>
        cases mt' with
        | head => exact Prod.ext rfl hSame.symm
        | tail _ hm => cases hm
    exact hApart ((hBitConst s ms).trans (hBitConst t mt).symm)
  have h01 := mkPairSplit .v0 .v1 (fun h => nomatch h)
  have h12 := mkPairSplit .v1 .v2 (fun h => nomatch h)
  have h20 := mkPairSplit .v2 .v0 (fun h => nomatch h)
  cases b0 : bit .v0 <;> cases b1 : bit .v1 <;> cases b2 : bit .v2 <;>
    rw [b0] at h01 h20 <;> rw [b1] at h01 h12 <;> rw [b2] at h12 h20
  all_goals first | exact h01 rfl | exact h12 rfl | exact h20 rfl

/-- **No Bit Repairs the XOR Triangle (`noBitRepairsXor`):**
Let every agent of `xorTriSystem` also read a shared bit `b` and choose `g b i`. No such family
solves the XOR constraints at any bit value, because the constraints do not depend on `b` and
`xorTriSystem` has no global section. -/
theorem noBitRepairsXor :
    ¬ ∃ (g : Bool → TriClaim → Bool) (b : Bool), ∀ i j, xorTriCompat i j (g b i) (g b j) :=
  fun ⟨g, b, h⟩ => threePartyXorCycleObstruction.2.2 ⟨g b, fun _ => trivial, h⟩

/-! ## 7. Countermodels for the Tree and Cycle Theorems -/

/-- Case split on `Fin 3`. -/
theorem finThreeCases {P : Fin 3 → Prop}
    (h0 : P ⟨0, Nat.zero_lt_succ 2⟩)
    (h1 : P ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)
    (h2 : P ⟨2, Nat.lt_succ_self 2⟩) : ∀ i, P i := by
  rintro ⟨i, hi⟩
  cases i with
  | zero => exact h0
  | succ k =>
    cases k with
    | zero => exact h1
    | succ k' =>
      cases k' with
      | zero => exact h2
      | succ k'' => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k'') hi)

/-- The 3-node path tree `0 → 1 → 2` on `Fin 3`. -/
def pathTree3 : FiniteTreeOrder 3 where
  pos := Nat.zero_lt_succ 2
  parent j _ _ := j - 1
  parentLt j hj0 _ := by
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl 0 hj0)
    | succ k => exact Nat.lt_succ_self k

/-- `xorTriSystem` indexed by `Fin 3`. -/
def xorFin3 : OverlapSystem (Fin 3) Bool where
  dom _ _ := True
  compat i j a b :=
    match i.val, j.val with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 2, 0 | 0, 2 => a ≠ b
    | _, _ => True

/-- **Tree section without global section (`treeSectionWithoutGlobalSection`):**
On `xorFin3` with tree order `pathTree3`, every hypothesis of `acyclicOverlapGlues` holds (root
nonempty, every edge serially extendable) and so does its conclusion `TreeGlobalSection`, yet the
constraint between `2` and `0`, which is off the tree, rules out `GlobalSection`.
No premise of `acyclicOverlapGlues` is dropped here: what is refuted is the stronger conclusion
`GlobalSection`. For the premise that restores it, see `xorFin3DropsOnlyOff`. -/
theorem treeSectionWithoutGlobalSection :
    (∃ x₀, xorFin3.dom ⟨0, pathTree3.pos⟩ x₀) ∧
    (∀ (j : Nat) (hj0 : 0 < j) (hjn : j < 3) (x : Bool),
      xorFin3.dom ⟨pathTree3.parent j hj0 hjn, Nat.lt_trans (pathTree3.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, xorFin3.dom ⟨j, hjn⟩ y ∧
        xorFin3.compat ⟨pathTree3.parent j hj0 hjn, Nat.lt_trans (pathTree3.parentLt j hj0 hjn) hjn⟩
          ⟨j, hjn⟩ x y) ∧
    TreeGlobalSection xorFin3 pathTree3 ∧
    ¬ GlobalSection xorFin3 := by
  have hRoot : ∃ x₀, xorFin3.dom ⟨0, pathTree3.pos⟩ x₀ := ⟨false, trivial⟩
  have hSer : ∀ (j : Nat) (hj0 : 0 < j) (hjn : j < 3) (x : Bool),
      xorFin3.dom ⟨pathTree3.parent j hj0 hjn, Nat.lt_trans (pathTree3.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, xorFin3.dom ⟨j, hjn⟩ y ∧
        xorFin3.compat ⟨pathTree3.parent j hj0 hjn, Nat.lt_trans (pathTree3.parentLt j hj0 hjn) hjn⟩
          ⟨j, hjn⟩ x y := by
    intro j hj0 hjn x _
    cases j with
    | zero => exact False.elim (Nat.lt_irrefl 0 hj0)
    | succ k =>
      cases k with
      | zero =>
        cases x
        · exact ⟨true, trivial, Bool.noConfusion⟩
        · exact ⟨false, trivial, Bool.noConfusion⟩
      | succ k' =>
        cases k' with
        | zero =>
          cases x
          · exact ⟨true, trivial, Bool.noConfusion⟩
          · exact ⟨false, trivial, Bool.noConfusion⟩
        | succ k'' =>
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 3 k'') hjn)
  refine ⟨hRoot, hSer, acyclicOverlapGlues xorFin3 pathTree3 hRoot hSer, ?_⟩
  rintro ⟨g, _, hCompat⟩
  let i0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  let i1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
  let i2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩
  have h01 : g i0 ≠ g i1 := hCompat i0 i1
  have h12 : g i1 ≠ g i2 := hCompat i1 i2
  have h20 : g i2 ≠ g i0 := hCompat i2 i0
  cases b0 : g i0 <;> cases b1 : g i1 <;> cases b2 : g i2 <;>
    rw [b0] at h01 h20 <;> rw [b1] at h01 h12 <;> rw [b2] at h12 h20
  all_goals first | exact h01 rfl | exact h12 rfl | exact h20 rfl

/-- **Dropping only off-tree triviality (`xorFin3DropsOnlyOff`):**
On `xorFin3` with `pathTree3`, every hypothesis of `acyclicOverlapGluesGlobal` holds (root
nonempty, serial extension, and the `self` and `symm` clauses of `SupportedOnTree`) except the
`off` clause, and `GlobalSection` fails. -/
theorem xorFin3DropsOnlyOff :
    (∃ x₀, xorFin3.dom ⟨0, pathTree3.pos⟩ x₀) ∧
    (∀ (j : Nat) (hj0 : 0 < j) (hjn : j < 3) (x : Bool),
      xorFin3.dom ⟨pathTree3.parent j hj0 hjn, Nat.lt_trans (pathTree3.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, xorFin3.dom ⟨j, hjn⟩ y ∧
        xorFin3.compat ⟨pathTree3.parent j hj0 hjn, Nat.lt_trans (pathTree3.parentLt j hj0 hjn) hjn⟩
          ⟨j, hjn⟩ x y) ∧
    (∀ i x, xorFin3.dom i x → xorFin3.compat i i x x) ∧
    (∀ i j x y, TreeEdge pathTree3 i j → xorFin3.dom i x → xorFin3.dom j y →
      xorFin3.compat i j x y → xorFin3.compat j i y x) ∧
    (¬ ∀ i j x y, i ≠ j → ¬ TreeEdge pathTree3 i j → ¬ TreeEdge pathTree3 j i →
      xorFin3.dom i x → xorFin3.dom j y → xorFin3.compat i j x y) ∧
    ¬ GlobalSection xorFin3 := by
  refine ⟨treeSectionWithoutGlobalSection.1, treeSectionWithoutGlobalSection.2.1, ?_, ?_, ?_,
    treeSectionWithoutGlobalSection.2.2.2⟩
  · exact finThreeCases (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
  · intro i j x y _ _ _
    exact finThreeCases (P := fun i => ∀ j, xorFin3.compat i j x y → xorFin3.compat j i y x)
      (finThreeCases (fun _ => trivial) (fun h e => h e.symm) (fun h e => h e.symm))
      (finThreeCases (fun h e => h e.symm) (fun _ => trivial) (fun h e => h e.symm))
      (finThreeCases (fun h e => h e.symm) (fun h e => h e.symm) (fun _ => trivial)) i j
  · intro hOff
    have h20 : true ≠ true :=
      hOff ⟨2, Nat.lt_succ_self 2⟩ ⟨0, Nat.zero_lt_succ 2⟩ true true
        (fun e => Nat.noConfusion (congrArg Fin.val e))
        (fun ⟨hj0, _⟩ => Nat.lt_irrefl 0 hj0)
        (fun ⟨_, e⟩ => Nat.noConfusion e)
        trivial trivial
    exact h20 rfl

/-- **Dropping parent-before-child (`droppingParentLtBreaksTreeConclusion`):**
`FiniteTreeOrder` carries `parentLt`, so this witness uses a bare parent map on `Fin 3`, with the
parent cycle `1 → 2 → 1`. The root domain is nonempty and every parent→child edge extends serially,
but one edge asks for equality and the other for inequality, so no assignment is compatible along
all parent→child edges. -/
theorem droppingParentLtBreaksTreeConclusion :
    let S : OverlapSystem (Fin 3) Bool :=
      { dom := fun _ _ => True
        compat := fun i j a b =>
          match i.val, j.val with
          | 2, 1 => a = b
          | 1, 2 => a ≠ b
          | _, _ => True }
    let parent : Fin 3 → Fin 3 := fun j =>
      match j.val with
      | 1 => ⟨2, Nat.lt_succ_self 2⟩
      | 2 => ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
      | _ => ⟨0, Nat.zero_lt_succ 2⟩
    (∃ x₀, S.dom ⟨0, Nat.zero_lt_succ 2⟩ x₀) ∧
    (∀ j : Fin 3, 0 < j.val → ∀ x, S.dom (parent j) x →
      ∃ y, S.dom j y ∧ S.compat (parent j) j x y) ∧
    ¬ ∃ g : Fin 3 → Bool, (∀ i, S.dom i (g i)) ∧
      ∀ j : Fin 3, 0 < j.val → S.compat (parent j) j (g (parent j)) (g j) := by
  refine ⟨⟨true, trivial⟩, ?_, ?_⟩
  · refine finThreeCases ?_ ?_ ?_
    · exact fun hj0 => False.elim (Nat.lt_irrefl 0 hj0)
    · exact fun _ x _ => ⟨x, trivial, rfl⟩
    · intro _ x _
      cases x
      · exact ⟨true, trivial, Bool.noConfusion⟩
      · exact ⟨false, trivial, Bool.noConfusion⟩
  · rintro ⟨g, _, hEdge⟩
    have h21 : g ⟨2, Nat.lt_succ_self 2⟩ = g ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ :=
      hEdge ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ (Nat.zero_lt_succ 0)
    have h12 : g ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ ≠ g ⟨2, Nat.lt_succ_self 2⟩ :=
      hEdge ⟨2, Nat.lt_succ_self 2⟩ (Nat.zero_lt_succ 1)
    exact h12 h21.symm

/-- The 2-node tree `0 → 1` on `Fin 2`. -/
def pathTree2 : FiniteTreeOrder 2 where
  pos := Nat.zero_lt_succ 1
  parent _ _ _ := 0
  parentLt _ hj0 _ := hj0

/-- Two-node equality constraint whose vertex domains are disjoint (`dom 0 = {true}`,
`dom 1 = {false}`). -/
def nonSerialTree2 : OverlapSystem (Fin 2) Bool where
  dom i b := match i.val with | 0 => b = true | _ => b = false
  compat _ _ a b := a = b

/-- **Dropping serial extension (`droppingSerialExtBreaksGluing`):**
Every vertex domain of `nonSerialTree2` is nonempty and `pathTree2` is acyclic, yet dropping serial
pairwise extension makes `TreeGlobalSection` impossible. -/
theorem droppingSerialExtBreaksGluing :
    (∀ i : Fin 2, ∃ x, nonSerialTree2.dom i x) ∧
    ¬ TreeGlobalSection nonSerialTree2 pathTree2 := by
  refine ⟨?_, ?_⟩
  · intro i
    cases i with
    | mk v hv =>
      cases v with
      | zero => exact ⟨true, rfl⟩
      | succ k => exact ⟨false, rfl⟩
  · rintro ⟨g, hDom, hEdge⟩
    have h0 : g ⟨0, Nat.zero_lt_succ 1⟩ = true := hDom ⟨0, Nat.zero_lt_succ 1⟩
    have h1 : g ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = false :=
      hDom ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
    have hEq : g ⟨0, Nat.zero_lt_succ 1⟩ = g ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ :=
      hEdge 1 (Nat.zero_lt_succ 0) (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
    exact Bool.noConfusion (h0.symm.trans (hEq.trans h1))

/-- Two-node system with no pairwise constraint whose root domain alone is empty. -/
def emptyRootTree2 : OverlapSystem (Fin 2) Bool where
  dom i _ := match i.val with | 0 => False | _ => True
  compat _ _ _ _ := True

/-- **Dropping root nonemptiness (`droppingRootNonemptyBreaksGluing`):**
On `emptyRootTree2` with `pathTree2`, serial extension holds (vacuously, since the only parent is
the empty root), yet `TreeGlobalSection` is impossible. -/
theorem droppingRootNonemptyBreaksGluing :
    (∀ (j : Nat) (hj0 : 0 < j) (hjn : j < 2) (x : Bool),
      emptyRootTree2.dom
        ⟨pathTree2.parent j hj0 hjn, Nat.lt_trans (pathTree2.parentLt j hj0 hjn) hjn⟩ x →
      ∃ y, emptyRootTree2.dom ⟨j, hjn⟩ y ∧
        emptyRootTree2.compat
          ⟨pathTree2.parent j hj0 hjn, Nat.lt_trans (pathTree2.parentLt j hj0 hjn) hjn⟩
          ⟨j, hjn⟩ x y) ∧
    ¬ TreeGlobalSection emptyRootTree2 pathTree2 :=
  ⟨fun _ _ _ _ hx => False.elim hx, fun ⟨_, hDom, _⟩ => hDom ⟨0, Nat.zero_lt_succ 1⟩⟩

/-- **Dropping domain-staying (`holonomyFixpointWithoutDomainStayInsufficient`):**
On a 2-cycle (`m = 1`) over `Bool` with transition `Bool.not` and domain `fun _ _ x => x = false`,
the composed holonomy `not ∘ not` fixes `false` inside `dom 0`, yet the intermediate iterate
`not false = true` exits `dom 1`, so NO global cycle section exists. -/
theorem holonomyFixpointWithoutDomainStayInsufficient :
    let dom : (k : Nat) → k < 2 → Bool → Prop := fun _ _ x => x = false
    let step : (k : Nat) → k < 2 → Bool → Bool := fun _ _ => Bool.not
    dom 0 (Nat.zero_lt_succ 1) false ∧
    cycleHolonomy (m := 1) step false = false ∧
    ¬ dom 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
      (cycleIter (m := 1) step 1 (Nat.le_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) false) ∧
    ¬ CycleGlobalSection (m := 1) dom step := by
  refine ⟨rfl, rfl, Bool.noConfusion, ?_⟩
  rintro ⟨g, hDom, hStep, _⟩
  have h0 : g 0 (Nat.zero_lt_succ 1) = false := hDom 0 (Nat.zero_lt_succ 1)
  have h1 : g 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) = false :=
    hDom 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0))
  have hSt : g 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) = !(g 0 (Nat.zero_lt_succ 1)) :=
    hStep 0 (Nat.zero_lt_succ 0)
  rw [h0] at hSt
  exact Bool.noConfusion (h1.symm.trans hSt)

end Dao.Core.Structure.GluingObstruction
