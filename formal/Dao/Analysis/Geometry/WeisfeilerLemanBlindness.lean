import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Weisfeiler-Leman Color Refinement Blindness and Higher-Order Tuple Escape

**Main theorem.** `wlRegularGraphUniform`: on any `d`-regular finite simple graph `G`, the
round-`k` 1-WL color `wlColor G k v` of every vertex `v` equals the canonical tree color
`regularWLColor d k`, independent of both `G` and `v`; consequently any two `d`-regular graphs
on `Fin n` share identical 1-WL color profiles (`wlRegularGraphsIdenticalProfile`) and identical
cumulative refinement histories (`wlRegularGraphsIdenticalHistory`) at every round `k`.

**Main theorem.** `c6VsTwoTrianglesWlPrefixSplit`: on the 6-vertex 2-regular witness pair
`c6Graph` (6-cycle, triangle-free, connected) and `twoTrianglesGraph` (two disjoint triangles,
contains a triangle, disconnected), 1-WL refinement produces identical profiles and cumulative
histories at every finite round horizon `T`, inducing a `FiniteLog.PrefixSplit` for both
triangle-freeness (`hasTriangle` negated) and connectivity (`IsConnected`), silencing every
`FiniteLog.SoundAlarm`, and refuting `FiniteLog.ExactPrefixCert` for every 1-WL-factored readout
(`wlFactoredReadoutBlinded`).

**Main theorem.** `triangleLiftBreaksWlSplit`: augmenting `wlProfile` with the direct 3-vertex
triangle-existence Boolean `decide (hasTriangle G)` (`wlTriangleLift`, a single 3-tuple subgraph
check rather than full iterative 2-FWL / 3-WL refinement) strictly separates `c6Graph` from
`twoTrianglesGraph`, yields an `ExactPrefixCert` for triangle-freeness over all `SimpleGraphFin n`
for every `n : Nat` directly from that added coordinate, and yields an `ExactPrefixCert` for
`IsConnected` on the restricted admitted pair `RegularPair6`. Conversely,
`c12VsTwoC6TriangleLiftSplit` shows that on 12 vertices (`c12Graph` versus `twoC6Graph`),
`wlTriangleLift` still leaves `IsConnected` unseparated at every round horizon `T`.

## Original Question

Which global graph properties remain invisible to iterative local neighborhood aggregation (1-WL
color refinement) at every finite round horizon `T`, and which higher-order local lift breaks that
blindness?

## Source -> Transformation -> Cost Ledger

- **Source (explicit premises)**: A finite simple undirected graph `SimpleGraphFin n` represented
  by a symmetric, irreflexive Boolean adjacency matrix, observed only through round-indexed 1-WL
  color refinement (`wlColorAt`, `wlColor`, `wlProfile`, `wlHistoryPrefix`) where each step pairs
  a vertex's current color with the exact order-independent multiset of its neighbors' colors.
- **Transformation (mechanism)**: On any graph, `wlColor` is isomorphism-invariant
  (`wlColor_iso`, `wlProfile_iso`) and already distinguishes vertices of distinct degrees at round
  `1` (`wlColor_distinguishes_distinct_degrees`). On any `d`-regular graph, however, uniform
  neighborhood cardinality forces every vertex to aggregate `d` identical copies of the previous
  round's unique color (`wlRegularGraphUniform`), collapsing the entire local message-passing tree
  to a function of `(d, k)` alone. Via `Dao.Core.Kernel.FiniteLog` and
  `Dao.Core.Kernel.Observation`, any two `d`-regular graphs that split a global property generate
  a `PrefixSplit` and `FiberSplit` at every horizon `T`.
- **Cost and baseline contrast**: Breaking the 6-vertex 2-regular split between `c6Graph` and
  `twoTrianglesGraph` cannot be achieved by running more rounds `T` of 1-WL; it pays the
  combinatorial cost of moving from 1-vertex neighborhood multisets to 3-vertex tuple relations
  (`triangleIndicator`, `wlTriangleLift`). Even that lift only separates properties witnessed by
  triangles: on `Fin 12`, `c12Graph` and `twoC6Graph` are both 2-regular and triangle-free yet
  differ on `IsConnected`, showing that local 3-tuple witnesses do not globally certify
  connectivity without further structural restriction or higher-diameter/global observation.

## Honest Scope

- **Assumes.** Finite simple graphs on `Fin n` with unweighted, unlabelled vertices and edges,
  standard 1-WL color refinement starting from a uniform initial coloring, and exact Boolean
  adjacency.
- **Does not show.** Full equivalence between `k`-WL and `k`-variable counting logic for arbitrary
  `k`, complexity bounds on the number of refinement rounds needed to stabilize non-regular graphs,
  or a universal finite-tuple lift that certifies global connectivity on all finite graphs.
-/

namespace Dao.Analysis.Geometry.WeisfeilerLemanBlindness

open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Observation

/-! ## 1. Finite Simple Graphs & Iterative 1-WL Color Refinement -/

/-- A finite simple undirected graph on vertex set `Fin n`, specified by a symmetric, irreflexive
Boolean adjacency relation. -/
structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  irrefl : ∀ v : Fin n, adj v v = false

/-- The finite set of neighbors of vertex `v` in `G`. -/
def SimpleGraphFin.neighbors {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => G.adj v u = true)

/-- The degree of vertex `v` in `G`. -/
def SimpleGraphFin.degree {n : Nat} (G : SimpleGraphFin n) (v : Fin n) : Nat :=
  (G.neighbors v).card

/-- A graph `G` is `d`-regular when every vertex has exactly `d` neighbors. -/
def IsRegular {n : Nat} (G : SimpleGraphFin n) (d : Nat) : Prop :=
  ∀ v : Fin n, (Finset.univ.filter (fun u => G.adj v u = true)).card = d

instance instDecidableIsRegular {n : Nat} (G : SimpleGraphFin n) (d : Nat) :
    Decidable (IsRegular G d) := by
  unfold IsRegular
  infer_instance

/-- Graph isomorphism witnessed by a vertex bijection `e : Fin n ≃ Fin m`. -/
def IsGraphIso {n m : Nat} (G₁ : SimpleGraphFin n) (G₂ : SimpleGraphFin m)
    (e : Fin n ≃ Fin m) : Prop :=
  ∀ u v : Fin n, G₂.adj (e u) (e v) = G₁.adj u v

/-- Round-indexed 1-WL color tree: round `0` carries a uniform initial color `Unit`, and round
`k + 1` pairs a vertex's round-`k` color with the exact multiset of its neighbors' round-`k`
colors. -/
def WLColorAt : Nat → Type
  | 0 => Unit
  | k + 1 => WLColorAt k × Multiset (WLColorAt k)

instance instDecidableEqWLColorAt : (k : Nat) → DecidableEq (WLColorAt k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 =>
    letI : DecidableEq (WLColorAt k) := instDecidableEqWLColorAt k
    inferInstanceAs (DecidableEq (WLColorAt k × Multiset (WLColorAt k)))

/-- Round-tagged 1-WL color value across all refinement rounds, with computable decidable
equality. -/
abbrev WLColor : Type := Sigma WLColorAt

/-- Uniform initial round-`0` 1-WL color. -/
def WLColor.base : WLColor := ⟨0, ()⟩

/-- One step of 1-WL color refinement at round `k`: pair each vertex's current color with the
multiset of its neighbors' current colors. -/
def wlStepAt {n k : Nat} (G : SimpleGraphFin n) (col : Fin n → WLColorAt k) (v : Fin n) :
    WLColorAt (k + 1) :=
  (col v, (G.neighbors v).val.map col)

/-- Round-`k` unboxed 1-WL color of vertex `v` in `G`. -/
def wlColorAt {n : Nat} (G : SimpleGraphFin n) : (k : Nat) → Fin n → WLColorAt k
  | 0, _ => ()
  | k + 1, v => wlStepAt G (wlColorAt G k) v

/-- Round-`k` tagged 1-WL color of vertex `v` in `G`. -/
def wlColor {n : Nat} (G : SimpleGraphFin n) (k : Nat) (v : Fin n) : WLColor :=
  ⟨k, wlColorAt G k v⟩

/-- One tagged 1-WL refinement step advancing vertex `v` from round `k` to round `k + 1`. -/
def wlStep {n : Nat} (G : SimpleGraphFin n) (k : Nat) (v : Fin n) : WLColor :=
  wlColor G (k + 1) v

/-- Graph-level 1-WL color multiplicity profile at round `k`: counts how many vertices of `G`
receive color `c` after `k` refinement rounds. -/
def wlProfile {n : Nat} (G : SimpleGraphFin n) (k : Nat) (c : WLColor) : Nat :=
  (Finset.univ.filter (fun v : Fin n => wlColor G k v = c)).card

/-- Cumulative 1-WL refinement history from round `0` through round `T`. -/
def wlHistoryPrefix {n : Nat} (T : Nat) (G : SimpleGraphFin n) : List (WLColor → Nat) :=
  (List.range (T + 1)).map (fun k => wlProfile G k)

/-! ### Non-degeneracy and Isomorphism Invariance of 1-WL -/

/-- Round-1 1-WL color encodes each vertex's exact degree as the cardinality of its neighbor
color multiset. -/
theorem wlColor_round1_encodes_degree {n : Nat} (G : SimpleGraphFin n) (v : Fin n) :
    (wlColorAt G 1 v).2.card = G.degree v := by
  simp [wlColorAt, wlStepAt, SimpleGraphFin.degree]

/-- Non-degeneracy: 1-WL is not a trivial constant readout; already at round `1` it distinguishes
any two vertices of different degrees. -/
theorem wlColor_distinguishes_distinct_degrees {n m : Nat}
    (G₁ : SimpleGraphFin n) (G₂ : SimpleGraphFin m) (v₁ : Fin n) (v₂ : Fin m)
    (hNe : G₁.degree v₁ ≠ G₂.degree v₂) :
    wlColor G₁ 1 v₁ ≠ wlColor G₂ 1 v₂ := by
  intro hEq
  have hAt : wlColorAt G₁ 1 v₁ = wlColorAt G₂ 1 v₂ := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
  have hCard : (wlColorAt G₁ 1 v₁).2.card = (wlColorAt G₂ 1 v₂).2.card := by
    rw [hAt]
  rw [wlColor_round1_encodes_degree, wlColor_round1_encodes_degree] at hCard
  exact hNe hCard

/-- Graph isomorphisms transport neighbor sets functorially. -/
theorem neighbors_iso {n m : Nat} {G₁ : SimpleGraphFin n} {G₂ : SimpleGraphFin m}
    {e : Fin n ≃ Fin m} (hIso : IsGraphIso G₁ G₂ e) (v : Fin n) :
    G₂.neighbors (e v) = (G₁.neighbors v).map e.toEmbedding := by
  ext w
  simp only [SimpleGraphFin.neighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · intro hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [← hIso v (e.symm w), e.apply_symm_apply]
    exact hw
  · rintro ⟨u, hu, rfl⟩
    rw [hIso v u]
    exact hu

/-- Canonical isomorphism invariance of unboxed 1-WL colors at every round `k`. -/
theorem wlColorAt_iso {n m : Nat} {G₁ : SimpleGraphFin n} {G₂ : SimpleGraphFin m}
    {e : Fin n ≃ Fin m} (hIso : IsGraphIso G₁ G₂ e) :
    ∀ (k : Nat) (v : Fin n), wlColorAt G₂ k (e v) = wlColorAt G₁ k v
  | 0, _ => rfl
  | k + 1, v => by
    simp only [wlColorAt, wlStepAt]
    rw [wlColorAt_iso hIso k v, neighbors_iso hIso v, Finset.map_val, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro u _
    exact wlColorAt_iso hIso k u

/-- Canonical isomorphism invariance of tagged 1-WL colors. -/
theorem wlColor_iso {n m : Nat} {G₁ : SimpleGraphFin n} {G₂ : SimpleGraphFin m}
    {e : Fin n ≃ Fin m} (hIso : IsGraphIso G₁ G₂ e) (k : Nat) (v : Fin n) :
    wlColor G₂ k (e v) = wlColor G₁ k v :=
  congrArg (Sigma.mk k) (wlColorAt_iso hIso k v)

/-- Isomorphic graphs have identical 1-WL color profiles at every round `k`. -/
theorem wlProfile_iso {n m : Nat} {G₁ : SimpleGraphFin n} {G₂ : SimpleGraphFin m}
    {e : Fin n ≃ Fin m} (hIso : IsGraphIso G₁ G₂ e) (k : Nat) :
    wlProfile G₂ k = wlProfile G₁ k := by
  funext c
  unfold wlProfile
  have hSet : Finset.univ.filter (fun w : Fin m => wlColor G₂ k w = c) =
      (Finset.univ.filter (fun v : Fin n => wlColor G₁ k v = c)).map e.toEmbedding := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply]
    constructor
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [← wlColor_iso hIso k (e.symm w), e.apply_symm_apply]
      exact hw
    · rintro ⟨v, hv, rfl⟩
      rw [wlColor_iso hIso k v]
      exact hv
  rw [hSet, Finset.card_map]

/-! ## 2. Degree-Regular Collapse Theorem -/

/-- Canonical round-`k` unboxed 1-WL color of every vertex in a `d`-regular graph. -/
def regularWLColorAt (d : Nat) : (k : Nat) → WLColorAt k
  | 0 => ()
  | k + 1 => (regularWLColorAt d k, Multiset.replicate d (regularWLColorAt d k))

/-- Canonical round-`k` tagged 1-WL color of every vertex in a `d`-regular graph. -/
def regularWLColor (d k : Nat) : WLColor :=
  ⟨k, regularWLColorAt d k⟩

private theorem multiset_map_const_eq_replicate {α β : Type} (m : Multiset α) (c : β) :
    m.map (fun _ => c) = Multiset.replicate (Multiset.card m) c := by
  induction m using Quotient.inductionOn with
  | _ l =>
    change (l.map (fun _ => c) : Multiset β) = (List.replicate l.length c : Multiset β)
    congr 1
    induction l with
    | nil => rfl
    | cons _ tl ih => simp [ih, List.replicate_succ]

/-- On any `d`-regular graph `G`, unboxed 1-WL colors depend only on `(d, k)`. -/
theorem wlRegularGraphUniformAt {n d : Nat} (G : SimpleGraphFin n) (hReg : IsRegular G d) :
    ∀ (k : Nat) (v : Fin n), wlColorAt G k v = regularWLColorAt d k
  | 0, _ => rfl
  | k + 1, v => by
    simp only [wlColorAt, wlStepAt, regularWLColorAt]
    have hSelf : wlColorAt G k v = regularWLColorAt d k := wlRegularGraphUniformAt G hReg k v
    have hFun : wlColorAt G k = fun _ => regularWLColorAt d k := by
      funext u
      exact wlRegularGraphUniformAt G hReg k u
    rw [hSelf, hFun, multiset_map_const_eq_replicate]
    have hCard : Multiset.card (G.neighbors v).val = d := hReg v
    rw [hCard]

/-- **Degree-regular uniform collapse.** On any `d`-regular graph `G` on `Fin n`, every vertex `v`
at every round `k` receives the exact canonical color `regularWLColor d k`, independent of `G` and
`v`. -/
theorem wlRegularGraphUniform {n d : Nat} (G : SimpleGraphFin n) (hReg : IsRegular G d)
    (k : Nat) (v : Fin n) :
    wlColor G k v = regularWLColor d k :=
  congrArg (Sigma.mk k) (wlRegularGraphUniformAt G hReg k v)

/-- Any two `d`-regular graphs (even on different vertex counts `n₁, n₂`) assign identical 1-WL
colors to all vertices at every round `k`. -/
theorem wlRegularGraphsIdenticalColor {n₁ n₂ d : Nat}
    (G₁ : SimpleGraphFin n₁) (G₂ : SimpleGraphFin n₂)
    (h₁ : IsRegular G₁ d) (h₂ : IsRegular G₂ d)
    (k : Nat) (v₁ : Fin n₁) (v₂ : Fin n₂) :
    wlColor G₁ k v₁ = wlColor G₂ k v₂ := by
  rw [wlRegularGraphUniform G₁ h₁ k v₁, wlRegularGraphUniform G₂ h₂ k v₂]

/-- Explicit closed form for the 1-WL color profile of any `d`-regular graph on `Fin n`: all `n`
vertices concentrate on the single color `regularWLColor d k`. -/
theorem wlRegularGraphProfileFormula {n d : Nat} (G : SimpleGraphFin n) (hReg : IsRegular G d)
    (k : Nat) (c : WLColor) :
    wlProfile G k c = if regularWLColor d k = c then n else 0 := by
  unfold wlProfile
  by_cases hc : regularWLColor d k = c
  · have hEq : Finset.univ.filter (fun v : Fin n => wlColor G k v = c) = Finset.univ := by
      ext v
      simp [wlRegularGraphUniform G hReg k v, hc]
    rw [hEq, Finset.card_univ, Fintype.card_fin, if_pos hc]
  · have hEq : Finset.univ.filter (fun v : Fin n => wlColor G k v = c) = ∅ := by
      ext v
      simp [wlRegularGraphUniform G hReg k v, hc]
    rw [hEq, Finset.card_empty, if_neg hc]

/-- **Degree-regular profile collapse.** Any two `d`-regular graphs on `Fin n` have identical 1-WL
color profiles at every round `k`. -/
theorem wlRegularGraphsIdenticalProfile {n d : Nat}
    (G₁ G₂ : SimpleGraphFin n) (h₁ : IsRegular G₁ d) (h₂ : IsRegular G₂ d) (k : Nat) :
    wlProfile G₁ k = wlProfile G₂ k := by
  funext c
  rw [wlRegularGraphProfileFormula G₁ h₁ k c, wlRegularGraphProfileFormula G₂ h₂ k c]

/-- Any two `d`-regular graphs on `Fin n` have identical cumulative 1-WL refinement histories from
round `0` through round `T`, for every horizon `T`. -/
theorem wlRegularGraphsIdenticalHistory {n d : Nat}
    (G₁ G₂ : SimpleGraphFin n) (h₁ : IsRegular G₁ d) (h₂ : IsRegular G₂ d) (T : Nat) :
    wlHistoryPrefix T G₁ = wlHistoryPrefix T G₂ := by
  unfold wlHistoryPrefix
  apply List.map_congr_left
  intro k _
  exact wlRegularGraphsIdenticalProfile G₁ G₂ h₁ h₂ k

/-! ## 3. Global Graph Properties: Triangles and Connectivity -/

/-- A graph contains a triangle (3-clique) when three vertices are pairwise adjacent.
(Irreflexivity automatically forces the three vertices to be pairwise distinct.) -/
def hasTriangle {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∃ a b c : Fin n, G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true

instance instDecidableHasTriangle {n : Nat} (G : SimpleGraphFin n) : Decidable (hasTriangle G) := by
  unfold hasTriangle
  infer_instance

/-- Any triangle in a simple graph has three pairwise distinct vertices. -/
theorem hasTriangle_distinct {n : Nat} (G : SimpleGraphFin n) {a b c : Fin n}
    (hab : G.adj a b = true) (hbc : G.adj b c = true) (hac : G.adj a c = true) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rw [G.irrefl] at hab; exact Bool.noConfusion hab
  · rintro rfl; rw [G.irrefl] at hbc; exact Bool.noConfusion hbc
  · rintro rfl; rw [G.irrefl] at hac; exact Bool.noConfusion hac

/-- Reachability along edges of `G` (reflexive-transitive closure of adjacency). -/
inductive GraphReach {n : Nat} (G : SimpleGraphFin n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : GraphReach G v v
  | step {u v w : Fin n} : G.adj u v = true → GraphReach G v w → GraphReach G u w

theorem GraphReach.trans {n : Nat} {G : SimpleGraphFin n} {u v w : Fin n}
    (huv : GraphReach G u v) (hvw : GraphReach G v w) : GraphReach G u w := by
  induction huv with
  | refl => exact hvw
  | step hAdj _ ih => exact GraphReach.step hAdj (ih hvw)

theorem GraphReach.symm {n : Nat} {G : SimpleGraphFin n} {u v : Fin n}
    (huv : GraphReach G u v) : GraphReach G v u := by
  induction huv with
  | refl => exact GraphReach.refl _
  | @step a b _ hAdj _ ih =>
    have hBack : G.adj b a = true := by rw [G.symm]; exact hAdj
    exact ih.trans (GraphReach.step hBack (GraphReach.refl a))

/-- A graph is connected when every pair of vertices is mutually reachable. -/
def IsConnected {n : Nat} (G : SimpleGraphFin n) : Prop :=
  ∀ u v : Fin n, GraphReach G u v

/-! ## 4. Canonical 6-Vertex 1-WL Blindness Wall: `C₆` vs `K₃ ⊔ K₃` -/

/-- Adjacency of the 6-cycle `C₆` (`0-1-2-3-4-5-0`). -/
def c6Adj (u v : Fin 6) : Bool :=
  decide ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)

/-- The 6-cycle graph `C₆` on `Fin 6`: 2-regular, triangle-free, and connected. -/
def c6Graph : SimpleGraphFin 6 where
  adj := c6Adj
  symm := by decide
  irrefl := by decide

/-- Adjacency of two disjoint triangles `K₃ ⊔ K₃` on `{0,1,2}` and `{3,4,5}`. -/
def twoTrianglesAdj (u v : Fin 6) : Bool :=
  decide (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val)))

/-- Two disjoint triangles `K₃ ⊔ K₃` on `Fin 6`: 2-regular, contains a triangle, and disconnected. -/
def twoTrianglesGraph : SimpleGraphFin 6 where
  adj := twoTrianglesAdj
  symm := by decide
  irrefl := by decide

/-- The canonical 6-vertex 2-regular witness pair `{c6Graph, twoTrianglesGraph}`. -/
def RegularPair6 (G : SimpleGraphFin 6) : Prop :=
  G = c6Graph ∨ G = twoTrianglesGraph

theorem c6Graph_regular : IsRegular c6Graph 2 := by
  decide

theorem twoTrianglesGraph_regular : IsRegular twoTrianglesGraph 2 := by
  decide

theorem c6Graph_no_triangle : ¬ hasTriangle c6Graph := by
  decide

theorem twoTrianglesGraph_has_triangle : hasTriangle twoTrianglesGraph :=
  ⟨0, 1, 2, rfl, rfl, rfl⟩

private theorem c6Graph_reach_zero (v : Fin 6) : GraphReach c6Graph 0 v := by
  fin_cases v
  · exact GraphReach.refl 0
  · exact GraphReach.step (by decide : c6Graph.adj 0 1 = true) (GraphReach.refl 1)
  · exact GraphReach.step (by decide : c6Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c6Graph.adj 1 2 = true) (GraphReach.refl 2))
  · exact GraphReach.step (by decide : c6Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c6Graph.adj 1 2 = true)
        (GraphReach.step (by decide : c6Graph.adj 2 3 = true) (GraphReach.refl 3)))
  · exact GraphReach.step (by decide : c6Graph.adj 0 5 = true)
      (GraphReach.step (by decide : c6Graph.adj 5 4 = true) (GraphReach.refl 4))
  · exact GraphReach.step (by decide : c6Graph.adj 0 5 = true) (GraphReach.refl 5)

theorem c6Graph_connected : IsConnected c6Graph := fun u v =>
  (c6Graph_reach_zero u).symm.trans (c6Graph_reach_zero v)

private theorem twoTrianglesGraph_reach_lt_three {u v : Fin 6}
    (hReach : GraphReach twoTrianglesGraph u v) : u.val < 3 → v.val < 3 := by
  induction hReach with
  | refl => exact id
  | step hAdj _ ih =>
    intro hu
    apply ih
    have hStep : ∀ a b : Fin 6, twoTrianglesGraph.adj a b = true → a.val < 3 → b.val < 3 := by
      decide
    exact hStep _ _ hAdj hu

theorem twoTrianglesGraph_not_reach_0_3 : ¬ GraphReach twoTrianglesGraph 0 3 := by
  intro hReach
  have h3 : (3 : Fin 6).val < 3 := twoTrianglesGraph_reach_lt_three hReach (by decide)
  exact Nat.lt_irrefl 3 h3

theorem twoTrianglesGraph_not_connected : ¬ IsConnected twoTrianglesGraph := by
  intro hConn
  exact twoTrianglesGraph_not_reach_0_3 (hConn 0 3)

/-- `c6Graph` and `twoTrianglesGraph` have identical 1-WL profiles at every round `T`. -/
theorem c6VsTwoTriangles_wlProfile_eq (T : Nat) :
    wlProfile c6Graph T = wlProfile twoTrianglesGraph T :=
  wlRegularGraphsIdenticalProfile c6Graph twoTrianglesGraph
    c6Graph_regular twoTrianglesGraph_regular T

/-- `c6Graph` and `twoTrianglesGraph` have identical cumulative 1-WL histories through every
round `T`. -/
theorem c6VsTwoTriangles_wlHistory_eq (T : Nat) :
    wlHistoryPrefix T c6Graph = wlHistoryPrefix T twoTrianglesGraph :=
  wlRegularGraphsIdenticalHistory c6Graph twoTrianglesGraph
    c6Graph_regular twoTrianglesGraph_regular T

/-- **Universal 1-WL-factored readout blindness.** Any readout `readout : Nat → SimpleGraphFin 6 → Q`
that factors through the cumulative 1-WL history `wlHistoryPrefix` (and hence in particular any
readout factoring through `wlProfile G T`) suffers a `FiniteLog.PrefixSplit` at every round `T` for
both `¬ hasTriangle` and `IsConnected` on every admitted class `D` containing `c6Graph` and
`twoTrianglesGraph`, silencing every `FiniteLog.SoundAlarm` on `twoTrianglesGraph` and refuting
`FiniteLog.ExactPrefixCert`. -/
theorem wlFactoredReadoutBlinded {Q : Type}
    (readout : Nat → SimpleGraphFin 6 → Q)
    (hFactor : ∀ T G₁ G₂, wlHistoryPrefix T G₁ = wlHistoryPrefix T G₂ →
      readout T G₁ = readout T G₂)
    (D : SimpleGraphFin 6 → Prop)
    (hC6 : D c6Graph) (hTri : D twoTrianglesGraph) (T : Nat) :
    (FiberSplit (readout T) (fun G => ¬ hasTriangle G) ∧
      PrefixSplit readout D (fun G => ¬ hasTriangle G) T ∧
      (∀ alarm : Q → Bool, SoundAlarm readout D (fun G => ¬ hasTriangle G) T alarm →
        alarm (readout T twoTrianglesGraph) = false) ∧
      ¬ ExactPrefixCert readout D (fun G => ¬ hasTriangle G) T) ∧
    (FiberSplit (readout T) IsConnected ∧
      PrefixSplit readout D IsConnected T ∧
      (∀ alarm : Q → Bool, SoundAlarm readout D IsConnected T alarm →
        alarm (readout T twoTrianglesGraph) = false) ∧
      ¬ ExactPrefixCert readout D IsConnected T) := by
  have hReadEq : readout T c6Graph = readout T twoTrianglesGraph :=
    hFactor T c6Graph twoTrianglesGraph (c6VsTwoTriangles_wlHistory_eq T)
  have hSplitTri : PrefixSplit readout D (fun G => ¬ hasTriangle G) T :=
    ⟨c6Graph, twoTrianglesGraph, hC6, hTri, hReadEq,
      c6Graph_no_triangle, fun h => h twoTrianglesGraph_has_triangle⟩
  have hSplitConn : PrefixSplit readout D IsConnected T :=
    ⟨c6Graph, twoTrianglesGraph, hC6, hTri, hReadEq,
      c6Graph_connected, twoTrianglesGraph_not_connected⟩
  refine ⟨⟨⟨c6Graph, twoTrianglesGraph, hReadEq, c6Graph_no_triangle,
        fun h => h twoTrianglesGraph_has_triangle⟩,
      hSplitTri,
      fun alarm hSound =>
        soundAlarmPassesMate hC6 c6Graph_no_triangle hReadEq alarm hSound,
      splitRefutesExactCert hSplitTri⟩,
    ⟨⟨c6Graph, twoTrianglesGraph, hReadEq, c6Graph_connected, twoTrianglesGraph_not_connected⟩,
      hSplitConn,
      fun alarm hSound =>
        soundAlarmPassesMate hC6 c6Graph_connected hReadEq alarm hSound,
      splitRefutesExactCert hSplitConn⟩⟩

/-- **Canonical 6-vertex 1-WL blindness wall.** For every admitted class `D` containing `c6Graph`
and `twoTrianglesGraph` (including `RegularPair6`, all 2-regular 6-vertex graphs, and all 6-vertex
graphs) and every round horizon `T : Nat`:
1. `wlProfile c6Graph T = wlProfile twoTrianglesGraph T` and
   `wlHistoryPrefix T c6Graph = wlHistoryPrefix T twoTrianglesGraph`.
2. Both triangle-freeness (`fun G => ¬ hasTriangle G`) and connectivity (`IsConnected`) exhibit a
   `FiniteLog.PrefixSplit` under `wlProfile` at round `T`.
3. Every `FiniteLog.SoundAlarm` on `wlProfile` stays silent on `twoTrianglesGraph`.
4. No `FiniteLog.ExactPrefixCert` exists for either property under `wlProfile` at round `T`. -/
theorem c6VsTwoTrianglesWlPrefixSplit
    (D : SimpleGraphFin 6 → Prop) (hC6 : D c6Graph) (hTri : D twoTrianglesGraph) (T : Nat) :
    wlProfile c6Graph T = wlProfile twoTrianglesGraph T ∧
    wlHistoryPrefix T c6Graph = wlHistoryPrefix T twoTrianglesGraph ∧
    (PrefixSplit (fun k G => wlProfile G k) D (fun G => ¬ hasTriangle G) T ∧
      (∀ alarm : (WLColor → Nat) → Bool,
        SoundAlarm (fun k G => wlProfile G k) D (fun G => ¬ hasTriangle G) T alarm →
          alarm (wlProfile twoTrianglesGraph T) = false) ∧
      ¬ ExactPrefixCert (fun k G => wlProfile G k) D (fun G => ¬ hasTriangle G) T) ∧
    (PrefixSplit (fun k G => wlProfile G k) D IsConnected T ∧
      (∀ alarm : (WLColor → Nat) → Bool,
        SoundAlarm (fun k G => wlProfile G k) D IsConnected T alarm →
          alarm (wlProfile twoTrianglesGraph T) = false) ∧
      ¬ ExactPrefixCert (fun k G => wlProfile G k) D IsConnected T) := by
  have hFactor : ∀ (k : Nat) (G₁ G₂ : SimpleGraphFin 6),
      wlHistoryPrefix k G₁ = wlHistoryPrefix k G₂ →
      wlProfile G₁ k = wlProfile G₂ k := by
    intro k G₁ G₂ hHist
    have hGet : (wlHistoryPrefix k G₁)[k]? = (wlHistoryPrefix k G₂)[k]? := by
      rw [hHist]
    simp only [wlHistoryPrefix, List.getElem?_map, List.getElem?_range (Nat.lt_succ_self k),
      Option.map_some] at hGet
    exact Option.some.inj hGet
  have hBlind := wlFactoredReadoutBlinded (fun k G => wlProfile G k) hFactor D hC6 hTri T
  exact ⟨c6VsTwoTriangles_wlProfile_eq T, c6VsTwoTriangles_wlHistory_eq T,
    ⟨hBlind.1.2.1, hBlind.1.2.2.1, hBlind.1.2.2.2⟩,
    ⟨hBlind.2.2.1, hBlind.2.2.2.1, hBlind.2.2.2.2⟩⟩

/-- Specialization of `c6VsTwoTrianglesWlPrefixSplit` to the minimal admitted pair
`RegularPair6 = {c6Graph, twoTrianglesGraph}`. -/
theorem regularPair6WlPrefixSplit (T : Nat) :
    PrefixSplit (fun k G => wlProfile G k) RegularPair6 (fun G => ¬ hasTriangle G) T ∧
    ¬ ExactPrefixCert (fun k G => wlProfile G k) RegularPair6 (fun G => ¬ hasTriangle G) T ∧
    PrefixSplit (fun k G => wlProfile G k) RegularPair6 IsConnected T ∧
    ¬ ExactPrefixCert (fun k G => wlProfile G k) RegularPair6 IsConnected T := by
  have h := c6VsTwoTrianglesWlPrefixSplit RegularPair6 (Or.inl rfl) (Or.inr rfl) T
  exact ⟨h.2.2.1.1, h.2.2.1.2.2, h.2.2.2.1, h.2.2.2.2.2⟩

/-! ## 5. Higher-Order 3-Tuple / Triangle-Lift Escape & 12-Vertex Sharpness Boundary -/

/-- Computable Boolean 3-vertex triangle indicator `decide (hasTriangle G)` (a direct 3-tuple
local subgraph check across vertex triples, rather than full iterative 2-FWL / 3-WL refinement). -/
def triangleIndicator {n : Nat} (G : SimpleGraphFin n) : Bool :=
  decide (hasTriangle G)

theorem triangleIndicator_eq_true_iff {n : Nat} (G : SimpleGraphFin n) :
    triangleIndicator G = true ↔ hasTriangle G := by
  simp [triangleIndicator]

theorem triangleIndicator_eq_false_iff {n : Nat} (G : SimpleGraphFin n) :
    triangleIndicator G = false ↔ ¬ hasTriangle G := by
  simp [triangleIndicator]

/-- Higher-order readout augmenting the round-`T` 1-WL color profile with the direct 3-vertex
triangle-existence Boolean `triangleIndicator G`. -/
def wlTriangleLift {n : Nat} (T : Nat) (G : SimpleGraphFin n) : (WLColor → Nat) × Bool :=
  (wlProfile G T, triangleIndicator G)

/-- **Higher-order 3-tuple / triangle-lift escape.** Augmenting `wlProfile` with the direct
3-vertex triangle-existence Boolean `triangleIndicator G` (not full iterative 2-FWL / 3-WL
refinement) at any round horizon `T`:
1. Strictly separates `c6Graph` from `twoTrianglesGraph`.
2. Yields an `ExactPrefixCert` for triangle-freeness over all `SimpleGraphFin n` for every
   `n : Nat` (directly from the added Boolean coordinate, and in particular on `RegularPair6`).
3. Yields an `ExactPrefixCert` for `IsConnected` on the restricted admitted pair `RegularPair6`
   (failing on larger triangle-free 2-regular graphs, as shown in `c12VsTwoC6TriangleLiftSplit`).
4. Admits a sound Boolean alarm (`fun p => p.2`) on `RegularPair6` that stays silent on `c6Graph`
   and fires on `twoTrianglesGraph`. -/
theorem triangleLiftBreaksWlSplit (T : Nat) :
    wlTriangleLift T c6Graph ≠ wlTriangleLift T twoTrianglesGraph ∧
    (∀ n : Nat, ExactPrefixCert (wlTriangleLift (n := n)) (fun _ => True)
      (fun G => ¬ hasTriangle G) T) ∧
    ExactPrefixCert wlTriangleLift RegularPair6 (fun G => ¬ hasTriangle G) T ∧
    ExactPrefixCert wlTriangleLift RegularPair6 IsConnected T ∧
    (SoundAlarm wlTriangleLift RegularPair6 IsConnected T (fun p => p.2) ∧
      (wlTriangleLift T twoTrianglesGraph).2 = true) := by
  have hC6Ind : triangleIndicator c6Graph = false :=
    (triangleIndicator_eq_false_iff c6Graph).mpr c6Graph_no_triangle
  have hTriInd : triangleIndicator twoTrianglesGraph = true :=
    (triangleIndicator_eq_true_iff twoTrianglesGraph).mpr twoTrianglesGraph_has_triangle
  refine ⟨?_, ?_, ?_, ?_, ?_, hTriInd⟩
  · intro hEq
    have h2 : triangleIndicator c6Graph = triangleIndicator twoTrianglesGraph :=
      congrArg Prod.snd hEq
    rw [hC6Ind, hTriInd] at h2
    exact Bool.noConfusion h2
  · intro n
    refine ⟨fun p => p.2 = false, fun G _ => ?_⟩
    exact (triangleIndicator_eq_false_iff G).symm
  · refine ⟨fun p => p.2 = false, fun G _ => ?_⟩
    exact (triangleIndicator_eq_false_iff G).symm
  · refine ⟨fun p => p.2 = false, fun G hG => ?_⟩
    rcases hG with rfl | rfl
    · simp [wlTriangleLift, hC6Ind, c6Graph_connected]
    · simp [wlTriangleLift, hTriInd, twoTrianglesGraph_not_connected]
  · intro G hG hConn
    rcases hG with rfl | rfl
    · exact hC6Ind
    · exact False.elim (twoTrianglesGraph_not_connected hConn)

/-! ### Sharpness of the Triangle Lift on Connectivity: `C₁₂` vs `C₆ ⊔ C₆` -/

/-- Adjacency of the 12-cycle `C₁₂` on `Fin 12`. -/
def c12Adj (u v : Fin 12) : Bool :=
  decide ((u.val + 1) % 12 = v.val ∨ (v.val + 1) % 12 = u.val)

/-- The 12-cycle `C₁₂`: 2-regular, triangle-free, and connected. -/
def c12Graph : SimpleGraphFin 12 where
  adj := c12Adj
  symm := by decide
  irrefl := by decide

/-- Adjacency of two disjoint 6-cycles `C₆ ⊔ C₆` on `{0..5}` and `{6..11}`. -/
def twoC6Adj (u v : Fin 12) : Bool :=
  decide
    ((u.val < 6 ∧ v.val < 6 ∧ ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)) ∨
     (6 ≤ u.val ∧ 6 ≤ v.val ∧
       ((u.val - 6 + 1) % 6 = v.val - 6 ∨ (v.val - 6 + 1) % 6 = u.val - 6)))

/-- Two disjoint 6-cycles `C₆ ⊔ C₆` on `Fin 12`: 2-regular, triangle-free, and disconnected. -/
def twoC6Graph : SimpleGraphFin 12 where
  adj := twoC6Adj
  symm := by decide
  irrefl := by decide

theorem c12Graph_regular : IsRegular c12Graph 2 := by
  decide

theorem twoC6Graph_regular : IsRegular twoC6Graph 2 := by
  decide

theorem c12Graph_no_triangle : ¬ hasTriangle c12Graph := by
  rintro ⟨a, b, c, hab, hbc, hac⟩
  simp only [c12Graph, c12Adj, decide_eq_true_eq] at hab hbc hac
  omega

theorem twoC6Graph_no_triangle : ¬ hasTriangle twoC6Graph := by
  rintro ⟨a, b, c, hab, hbc, hac⟩
  simp only [twoC6Graph, twoC6Adj, decide_eq_true_eq] at hab hbc hac
  omega

private theorem c12Graph_reach_zero (v : Fin 12) : GraphReach c12Graph 0 v := by
  fin_cases v
  · exact GraphReach.refl 0
  · exact GraphReach.step (by decide : c12Graph.adj 0 1 = true) (GraphReach.refl 1)
  · exact GraphReach.step (by decide : c12Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c12Graph.adj 1 2 = true) (GraphReach.refl 2))
  · exact GraphReach.step (by decide : c12Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c12Graph.adj 1 2 = true)
        (GraphReach.step (by decide : c12Graph.adj 2 3 = true) (GraphReach.refl 3)))
  · exact GraphReach.step (by decide : c12Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c12Graph.adj 1 2 = true)
        (GraphReach.step (by decide : c12Graph.adj 2 3 = true)
          (GraphReach.step (by decide : c12Graph.adj 3 4 = true) (GraphReach.refl 4))))
  · exact GraphReach.step (by decide : c12Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c12Graph.adj 1 2 = true)
        (GraphReach.step (by decide : c12Graph.adj 2 3 = true)
          (GraphReach.step (by decide : c12Graph.adj 3 4 = true)
            (GraphReach.step (by decide : c12Graph.adj 4 5 = true) (GraphReach.refl 5)))))
  · exact GraphReach.step (by decide : c12Graph.adj 0 1 = true)
      (GraphReach.step (by decide : c12Graph.adj 1 2 = true)
        (GraphReach.step (by decide : c12Graph.adj 2 3 = true)
          (GraphReach.step (by decide : c12Graph.adj 3 4 = true)
            (GraphReach.step (by decide : c12Graph.adj 4 5 = true)
              (GraphReach.step (by decide : c12Graph.adj 5 6 = true) (GraphReach.refl 6))))))
  · exact GraphReach.step (by decide : c12Graph.adj 0 11 = true)
      (GraphReach.step (by decide : c12Graph.adj 11 10 = true)
        (GraphReach.step (by decide : c12Graph.adj 10 9 = true)
          (GraphReach.step (by decide : c12Graph.adj 9 8 = true)
            (GraphReach.step (by decide : c12Graph.adj 8 7 = true) (GraphReach.refl 7)))))
  · exact GraphReach.step (by decide : c12Graph.adj 0 11 = true)
      (GraphReach.step (by decide : c12Graph.adj 11 10 = true)
        (GraphReach.step (by decide : c12Graph.adj 10 9 = true)
          (GraphReach.step (by decide : c12Graph.adj 9 8 = true) (GraphReach.refl 8))))
  · exact GraphReach.step (by decide : c12Graph.adj 0 11 = true)
      (GraphReach.step (by decide : c12Graph.adj 11 10 = true)
        (GraphReach.step (by decide : c12Graph.adj 10 9 = true) (GraphReach.refl 9)))
  · exact GraphReach.step (by decide : c12Graph.adj 0 11 = true)
      (GraphReach.step (by decide : c12Graph.adj 11 10 = true) (GraphReach.refl 10))
  · exact GraphReach.step (by decide : c12Graph.adj 0 11 = true) (GraphReach.refl 11)

theorem c12Graph_connected : IsConnected c12Graph := fun u v =>
  (c12Graph_reach_zero u).symm.trans (c12Graph_reach_zero v)

private theorem twoC6Graph_reach_lt_six {u v : Fin 12}
    (hReach : GraphReach twoC6Graph u v) : u.val < 6 → v.val < 6 := by
  induction hReach with
  | refl => exact id
  | step hAdj _ ih =>
    intro hu
    apply ih
    simp only [twoC6Graph, twoC6Adj, decide_eq_true_eq] at hAdj
    omega

theorem twoC6Graph_not_connected : ¬ IsConnected twoC6Graph := by
  intro hConn
  have h6 : (6 : Fin 12).val < 6 := twoC6Graph_reach_lt_six (hConn 0 6) (by decide)
  exact Nat.lt_irrefl 6 h6

/-- **Honest sharpness boundary for the 3-vertex triangle lift.** Although `wlTriangleLift` breaks
the 6-vertex split and globally certifies `¬ hasTriangle`, it does not globally certify
connectivity: on `Fin 12`, `c12Graph` and `twoC6Graph` are both 2-regular and triangle-free, so
`wlTriangleLift T c12Graph = wlTriangleLift T twoC6Graph` at every round `T`, inducing a
`FiniteLog.PrefixSplit` for `IsConnected` that silences every `SoundAlarm` and refutes
`ExactPrefixCert`. -/
theorem c12VsTwoC6TriangleLiftSplit
    (D : SimpleGraphFin 12 → Prop) (hC12 : D c12Graph) (hTwoC6 : D twoC6Graph) (T : Nat) :
    wlTriangleLift T c12Graph = wlTriangleLift T twoC6Graph ∧
    PrefixSplit wlTriangleLift D IsConnected T ∧
    (∀ alarm : ((WLColor → Nat) × Bool) → Bool,
      SoundAlarm wlTriangleLift D IsConnected T alarm →
        alarm (wlTriangleLift T twoC6Graph) = false) ∧
    ¬ ExactPrefixCert wlTriangleLift D IsConnected T := by
  have hProf : wlProfile c12Graph T = wlProfile twoC6Graph T :=
    wlRegularGraphsIdenticalProfile c12Graph twoC6Graph c12Graph_regular twoC6Graph_regular T
  have hInd : triangleIndicator c12Graph = triangleIndicator twoC6Graph := by
    rw [(triangleIndicator_eq_false_iff c12Graph).mpr c12Graph_no_triangle,
        (triangleIndicator_eq_false_iff twoC6Graph).mpr twoC6Graph_no_triangle]
  have hEq : wlTriangleLift T c12Graph = wlTriangleLift T twoC6Graph :=
    Prod.ext hProf hInd
  have hSplit : PrefixSplit wlTriangleLift D IsConnected T :=
    ⟨c12Graph, twoC6Graph, hC12, hTwoC6, hEq, c12Graph_connected, twoC6Graph_not_connected⟩
  exact ⟨hEq, hSplit,
    fun alarm hSound => soundAlarmPassesMate hC12 c12Graph_connected hEq alarm hSound,
    splitRefutesExactCert hSplit⟩

end Dao.Analysis.Geometry.WeisfeilerLemanBlindness
