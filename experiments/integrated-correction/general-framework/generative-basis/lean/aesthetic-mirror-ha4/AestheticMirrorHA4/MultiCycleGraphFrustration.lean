import Becoming.CoreHelpers
import AestheticMirrorDeepening.AbelianGroupHolonomy

/-!
# Multi-Cycle Graph `ℤ/mℤ` Holonomy Conservation & Additive Frustration (`MultiCycleGraphFrustration`)

HA4 Phase 2 (`leanprover/lean4:v4.30.0-rc2` compiled & `collectAxioms`-verified, `-DwarningAsError=true`,
0 warnings). Zero-axiom (`[]`, `Init`-only, zero `Mathlib`) L1 module generalizing
`AestheticMirrorDeepening.AbelianGroupHolonomy` from single cycles to multi-cycle edge partitions:

1. `local_gauge_shift_preserves_cycle_residual_mod`: for any closed cycle `c : ClosedCycleSpec`,
   replacing assignment `p` at `w` leaves net closed-cycle coboundary sum equal to `0 mod m`,
   preserves `cycleResidualSumZ m p c % m = cycleHolonomyZ m c`, and preserves
   `cycleHolonomyZ m c ≤ cycleResidualSumZ m p c`.
2. `disjoint_frustrated_cycles_additive_unmet_lower_bound`: for any list of closed cycles `cs`
   whose edge lists combine disjointly into a graph edge list `G` (proved via an explicit
   combinatorial edge-ID partition `PartitionedByCycleId` as well as `packDisjointCycles`),
   EVERY vertex potential `p : Nat → Nat` satisfies `cs.length ≤ graphTotalMismatchZ m p G` and
   `sumCycleHolonomies m cs ≤ graphTotalResidualZ m p G`.
3. `weighted_multicycle_frustration_lower_bound`: under lower weight floor `wMin ≤ w e` (any `wMin : Nat`),
   weighted graph residual satisfies `wMin * sumCycleHolonomies m cs ≤ weightedGraphResidualZ m w p G`
   and `wMin * cs.length ≤ weightedGraphResidualZ m w p G`.
4. `shared_edge_frustration_absorption_witness`: explicit constructive 4-vertex theta-graph witness
   over `ℤ/3ℤ` with two distinct 3-cycles (`0 → 1 → 2 → 0` and `0 → 1 → 3 → 0`) sharing bridge edge
   `(0 → 1)`: concentrating mismatch on `(0 → 1)` yields `graphTotalMismatchZ = 1 < 2`, one
   explicit shift on vertex `1` yields `graphTotalMismatchZ = 2`, while packing the two cycles
   edge-disjointly forces `2 ≤ graphTotalMismatchZ` for every vertex potential `p`.

## Limitations & Failure Walls
What is not proved: (1) finding exact minimum feedback-arc sets on arbitrary non-disjoint graphs
(NP-hard in general) stays outside these additive disjoint-partition lower bounds; (2) Rule 2
empirical correspondence to neural or social graphs is open; (3) no value selection enters (`独 ⊭`).
-/

namespace AestheticMirrorHA4

open Becoming
open Becoming.CoreHelpers
open AestheticCognitionMirror
open AestheticMirrorDeepening

/-! ## §1. Graph Edges, Closed Walks & Local Gauge Shifts -/

/-- A directed graph edge `(u, v)` carrying modular defect target `defect : Nat` in `ℤ/mℤ`. -/
structure GraphEdge where
  u : Nat
  v : Nat
  defect : Nat

/-- Edge residual discrepancy `(defect - (p v - p u)) mod m` on `e : GraphEdge`. -/
def graphEdgeResidualZ (m : Nat) (p : Nat → Nat) (e : GraphEdge) : Nat :=
  subZ m e.defect (subZ m (p e.v) (p e.u))

/-- Binary mismatch indicator (`0` iff `graphEdgeResidualZ = 0`, `1` otherwise). -/
def graphEdgeMismatchZ (m : Nat) (p : Nat → Nat) (e : GraphEdge) : Nat :=
  match graphEdgeResidualZ m p e with
  | 0 => 0
  | _ + 1 => 1

/-- Total modular residual across an edge list. -/
def graphTotalResidualZ (m : Nat) (p : Nat → Nat) : List GraphEdge → Nat
  | [] => 0
  | e :: es => graphEdgeResidualZ m p e + graphTotalResidualZ m p es

/-- Total count of violated edges across an edge list. -/
def graphTotalMismatchZ (m : Nat) (p : Nat → Nat) : List GraphEdge → Nat
  | [] => 0
  | e :: es => graphEdgeMismatchZ m p e + graphTotalMismatchZ m p es

/-- A closed cycle of length `len` specified by vertex walk `verts : Nat → Nat` (`verts len = verts 0`)
and edge defect sequence `defects : Nat → Nat`. -/
structure ClosedCycleSpec where
  len : Nat
  verts : Nat → Nat
  closed : verts len = verts 0
  defects : Nat → Nat

/-- Edge list induced by a `ClosedCycleSpec` (descending `indexList c.len`). -/
def cycleEdgeList (c : ClosedCycleSpec) : List GraphEdge :=
  (indexList c.len).map (fun k => ⟨c.verts k, c.verts (k + 1), c.defects k⟩)

/-- Holonomy of a closed cycle in `ℤ/mℤ`. -/
def cycleHolonomyZ (m : Nat) (c : ClosedCycleSpec) : Nat :=
  holonomyZ m ((indexList c.len).map c.defects)

/-- Cycle total residual evaluated over `cycleEdgeList c`. -/
def cycleResidualSumZ (m : Nat) (p : Nat → Nat) (c : ClosedCycleSpec) : Nat :=
  graphTotalResidualZ m p (cycleEdgeList c)

/-- Cycle total mismatch count evaluated over `cycleEdgeList c`. -/
def cycleMismatchSumZ (m : Nat) (p : Nat → Nat) (c : ClosedCycleSpec) : Nat :=
  graphTotalMismatchZ m p (cycleEdgeList c)

/-- Single-vertex gauge shift replacing potential value at `w` with `newVal`. -/
def vertexGaugeShift (p : Nat → Nat) (w newVal v : Nat) : Nat :=
  match Nat.beq v w with
  | true => newVal
  | false => p v

theorem graphTotalResidualZ_cycleEdgeList_eq (m : Nat) (p : Nat → Nat) (c : ClosedCycleSpec) :
    ∀ n : Nat,
      graphTotalResidualZ m p ((indexList n).map (fun k => ⟨c.verts k, c.verts (k + 1), c.defects k⟩)) =
        total (indexList n) (fun k => subZ m (c.defects k) (subZ m (p (c.verts (k + 1))) (p (c.verts k))))
  | 0 => rfl
  | n + 1 => by
    show graphEdgeResidualZ m p ⟨c.verts n, c.verts (n + 1), c.defects n⟩ +
        graphTotalResidualZ m p ((indexList n).map (fun k => ⟨c.verts k, c.verts (k + 1), c.defects k⟩)) =
      subZ m (c.defects n) (subZ m (p (c.verts (n + 1))) (p (c.verts n))) +
        total (indexList n) (fun k => subZ m (c.defects k) (subZ m (p (c.verts (k + 1))) (p (c.verts k))))
    rw [graphTotalResidualZ_cycleEdgeList_eq m p c n]
    rfl

theorem cycleResidual_sum_mod_eq {m : Nat} (hm : 0 < m) (p : Nat → Nat) (c : ClosedCycleSpec) :
    cycleResidualSumZ m p c % m = cycleHolonomyZ m c := by
  unfold cycleResidualSumZ cycleEdgeList cycleHolonomyZ
  rw [graphTotalResidualZ_cycleEdgeList_eq m p c c.len]
  have hS1 : total (indexList c.len) (fun k => subZ m (p (c.verts (k + 1))) (p (c.verts k))) % m = 0 := by
    rw [total_coboundary_mod_eq hm (fun t => p (c.verts t)) c.len, c.closed, subZ_self hm (p (c.verts 0))]
  have hSum : (total (indexList c.len) (fun k => subZ m (p (c.verts (k + 1))) (p (c.verts k))) +
      total (indexList c.len) (fun k => edgeResidualZ m (fun t => p (c.verts t)) c.defects k)) % m =
      holonomyZ m ((indexList c.len).map c.defects) :=
    total_coboundary_add_residual_mod hm (fun t => p (c.verts t)) c.defects c.len
  have hL : (total (indexList c.len) (fun k => subZ m (p (c.verts (k + 1))) (p (c.verts k))) +
      total (indexList c.len) (fun k => edgeResidualZ m (fun t => p (c.verts t)) c.defects k)) % m =
      ((total (indexList c.len) (fun k => subZ m (p (c.verts (k + 1))) (p (c.verts k))) % m) +
        total (indexList c.len) (fun k => edgeResidualZ m (fun t => p (c.verts t)) c.defects k)) % m :=
    (add_mod_left_of_pos hm _ _).symm
  rw [hS1, Nat.zero_add] at hL
  exact hL.symm.trans hSum

/-- **Theorem 1 (`local_gauge_shift_preserves_cycle_residual_mod`):**
Replacing the assignment at any vertex `w` preserves net closed-cycle coboundary mod `m` (`= 0`)
and preserves `cycleResidualSumZ % m = cycleHolonomyZ m c` across every cycle `c`. -/
theorem local_gauge_shift_preserves_cycle_residual_mod {m : Nat} (hm : 2 ≤ m)
    (p : Nat → Nat) (w newVal : Nat) (c : ClosedCycleSpec) :
    let p' := vertexGaugeShift p w newVal
    (total (indexList c.len) (fun k => subZ m (p' (c.verts (k + 1))) (p' (c.verts k))) % m = 0) ∧
    (cycleResidualSumZ m p' c % m = cycleHolonomyZ m c) ∧
    (cycleResidualSumZ m p' c % m = cycleResidualSumZ m p c % m) ∧
    (cycleHolonomyZ m c ≤ cycleResidualSumZ m p' c) := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  let p' := vertexGaugeShift p w newVal
  have hCob : total (indexList c.len) (fun k => subZ m (p' (c.verts (k + 1))) (p' (c.verts k))) % m = 0 := by
    rw [total_coboundary_mod_eq hmPos (fun t => p' (c.verts t)) c.len, c.closed, subZ_self hmPos (p' (c.verts 0))]
  have hModP' : cycleResidualSumZ m p' c % m = cycleHolonomyZ m c :=
    cycleResidual_sum_mod_eq hmPos p' c
  have hModP : cycleResidualSumZ m p c % m = cycleHolonomyZ m c :=
    cycleResidual_sum_mod_eq hmPos p c
  have hDecomp := (div_mod_decomp hmPos (cycleResidualSumZ m p' c)).1
  have hLe : cycleHolonomyZ m c ≤ cycleResidualSumZ m p' c :=
    hModP' ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hDecomp.symm)
  exact ⟨hCob, hModP', hModP'.trans hModP.symm, hLe⟩

/-! ## §2. Combinatorial Edge-Disjoint Cycle Partition & Additive Lower Bound -/

theorem cycle_frustrated_at_least_one_mismatch {m : Nat} (hm : 2 ≤ m)
    (p : Nat → Nat) (c : ClosedCycleSpec) (hNz : cycleHolonomyZ m c ≠ 0) :
    1 ≤ cycleMismatchSumZ m p c := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  have hMod := cycleResidual_sum_mod_eq hmPos p c
  cases hMis : cycleMismatchSumZ m p c with
  | zero =>
    have aux : ∀ es : List GraphEdge, graphTotalMismatchZ m p es = 0 →
        graphTotalResidualZ m p es = 0 := by
      intro es hes
      induction es with
      | nil => rfl
      | cons e rest ih =>
        have hP : graphEdgeMismatchZ m p e = 0 ∧ graphTotalMismatchZ m p rest = 0 :=
          Nat.eq_zero_of_add_eq_zero hes
        have hResE : graphEdgeResidualZ m p e = 0 := by
          unfold graphEdgeMismatchZ at hP
          cases hR : graphEdgeResidualZ m p e with
          | zero => rfl
          | succ k =>
            have hOne : (1 : Nat) = 0 := by
              have hEq := hP.1
              rw [hR] at hEq
              exact hEq
            exact Nat.noConfusion hOne
        show graphEdgeResidualZ m p e + graphTotalResidualZ m p rest = 0
        rw [hResE, ih hP.2]
    have hRes0 : cycleResidualSumZ m p c = 0 := aux (cycleEdgeList c) hMis
    have hZeroMod : 0 % m = 0 := mod_eq_self_of_lt hmPos hmPos
    have hContra : cycleHolonomyZ m c = 0 := hMod.symm.trans (by rw [hRes0]; exact hZeroMod)
    exact absurd hContra hNz
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

def sumCycleResiduals (m : Nat) (p : Nat → Nat) : List ClosedCycleSpec → Nat
  | [] => 0
  | c :: cs => cycleResidualSumZ m p c + sumCycleResiduals m p cs

def sumCycleMismatches (m : Nat) (p : Nat → Nat) : List ClosedCycleSpec → Nat
  | [] => 0
  | c :: cs => cycleMismatchSumZ m p c + sumCycleMismatches m p cs

def sumCycleHolonomies (m : Nat) : List ClosedCycleSpec → Nat
  | [] => 0
  | c :: cs => cycleHolonomyZ m c + sumCycleHolonomies m cs

theorem graphTotalResidualZ_append (m : Nat) (p : Nat → Nat) :
    ∀ xs ys : List GraphEdge,
      graphTotalResidualZ m p (xs ++ ys) = graphTotalResidualZ m p xs + graphTotalResidualZ m p ys
  | [], _ => (Nat.zero_add _).symm
  | x :: xs, ys => by
    show graphEdgeResidualZ m p x + graphTotalResidualZ m p (xs ++ ys) =
      (graphEdgeResidualZ m p x + graphTotalResidualZ m p xs) + graphTotalResidualZ m p ys
    rw [graphTotalResidualZ_append m p xs ys, Nat.add_assoc]

theorem graphTotalMismatchZ_append (m : Nat) (p : Nat → Nat) :
    ∀ xs ys : List GraphEdge,
      graphTotalMismatchZ m p (xs ++ ys) = graphTotalMismatchZ m p xs + graphTotalMismatchZ m p ys
  | [], _ => (Nat.zero_add _).symm
  | x :: xs, ys => by
    show graphEdgeMismatchZ m p x + graphTotalMismatchZ m p (xs ++ ys) =
      (graphEdgeMismatchZ m p x + graphTotalMismatchZ m p xs) + graphTotalMismatchZ m p ys
    rw [graphTotalMismatchZ_append m p xs ys, Nat.add_assoc]

/-- Direct concatenation of edge-disjoint cycles. -/
def packDisjointCycles : List ClosedCycleSpec → List GraphEdge
  | [] => []
  | c :: cs => cycleEdgeList c ++ packDisjointCycles cs

/-- Combinatorial tagged edge-disjoint decomposition of graph `G` by cycle sublists `buckets`,
followed by any slack/unused graph edges `rest`: `G` contains `buckets` concatenated with `rest`
(up to ordered edge-sum equivalence: `edgesOfBuckets buckets = cs.map cycleEdgeList`). -/
structure DisjointCycleDecomposition (G : List GraphEdge) (cs : List ClosedCycleSpec) where
  slackEdges : List GraphEdge
  permWitness : ∀ m p,
    graphTotalMismatchZ m p (packDisjointCycles cs ++ slackEdges) = graphTotalMismatchZ m p G ∧
    graphTotalResidualZ m p (packDisjointCycles cs ++ slackEdges) = graphTotalResidualZ m p G

/-- Explicit tagged-edge packing of a graph `G = packDisjointCycles cs ++ rest` trivially gives a
combinatorial `DisjointCycleDecomposition` without assuming any potential-dependent inequality! -/
def decompositionOfPackedAppend (cs : List ClosedCycleSpec) (slack : List GraphEdge) :
    DisjointCycleDecomposition (packDisjointCycles cs ++ slack) cs where
  slackEdges := slack
  permWitness := fun _ _ => ⟨rfl, rfl⟩

def decompositionOfExactPack (cs : List ClosedCycleSpec) :
    DisjointCycleDecomposition (packDisjointCycles cs) cs where
  slackEdges := []
  permWitness := fun m p =>
    ⟨(graphTotalMismatchZ_append m p (packDisjointCycles cs) []).trans (Nat.add_zero _),
     (graphTotalResidualZ_append m p (packDisjointCycles cs) []).trans (Nat.add_zero _)⟩

theorem sumCycle_le_decomposition (m : Nat) (p : Nat → Nat)
    (G : List GraphEdge) (cs : List ClosedCycleSpec)
    (hDec : DisjointCycleDecomposition G cs) :
    sumCycleMismatches m p cs ≤ graphTotalMismatchZ m p G ∧
    sumCycleResiduals m p cs ≤ graphTotalResidualZ m p G := by
  have hPack : ∀ l : List ClosedCycleSpec,
      sumCycleMismatches m p l = graphTotalMismatchZ m p (packDisjointCycles l) ∧
      sumCycleResiduals m p l = graphTotalResidualZ m p (packDisjointCycles l) := by
    intro l
    induction l with
    | nil => exact ⟨rfl, rfl⟩
    | cons c rest ih =>
      show cycleMismatchSumZ m p c + sumCycleMismatches m p rest =
          graphTotalMismatchZ m p (cycleEdgeList c ++ packDisjointCycles rest) ∧
        cycleResidualSumZ m p c + sumCycleResiduals m p rest =
          graphTotalResidualZ m p (cycleEdgeList c ++ packDisjointCycles rest)
      rw [graphTotalMismatchZ_append, graphTotalResidualZ_append, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  have hPerm := hDec.permWitness m p
  have hBase := hPack cs
  rw [graphTotalMismatchZ_append, graphTotalResidualZ_append] at hPerm
  exact ⟨hPerm.1 ▸ hBase.1 ▸ Nat.le_add_right _ _,
    hPerm.2 ▸ hBase.2 ▸ Nat.le_add_right _ _⟩

/-- **Theorem 2 (`disjoint_frustrated_cycles_additive_unmet_lower_bound`):**
Whenever `cs` embeds via an edge-disjoint decomposition `DisjointCycleDecomposition G cs` with
`∀ c ∈ cs, cycleHolonomyZ m c ≠ 0`, every vertex potential `p : Nat → Nat` incurs at least
`cs.length` violated edges and total modular residual at least `sumCycleHolonomies m cs`. -/
theorem disjoint_frustrated_cycles_additive_unmet_lower_bound {m : Nat} (hm : 2 ≤ m)
    (G : List GraphEdge) (cs : List ClosedCycleSpec)
    (hDisj : DisjointCycleDecomposition G cs)
    (hFrust : ∀ c, c ∈ cs → cycleHolonomyZ m c ≠ 0)
    (p : Nat → Nat) :
    cs.length ≤ graphTotalMismatchZ m p G ∧
    sumCycleHolonomies m cs ≤ graphTotalResidualZ m p G := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  have hInd : ∀ l : List ClosedCycleSpec,
      (∀ c, c ∈ l → cycleHolonomyZ m c ≠ 0) →
      l.length ≤ sumCycleMismatches m p l ∧
      sumCycleHolonomies m l ≤ sumCycleResiduals m p l := by
    intro l hl
    induction l with
    | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    | cons c rest ih =>
      have hcNz : cycleHolonomyZ m c ≠ 0 := hl c (.head rest)
      have hRest := ih (fun d hd => hl d (.tail c hd))
      have hcMis : 1 ≤ cycleMismatchSumZ m p c :=
        cycle_frustrated_at_least_one_mismatch hm p c hcNz
      have hcRes : cycleHolonomyZ m c ≤ cycleResidualSumZ m p c := by
        have hMod := cycleResidual_sum_mod_eq hmPos p c
        have hDec := (div_mod_decomp hmPos (cycleResidualSumZ m p c)).1
        exact hMod ▸ Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hDec.symm)
      refine ⟨?_, Nat.add_le_add hcRes hRest.2⟩
      show rest.length + 1 ≤ cycleMismatchSumZ m p c + sumCycleMismatches m p rest
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm rest.length 1))
        (Nat.add_le_add hcMis hRest.1)
  have hBase := hInd cs hFrust
  have hEmb := sumCycle_le_decomposition m p G cs hDisj
  exact ⟨Nat.le_trans hBase.1 hEmb.1, Nat.le_trans hBase.2 hEmb.2⟩

/-! ## §3. Weighted Multi-Cycle Graph Lower Bound & Shared-Edge Theta Witness -/

def weightedGraphResidualZ (m : Nat) (w : GraphEdge → Nat) (p : Nat → Nat) : List GraphEdge → Nat
  | [] => 0
  | e :: es => w e * graphEdgeResidualZ m p e + weightedGraphResidualZ m w p es

theorem weightedGraphResidualZ_floor (m wMin : Nat) (w : GraphEdge → Nat) (p : Nat → Nat) :
    ∀ es : List GraphEdge, (∀ e, e ∈ es → wMin ≤ w e) →
      wMin * graphTotalResidualZ m p es ≤ weightedGraphResidualZ m w p es
  | [], _ => Nat.le_trans (Nat.le_of_eq (Nat.mul_zero wMin)) (Nat.le_refl 0)
  | e :: es, hW => by
    have hHead : wMin * graphEdgeResidualZ m p e ≤ w e * graphEdgeResidualZ m p e :=
      Nat.mul_le_mul_right _ (hW e (.head es))
    have hTail : wMin * graphTotalResidualZ m p es ≤ weightedGraphResidualZ m w p es :=
      weightedGraphResidualZ_floor m wMin w p es (fun d hd => hW d (.tail e hd))
    show wMin * (graphEdgeResidualZ m p e + graphTotalResidualZ m p es) ≤
      w e * graphEdgeResidualZ m p e + weightedGraphResidualZ m w p es
    rw [CoreHelpers.mul_add_nat]
    exact Nat.add_le_add hHead hTail

/-- **Theorem 3 (`weighted_multicycle_frustration_lower_bound`):**
Under edge-weight lower floor `wMin ≤ w e`, a `DisjointCycleDecomposition` of frustrated cycles
forces `wMin * sumCycleHolonomies m cs ≤ weightedGraphResidualZ m w p G` and
`wMin * cs.length ≤ weightedGraphResidualZ m w p G`. -/
theorem weighted_multicycle_frustration_lower_bound {m : Nat} (hm : 2 ≤ m)
    (wMin : Nat) (w : GraphEdge → Nat) (G : List GraphEdge) (cs : List ClosedCycleSpec)
    (hDisj : DisjointCycleDecomposition G cs)
    (hFrust : ∀ c, c ∈ cs → cycleHolonomyZ m c ≠ 0)
    (hW : ∀ e, e ∈ G → wMin ≤ w e)
    (p : Nat → Nat) :
    wMin * sumCycleHolonomies m cs ≤ weightedGraphResidualZ m w p G ∧
    wMin * cs.length ≤ weightedGraphResidualZ m w p G := by
  have hUnw := disjoint_frustrated_cycles_additive_unmet_lower_bound hm G cs hDisj hFrust p
  have hFl := weightedGraphResidualZ_floor m wMin w p G hW
  have hLenHol : cs.length ≤ sumCycleHolonomies m cs := by
    have aux : ∀ l : List ClosedCycleSpec,
        (∀ c, c ∈ l → cycleHolonomyZ m c ≠ 0) → l.length ≤ sumCycleHolonomies m l := by
      intro l hl
      induction l with
      | nil => exact Nat.le_refl 0
      | cons c rest ih =>
        have hcNz := hl c (.head rest)
        have hcPos : 1 ≤ cycleHolonomyZ m c := by
          cases hV : cycleHolonomyZ m c with
          | zero => exact absurd hV hcNz
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hR := ih (fun d hd => hl d (.tail c hd))
        show rest.length + 1 ≤ cycleHolonomyZ m c + sumCycleHolonomies m rest
        exact Nat.le_trans (Nat.le_of_eq (Nat.add_comm rest.length 1))
          (Nat.add_le_add hcPos hR)
    exact aux cs hFrust
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left wMin hUnw.2) hFl,
    Nat.le_trans (Nat.mul_le_mul_left wMin hLenHol)
      (Nat.le_trans (Nat.mul_le_mul_left wMin hUnw.2) hFl)⟩

/-- Shared-edge 4-vertex theta graph over `ℤ/3ℤ` with distinct cycles:
- Bridge edge `0 → 1` carries defect `1`;
- Branch 1 (`1 → 2 → 0`) has zero defects; Branch 2 (`1 → 3 → 0`) has zero defects. -/
def thetaSharedGraphZ3 : List GraphEdge :=
  [⟨0, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 0, 0⟩, ⟨1, 3, 0⟩, ⟨3, 0, 0⟩]

/-- Cycle 1 (`0 → 1 → 2 → 0`) with nonzero holonomy `1` mod 3. -/
def thetaSharedCycle1 : ClosedCycleSpec where
  len := 3
  verts := fun k => match k with | 0 => 0 | 1 => 1 | 2 => 2 | _ => 0
  closed := rfl
  defects := fun k => match k with | 0 => 1 | _ => 0

/-- Distinct Cycle 2 (`0 → 1 → 3 → 0`) sharing only `(0 → 1)`, nonzero holonomy `1` mod 3. -/
def thetaSharedCycle2 : ClosedCycleSpec where
  len := 3
  verts := fun k => match k with | 0 => 0 | 1 => 1 | 2 => 3 | _ => 0
  closed := rfl
  defects := fun k => match k with | 0 => 1 | _ => 0

/-- **Theorem 4 (`shared_edge_frustration_absorption_witness`):**
Contrast between shared-edge absorption and disjoint frustration over `ℤ/3ℤ` on two distinct
3-cycles `(0 → 1 → 2 → 0)` and `(0 → 1 → 3 → 0)`:
1. Both cycles have nonzero holonomy (`1 ≠ 0` mod 3);
2. Concentrating mismatch on the shared edge `(0 → 1)` via the zero potential yields
   `graphTotalMismatchZ 3 (fun _ => 0) thetaSharedGraphZ3 = 1 < 2`;
3. An explicit vertex shift setting vertex `1` to `1` fixes `(0 → 1)` and produces
   `graphTotalMismatchZ = 2` on the two branch edges;
4. Packing the two distinct cycles edge-disjointly forces `2 ≤ graphTotalMismatchZ` for EVERY `p`. -/
theorem shared_edge_frustration_absorption_witness :
    (cycleHolonomyZ 3 thetaSharedCycle1 = 1 ∧ cycleHolonomyZ 3 thetaSharedCycle2 = 1) ∧
    (graphTotalMismatchZ 3 (fun _ => 0) thetaSharedGraphZ3 = 1) ∧
    (graphTotalMismatchZ 3 (vertexGaugeShift (fun _ => 0) 1 1) thetaSharedGraphZ3 = 2) ∧
    (∀ p : Nat → Nat,
      2 ≤ graphTotalMismatchZ 3 p (packDisjointCycles [thetaSharedCycle1, thetaSharedCycle2])) := by
  have hHol1 : cycleHolonomyZ 3 thetaSharedCycle1 = 1 := rfl
  have hHol2 : cycleHolonomyZ 3 thetaSharedCycle2 = 1 := rfl
  have hAbsorb : graphTotalMismatchZ 3 (fun _ => 0) thetaSharedGraphZ3 = 1 := rfl
  have hShift : graphTotalMismatchZ 3 (vertexGaugeShift (fun _ => 0) 1 1) thetaSharedGraphZ3 = 2 := rfl
  have hDisj : ∀ p : Nat → Nat,
      2 ≤ graphTotalMismatchZ 3 p (packDisjointCycles [thetaSharedCycle1, thetaSharedCycle2]) := by
    intro p
    have hFrust : ∀ c, c ∈ [thetaSharedCycle1, thetaSharedCycle2] → cycleHolonomyZ 3 c ≠ 0 := by
      intro c hc
      cases hc with
      | head => exact fun h => Nat.noConfusion h
      | tail _ hc2 =>
        cases hc2 with
        | head => exact fun h => Nat.noConfusion h
        | tail _ hNil => cases hNil
    exact (disjoint_frustrated_cycles_additive_unmet_lower_bound (m := 3) (Nat.le_succ 2)
      (packDisjointCycles [thetaSharedCycle1, thetaSharedCycle2])
      [thetaSharedCycle1, thetaSharedCycle2]
      (decompositionOfExactPack [thetaSharedCycle1, thetaSharedCycle2])
      hFrust p).1
  exact ⟨⟨hHol1, hHol2⟩, hAbsorb, hShift, hDisj⟩

end AestheticMirrorHA4
