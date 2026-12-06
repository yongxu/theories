/-
Copyright (c) 2026 Theories Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import FaultTolerantShallowQuantum.RHGLatticeL1
import Mathlib.Tactic

/-!
# BGK3 Module 2: 3D Spacetime Syndrome Graph, Circuit-Level Fault Propagation, & Distance `>= d`

Formalizes the 3D Raussendorf-Harrington-Goyal (RHG) spacetime primal and dual cell-complex
syndrome graphs for arbitrary distance `d = m + 1` (odd `d = 2*t + 1`) and proves exact
circuit-level fault-tolerance distance `>= d`:

1. **Cyclic 4-Layer `CZ` Hook-Error Reduction (`rhg_cyclic_cz_all_paulis_single_gcirc_edge`):**
   Exhaustively proves across all `4` cyclic `CZ` layers `{c0, c1, c2, c3}` and all `16` two-qubit
   Pauli operators `(pE, pF) : Pauli1 × Pauli1` that every `CZ` fault's propagated primal error
   reduces modulo the trivial 4-edge plaquette stabilizer to either `0` edges, a single axis edge,
   or a single adjacent-pair diagonal hook edge (`(c2, c3)`) in the circuit-level syndrome graph
   `G_circ`.
2. **3D Spacetime Primal Syndrome Graph `GCircEdge m` (`d = m + 1`):**
   Includes all 9 3D edge orientations (spatial `eX, eY`, timelike measurement-fault `eZ`, and
   6 diagonal `CZ`-hook edges) and proves the exact homological wall-parity conservation identity
   `wallSum_syndromeCount_mod_two` and tight distance `>= d` (`gcirc_homological_distance_ge_d`,
   `gcirc_homological_distance_tight`).
3. **Geometric 3D Plaquette `CZ` Fault Propagation (`RHGPlaquette`, `CircuitFault`,
   `rhg_circuit_level_distance_ge_d`):**
   Each `CZ` fault acts on a geometrically specified 3D plaquette (`plaqXY`, `plaqXZ`, `plaqYZ`)
   whose `(c2, c3)` adjacent edge pair is proved syndrome- and cut-parity-equivalent to its
   diagonal hook edge (`plaq_hook_syndrome_and_cut_equiv`), yielding exact circuit-level distance
   `>= d` across arbitrary prep, cyclic `CZ`, and measurement faults.
4. **Syndrome-Only Minimum-Weight Decoding Below `t = (d - 1) / 2`
   (`rhg_unique_decoding_zero_logical_flip_le_t`):**
   Defines `minWeightSyndromeDecoder` via `Nat.find` (reading only the observable syndrome) and
   proves unique zero-logical-flip recovery for all circuit-level fault weights `<= t`.
5. **Genuine 3D Dual Cell Complex (`DualGCircEdge`, `DualCircuitFault`,
   `rhg_dual_circuit_level_distance_ge_d`, `rhg_dual_unique_decoding_zero_logical_flip_le_t`):**
   Defines the distinct dual 3D complex with rough boundaries at `y = 0` and `y = d` (`y`-cut
   logical operator `dualLogicalFlip`), proves the exact `(x ↔ y)` incidence and cut-slice
   isomorphism onto the primal complex, and derives identical dual distance `>= d` and unique
   decoding below `t`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `UniversalKernel`, zero `lemma`/`private`/`class`/
`instance`, and standard Lean axioms only.
-/

namespace FaultTolerantShallowQuantum

open scoped BigOperators

/-! ## Section 1: Exhaustive Cyclic 4-Layer `CZ` Plaquette Hook-Error Reduction -/

/-- Single-qubit Pauli operator. -/
inductive Pauli1 : Type
  | pI
  | pX
  | pY
  | pZ

/-- Whether a single-qubit Pauli has an `X` component (propagates `Z` through subsequent `CZ` gates). -/
def pauliHasX : Pauli1 → Bool
  | .pI => false
  | .pX => true
  | .pY => true
  | .pZ => false

/-- Whether a single-qubit Pauli has a `Z` component (flips an `X`-basis measurement outcome). -/
def pauliHasZ : Pauli1 → Bool
  | .pI => false
  | .pX => false
  | .pY => true
  | .pZ => true

/-- 4-bit error mask on the 4 primal faces `(c0, c1, c2, c3)` around a primal-edge qubit in cyclic order. -/
abbrev PlaqMask4 := Bool × Bool × Bool × Bool

def xorPlaq4 (a b : PlaqMask4) : PlaqMask4 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2 b.2.2.2)

def notPlaq4 (a : PlaqMask4) : PlaqMask4 :=
  (!a.1, !a.2.1, !a.2.2.1, !a.2.2.2)

/-- Single-face unit mask at cyclic position `k`. -/
def unitPlaq4 : Color4 → PlaqMask4
  | .c0 => (true, false, false, false)
  | .c1 => (false, true, false, false)
  | .c2 => (false, false, true, false)
  | .c3 => (false, false, false, true)

/-- Remaining unexecuted `CZ` neighbors strictly after layer `k` in the cyclic 4-layer schedule. -/
def afterLayerPlaq4 : Color4 → PlaqMask4
  | .c0 => (false, true, true, true)
  | .c1 => (false, false, true, true)
  | .c2 => (false, false, false, true)
  | .c3 => (false, false, false, false)

/-- Raw propagated primal plaquette error from a 2-qubit Pauli fault `(pEdge, pFace)` on a `CZ` gate
    executed in cyclic layer `k`. -/
def rawCZPrimalMask (k : Color4) (pEdge pFace : Pauli1) : PlaqMask4 :=
  let fromEdge := if pauliHasX pEdge then afterLayerPlaq4 k else (false, false, false, false)
  let fromFace := if pauliHasZ pFace then unitPlaq4 k else (false, false, false, false)
  xorPlaq4 fromEdge fromFace

/-- Classification of the mod-plaquette-stabilizer reduced primal error into at most ONE edge
    of the 3D circuit-level syndrome graph `G_circ`. -/
inductive ReducedPlaqEdge : Type
  | noneEdge
  | axis0
  | axis1
  | axis2
  | axis3
  | hookDiag23

/-- Concrete 4-bit mask realized by a `ReducedPlaqEdge`. -/
def reducedPlaqMask : ReducedPlaqEdge → PlaqMask4
  | .noneEdge   => (false, false, false, false)
  | .axis0      => (true,  false, false, false)
  | .axis1      => (false, true,  false, false)
  | .axis2      => (false, false, true,  false)
  | .axis3      => (false, false, false, true)
  | .hookDiag23 => (false, false, true,  true)

/-- Exact mod-plaquette reduction map for any `CZ` fault `(k, pEdge, pFace)`. -/
def reduceCZPrimalFault (k : Color4) (pEdge pFace : Pauli1) : ReducedPlaqEdge :=
  match rawCZPrimalMask k pEdge pFace with
  | (false, false, false, false) => .noneEdge
  | (true,  true,  true,  true)  => .noneEdge
  | (true,  false, false, false) => .axis0
  | (false, true,  true,  true)  => .axis0
  | (false, true,  false, false) => .axis1
  | (true,  false, true,  true)  => .axis1
  | (false, false, true,  false) => .axis2
  | (true,  true,  false, true)  => .axis2
  | (false, false, false, true)  => .axis3
  | (true,  true,  true,  false) => .axis3
  | (false, false, true,  true)  => .hookDiag23
  | (true,  true,  false, false) => .hookDiag23
  | _ => .noneEdge

/-- Homological equivalence modulo the trivial 4-edge plaquette stabilizer `(true, true, true, true)`. -/
def PlaqStabEquiv (a b : PlaqMask4) : Prop :=
  a = b ∨ a = notPlaq4 b

/-- **Exhaustive Cyclic `CZ` Single-Edge Theorem (`rhg_cyclic_cz_all_paulis_single_gcirc_edge`):**
    For EVERY cyclic `CZ` layer `k ∈ {c0, c1, c2, c3}` and EVERY one of the 16 two-qubit Pauli
    errors `(pEdge, pFace)`, the propagated primal error `rawCZPrimalMask k pEdge pFace` is
    stabilizer-equivalent to `reducedPlaqMask (reduceCZPrimalFault k pEdge pFace)` — i.e.,
    **at most ONE single edge** (axis or `(c2, c3)` diagonal hook) of `G_circ`. -/
theorem rhg_cyclic_cz_all_paulis_single_gcirc_edge (k : Color4) (pEdge pFace : Pauli1) :
    PlaqStabEquiv (rawCZPrimalMask k pEdge pFace)
      (reducedPlaqMask (reduceCZPrimalFault k pEdge pFace)) := by
  cases k <;> cases pEdge <;> cases pFace <;>
    first
    | exact Or.inl rfl
    | exact Or.inr rfl

/-! ## Section 2: 3D Spacetime Primal Syndrome Graph `GCircEdge m` (`d = m + 1`) -/

/-- Interior primal syndrome check vertex `(x, y, z)` in the `(m+1) × (m+1) × (m+1)` 3D block:
    `x ∈ Fin m` separates the left rough boundary (`x = 0`) and right rough boundary (`x = m + 1`),
    while `y, z ∈ Fin (m + 1)` span the smooth spatial and timelike foliation directions. -/
abbrev CheckNode (m : Nat) := Fin m × Fin (m + 1) × Fin (m + 1)

/-- All 9 edge types of the 3D spacetime primal circuit-level syndrome graph `G_circ(d)` (`d = m + 1`). -/
inductive GCircEdge (m : Nat) : Type
  | eX      (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin (m + 1))
  | eY      (x : Fin m)       (y : Fin m)       (z : Fin (m + 1))
  | eZ      (x : Fin m)       (y : Fin (m + 1)) (z : Fin m)
  | hXY_pos (x : Fin (m + 1)) (y : Fin m)       (z : Fin (m + 1))
  | hXY_neg (x : Fin (m + 1)) (y : Fin m)       (z : Fin (m + 1))
  | hXZ_pos (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin m)
  | hXZ_neg (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin m)
  | hYZ_pos (x : Fin m)       (y : Fin m)       (z : Fin m)
  | hYZ_neg (x : Fin m)       (y : Fin m)       (z : Fin m)

/-- Helper embeddings `Fin m → Fin (m + 1)` at `i` and `i + 1`. -/
def finCastSucc {m : Nat} (i : Fin m) : Fin (m + 1) :=
  ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def finSucc {m : Nat} (i : Fin m) : Fin (m + 1) :=
  ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- Left interior check endpoint (`none` when anchored on the left rough boundary `x = 0`). -/
def GCircEdge.leftNode {m : Nat} : GCircEdge m → Option (CheckNode m)
  | .eX x y z =>
      if h : 0 < x.val then some (⟨x.val - 1, by omega⟩, y, z) else none
  | .eY x y z => some (x, finCastSucc y, z)
  | .eZ x y z => some (x, y, finCastSucc z)
  | .hXY_pos x y z =>
      if h : 0 < x.val then some (⟨x.val - 1, by omega⟩, finCastSucc y, z) else none
  | .hXY_neg x y z =>
      if h : 0 < x.val then some (⟨x.val - 1, by omega⟩, finSucc y, z) else none
  | .hXZ_pos x y z =>
      if h : 0 < x.val then some (⟨x.val - 1, by omega⟩, y, finCastSucc z) else none
  | .hXZ_neg x y z =>
      if h : 0 < x.val then some (⟨x.val - 1, by omega⟩, y, finSucc z) else none
  | .hYZ_pos x y z => some (x, finCastSucc y, finCastSucc z)
  | .hYZ_neg x y z => some (x, finSucc y, finCastSucc z)

/-- Right interior check endpoint (`none` when anchored on the right rough boundary `x = m + 1`). -/
def GCircEdge.rightNode {m : Nat} : GCircEdge m → Option (CheckNode m)
  | .eX x y z =>
      if h : x.val < m then some (⟨x.val, h⟩, y, z) else none
  | .eY x y z => some (x, finSucc y, z)
  | .eZ x y z => some (x, y, finSucc z)
  | .hXY_pos x y z =>
      if h : x.val < m then some (⟨x.val, h⟩, finSucc y, z) else none
  | .hXY_neg x y z =>
      if h : x.val < m then some (⟨x.val, h⟩, finCastSucc y, z) else none
  | .hXZ_pos x y z =>
      if h : x.val < m then some (⟨x.val, h⟩, y, finSucc z) else none
  | .hXZ_neg x y z =>
      if h : x.val < m then some (⟨x.val, h⟩, y, finCastSucc z) else none
  | .hYZ_pos x y z => some (x, finSucc y, finSucc z)
  | .hYZ_neg x y z => some (x, finCastSucc y, finSucc z)

/-- Unique `x`-cut slice crossed by a primal edge (`none` for edges parallel to the `YZ` plane). -/
def GCircEdge.cutSlice {m : Nat} : GCircEdge m → Option (Fin (m + 1))
  | .eX x _ _      => some x
  | .eY _ _ _      => none
  | .eZ _ _ _      => none
  | .hXY_pos x _ _ => some x
  | .hXY_neg x _ _ => some x
  | .hXZ_pos x _ _ => some x
  | .hXZ_neg x _ _ => some x
  | .hYZ_pos _ _ _ => none
  | .hYZ_neg _ _ _ => none

/-- Incidence multiplicity (`0, 1, 2`) of edge `e` at interior check node `v`. -/
def edgeIncNat {m : Nat} (e : GCircEdge m) (v : CheckNode m) : Nat :=
  (if e.leftNode = some v then 1 else 0) + (if e.rightNode = some v then 1 else 0)

/-- Total incidence count of an edge multiset `E` at check node `v`. -/
def syndromeCount {m : Nat} (E : List (GCircEdge m)) (v : CheckNode m) : Nat :=
  (E.map (fun e => edgeIncNat e v)).sum

/-- Mod-2 syndrome bit at interior check node `v`. -/
def syndromeBit {m : Nat} (E : List (GCircEdge m)) (v : CheckNode m) : Bool :=
  decide (syndromeCount E v % 2 = 1)

/-- Number of edges in `E` crossing the `x`-cut slice `k : Fin (m + 1)`. -/
def cutCount {m : Nat} (E : List (GCircEdge m)) (k : Fin (m + 1)) : Nat :=
  (E.map (fun e => if e.cutSlice = some k then 1 else 0)).sum

/-- Primal logical `Z` flip parity measured on the left rough boundary slice `x = 0`. -/
def primalLogicalFlip {m : Nat} (E : List (GCircEdge m)) : Bool :=
  decide (cutCount E ⟨0, Nat.zero_lt_succ m⟩ % 2 = 1)

/-- Sum of a `Nat`-valued node function across the interior vertical wall `x = x₀`. -/
def wallSum (m : Nat) (x₀ : Fin m) (f : CheckNode m → Nat) : Nat :=
  ∑ y : Fin (m + 1), ∑ z : Fin (m + 1), f (x₀, y, z)

theorem wallSum_add (m : Nat) (x₀ : Fin m) (f g : CheckNode m → Nat) :
    wallSum m x₀ (fun v => f v + g v) = wallSum m x₀ f + wallSum m x₀ g := by
  unfold wallSum
  simp only [Finset.sum_add_distrib]

theorem wallSum_option_eq (m : Nat) (x₀ : Fin m) (opt : Option (CheckNode m)) :
    wallSum m x₀ (fun v => if opt = some v then 1 else 0) =
      match opt with
      | none => 0
      | some u => if u.1 = x₀ then 1 else 0 := by
  cases opt with
  | none =>
    simp [wallSum]
  | some u =>
    rcases u with ⟨ux, uy, uz⟩
    unfold wallSum
    by_cases hx : ux = x₀
    · subst hx
      have hinner (y : Fin (m + 1)) :
          (∑ z : Fin (m + 1),
            if (some (ux, uy, uz) : Option (CheckNode m)) = some (ux, y, z) then 1 else 0) =
          if uy = y then 1 else 0 := by
        by_cases hy : uy = y
        · subst hy
          simp [Finset.sum_ite_eq, Finset.mem_univ]
        · simp [hy]
      simp_rw [hinner]
      simp [Finset.sum_ite_eq, Finset.mem_univ]
    · simp [hx]

theorem crossing_edge_wall_mod_two (m : Nat) (x₀ : Fin m) (x : Fin (m + 1))
    (yl zl yr zr : Fin (m + 1)) :
    (wallSum m x₀ (fun v =>
      if (if h : 0 < x.val then some (⟨x.val - 1, by omega⟩, yl, zl) else none) = some v then 1 else 0) +
     wallSum m x₀ (fun v =>
      if (if h : x.val < m then some (⟨x.val, h⟩, yr, zr) else none) = some v then 1 else 0)) % 2 =
    ((if (some x : Option (Fin (m + 1))) = some (finCastSucc x₀) then 1 else 0) +
     (if (some x : Option (Fin (m + 1))) = some (finSucc x₀) then 1 else 0)) % 2 := by
  rw [wallSum_option_eq, wallSum_option_eq]
  have hL :
      (match (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, yl, zl) : Option (CheckNode m)) else none) with
       | none => 0
       | some u => if u.1 = x₀ then 1 else 0) =
      if (some x : Option (Fin (m + 1))) = some (finSucc x₀) then 1 else 0 := by
    by_cases h0 : 0 < x.val
    · simp only [h0, ↓reduceDIte, Option.some.injEq, Fin.ext_iff, finSucc]
      by_cases hEq : x.val = x₀.val + 1
      · simp [hEq]
      · have h1 : x.val - 1 ≠ x₀.val := by omega
        simp [hEq, h1]
    · simp only [h0, ↓reduceDIte, Option.some.injEq, Fin.ext_iff, finSucc]
      have hne : x.val ≠ x₀.val + 1 := by omega
      simp [hne]
  have hR :
      (match (if h : x.val < m then (some (⟨x.val, h⟩, yr, zr) : Option (CheckNode m)) else none) with
       | none => 0
       | some u => if u.1 = x₀ then 1 else 0) =
      if (some x : Option (Fin (m + 1))) = some (finCastSucc x₀) then 1 else 0 := by
    by_cases hm : x.val < m
    · simp only [hm, ↓reduceDIte, Option.some.injEq, Fin.ext_iff, finCastSucc]
    · simp only [hm, ↓reduceDIte, Option.some.injEq, Fin.ext_iff, finCastSucc]
      have hne : x.val ≠ x₀.val := by
        have hx0 : x₀.val < m := x₀.isLt
        omega
      simp [hne]
  rw [hL, hR, Nat.add_comm]

/-- Single-edge homological wall-parity identity across all 9 edge orientations of `G_circ(d)`. -/
theorem edge_wallSum_mod_two (m : Nat) (x₀ : Fin m) (e : GCircEdge m) :
    wallSum m x₀ (edgeIncNat e) % 2 =
      ((if e.cutSlice = some (finCastSucc x₀) then 1 else 0) +
       (if e.cutSlice = some (finSucc x₀) then 1 else 0)) % 2 := by
  have hsplit : wallSum m x₀ (edgeIncNat e) =
      wallSum m x₀ (fun v => if e.leftNode = some v then 1 else 0) +
      wallSum m x₀ (fun v => if e.rightNode = some v then 1 else 0) :=
    wallSum_add m x₀ (fun v => if e.leftNode = some v then 1 else 0)
      (fun v => if e.rightNode = some v then 1 else 0)
  rw [hsplit]
  cases e with
  | eX x y z => exact crossing_edge_wall_mod_two m x₀ x y z y z
  | hXY_pos x y z => exact crossing_edge_wall_mod_two m x₀ x (finCastSucc y) z (finSucc y) z
  | hXY_neg x y z => exact crossing_edge_wall_mod_two m x₀ x (finSucc y) z (finCastSucc y) z
  | hXZ_pos x y z => exact crossing_edge_wall_mod_two m x₀ x y (finCastSucc z) y (finSucc z)
  | hXZ_neg x y z => exact crossing_edge_wall_mod_two m x₀ x y (finSucc z) y (finCastSucc z)
  | eY x y z =>
    rw [wallSum_option_eq, wallSum_option_eq]
    simp only [GCircEdge.leftNode, GCircEdge.rightNode, GCircEdge.cutSlice]
    by_cases hx : x = x₀ <;> simp [hx]
  | eZ x y z =>
    rw [wallSum_option_eq, wallSum_option_eq]
    simp only [GCircEdge.leftNode, GCircEdge.rightNode, GCircEdge.cutSlice]
    by_cases hx : x = x₀ <;> simp [hx]
  | hYZ_pos x y z =>
    rw [wallSum_option_eq, wallSum_option_eq]
    simp only [GCircEdge.leftNode, GCircEdge.rightNode, GCircEdge.cutSlice]
    by_cases hx : x = x₀ <;> simp [hx]
  | hYZ_neg x y z =>
    rw [wallSum_option_eq, wallSum_option_eq]
    simp only [GCircEdge.leftNode, GCircEdge.rightNode, GCircEdge.cutSlice]
    by_cases hx : x = x₀ <;> simp [hx]

/-- **3D Spacetime Homological Wall-Parity Identity (`wallSum_syndromeCount_mod_two`):**
    For EVERY finite chain `E : List (GCircEdge m)` and EVERY interior wall `x₀ : Fin m`,
    the mod-2 sum of all check syndromes on wall `x₀` equals the mod-2 change in `x`-cut parity
    from slice `x₀` to slice `x₀ + 1`. -/
theorem wallSum_syndromeCount_mod_two (m : Nat) (x₀ : Fin m) :
    ∀ (E : List (GCircEdge m)),
      wallSum m x₀ (syndromeCount E) % 2 =
        (cutCount E (finCastSucc x₀) + cutCount E (finSucc x₀)) % 2
  | [] => by
    simp [wallSum, syndromeCount, cutCount]
  | e :: rest => by
    have hsyn : syndromeCount (e :: rest) = fun v => edgeIncNat e v + syndromeCount rest v := by
      funext v
      simp [syndromeCount]
    have hcut0 : cutCount (e :: rest) (finCastSucc x₀) =
        (if e.cutSlice = some (finCastSucc x₀) then 1 else 0) + cutCount rest (finCastSucc x₀) := by
      simp [cutCount]
    have hcut1 : cutCount (e :: rest) (finSucc x₀) =
        (if e.cutSlice = some (finSucc x₀) then 1 else 0) + cutCount rest (finSucc x₀) := by
      simp [cutCount]
    rw [hsyn, wallSum_add, hcut0, hcut1]
    have he := edge_wallSum_mod_two m x₀ e
    have ih := wallSum_syndromeCount_mod_two m x₀ rest
    omega

theorem finset_sum_mod_two_eq_zero {α : Type} (s : Finset α) (f : α → Nat)
    (h : ∀ a ∈ s, f a % 2 = 0) : (∑ a ∈ s, f a) % 2 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : f a % 2 = 0 := h a (Finset.mem_insert_self a t)
    have h2 : (∑ x ∈ t, f x) % 2 = 0 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

/-- Whenever `E` has zero syndrome at every interior check node, all `d = m + 1` `x`-cuts carry
    identical mod-2 parity. -/
theorem zero_syndrome_cutCount_const (m : Nat) (E : List (GCircEdge m))
    (hsyn : ∀ v : CheckNode m, syndromeBit E v = false) :
    ∀ k : Fin (m + 1), cutCount E k % 2 = cutCount E ⟨0, Nat.zero_lt_succ m⟩ % 2 := by
  have heven (v : CheckNode m) : syndromeCount E v % 2 = 0 := by
    have hv := hsyn v
    simp only [syndromeBit, decide_eq_false_iff_not] at hv
    omega
  have hstep (j : Nat) (hj : j < m) :
      cutCount E ⟨j + 1, Nat.succ_lt_succ hj⟩ % 2 =
        cutCount E ⟨j, Nat.lt_succ_of_lt hj⟩ % 2 := by
    let x₀ : Fin m := ⟨j, hj⟩
    have hwall : wallSum m x₀ (syndromeCount E) % 2 = 0 := by
      unfold wallSum
      apply finset_sum_mod_two_eq_zero
      intro y _
      apply finset_sum_mod_two_eq_zero
      intro z _
      exact heven (x₀, y, z)
    have hid := wallSum_syndromeCount_mod_two m x₀ E
    rw [hwall] at hid
    change 0 = (cutCount E ⟨j, Nat.lt_succ_of_lt hj⟩ + cutCount E ⟨j + 1, Nat.succ_lt_succ hj⟩) % 2 at hid
    omega
  intro k
  rcases k with ⟨kv, hkv⟩
  induction kv with
  | zero => rfl
  | succ j ih =>
    have hjm : j < m := by omega
    rw [hstep j hjm]
    exact ih (Nat.lt_succ_of_lt hjm)

theorem sum_cutCount_le_length (m : Nat) :
    ∀ (E : List (GCircEdge m)), (∑ k : Fin (m + 1), cutCount E k) ≤ E.length
  | [] => by
    simp [cutCount]
  | e :: rest => by
    have hstep (k : Fin (m + 1)) :
        cutCount (e :: rest) k = (if e.cutSlice = some k then 1 else 0) + cutCount rest k := by
      simp [cutCount]
    simp_rw [hstep, Finset.sum_add_distrib]
    have hsingle : (∑ k : Fin (m + 1), if e.cutSlice = some k then 1 else 0) ≤ 1 := by
      cases hs : e.cutSlice with
      | none => simp
      | some s =>
        simp [Finset.sum_ite_eq, Finset.mem_univ]
    have ih := sum_cutCount_le_length m rest
    simp only [List.length_cons]
    omega

/-- **Minimum-Weight Homological Error-Chain Distance `>= d` (`gcirc_homological_distance_ge_d`):**
    Every zero-syndrome chain `E : List (GCircEdge m)` inducing a nontrivial primal logical flip
    has length at least `d = m + 1` (across all spatial, timelike, and diagonal `CZ`-hook edges). -/
theorem gcirc_homological_distance_ge_d (m : Nat) (E : List (GCircEdge m))
    (hsyn : ∀ v : CheckNode m, syndromeBit E v = false)
    (hflip : primalLogicalFlip E = true) :
    m + 1 ≤ E.length := by
  have h0 : cutCount E ⟨0, Nat.zero_lt_succ m⟩ % 2 = 1 := by
    simpa [primalLogicalFlip] using hflip
  have hge1 : ∀ k : Fin (m + 1), 1 ≤ cutCount E k := by
    intro k
    have hk := zero_syndrome_cutCount_const m E hsyn k
    omega
  have hsum : m + 1 ≤ ∑ k : Fin (m + 1), cutCount E k := by
    have h1 : (∑ _ : Fin (m + 1), (1 : Nat)) ≤ ∑ k : Fin (m + 1), cutCount E k :=
      Finset.sum_le_sum (fun k _ => hge1 k)
    simpa using h1
  exact Nat.le_trans hsum (sum_cutCount_le_length m E)

/-- Straight horizontal `x`-axis logical chain of exact weight `d = m + 1`. -/
def straightLogicalChain (m : Nat) : List (GCircEdge m) :=
  (List.finRange (m + 1)).map
    (fun x => GCircEdge.eX x ⟨0, Nat.zero_lt_succ m⟩ ⟨0, Nat.zero_lt_succ m⟩)

theorem list_sum_map_zero {α : Type} : ∀ (xs : List α), (xs.map (fun _ => (0 : Nat))).sum = 0
  | [] => rfl
  | _ :: rest => by
    simp only [List.map_cons, List.sum_cons, Nat.zero_add]
    exact list_sum_map_zero rest

theorem list_sum_map_finRange_ite_eq : ∀ (n : Nat) (a : Fin n),
    ((List.finRange n).map (fun x : Fin n => if x = a then 1 else 0)).sum = 1
  | 0, a => Fin.elim0 a
  | n + 1, ⟨av, hav⟩ => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    cases av with
    | zero =>
      have hhead : (if (0 : Fin (n + 1)) = ⟨0, hav⟩ then (1 : Nat) else 0) = 1 := by
        simp
      have hrest :
          ((List.finRange n).map ((fun x : Fin (n + 1) => if x = ⟨0, hav⟩ then (1 : Nat) else 0) ∘ Fin.succ)) =
            (List.finRange n).map (fun _ => (0 : Nat)) := by
        apply List.map_congr_left
        intro x _
        simp only [Function.comp_def, Fin.ext_iff, Fin.val_succ]
        exact if_neg (Nat.succ_ne_zero x.val)
      rw [hhead, hrest, list_sum_map_zero]
    | succ k =>
      have hhead : (if (0 : Fin (n + 1)) = ⟨k + 1, hav⟩ then (1 : Nat) else 0) = 0 := by
        simp [Fin.ext_iff]
      have hk : k < n := Nat.lt_of_succ_lt_succ hav
      have hrest :
          ((List.finRange n).map ((fun x : Fin (n + 1) => if x = ⟨k + 1, hav⟩ then (1 : Nat) else 0) ∘ Fin.succ)) =
            (List.finRange n).map (fun x : Fin n => if x = ⟨k, hk⟩ then (1 : Nat) else 0) := by
        congr 1
        funext x
        simp only [Function.comp_def, Fin.ext_iff, Fin.val_succ, Nat.succ.injEq]
      rw [hhead, Nat.zero_add, hrest]
      exact list_sum_map_finRange_ite_eq n ⟨k, hk⟩

/-- Tightness: `straightLogicalChain m` has exact length `d = m + 1`, zero interior syndrome,
    and nontrivial logical flip `true`. -/
theorem gcirc_homological_distance_tight (m : Nat) :
    (straightLogicalChain m).length = m + 1 ∧
    (∀ v : CheckNode m, syndromeBit (straightLogicalChain m) v = false) ∧
    primalLogicalFlip (straightLogicalChain m) = true := by
  refine ⟨by simp [straightLogicalChain], ?_, ?_⟩
  · intro v
    rcases v with ⟨vx, vy, vz⟩
    simp only [syndromeBit, decide_eq_false_iff_not, syndromeCount, straightLogicalChain,
      List.map_map, Function.comp_def, edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
    let z0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    by_cases hyz : vy = z0 ∧ vz = z0
    · rcases hyz with ⟨rfl, rfl⟩
      have hterm (x : Fin (m + 1)) :
          ((if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
              some (vx, z0, z0) then 1 else 0) +
           (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
              some (vx, z0, z0) then 1 else 0)) =
          (if x = finSucc vx then 1 else 0) + (if x = finCastSucc vx then 1 else 0) := by
        have hL :
            (if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, z0, z0) then 1 else 0) =
            (if x = finSucc vx then 1 else 0) := by
          by_cases h0 : 0 < x.val
          · simp only [h0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true, Fin.ext_iff, finSucc]
            by_cases hEq : x.val = vx.val + 1
            · simp [hEq]
            · have h1 : x.val - 1 ≠ vx.val := by omega
              simp [hEq, h1]
          · simp only [h0, ↓reduceDIte, Fin.ext_iff, finSucc]
            have hne : x.val ≠ vx.val + 1 := by omega
            simp [hne]
        have hR :
            (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, z0, z0) then 1 else 0) =
            (if x = finCastSucc vx then 1 else 0) := by
          by_cases hm : x.val < m
          · simp only [hm, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true, Fin.ext_iff, finCastSucc]
          · simp only [hm, ↓reduceDIte, Fin.ext_iff, finCastSucc]
            have hne : x.val ≠ vx.val := by
              have hvx : vx.val < m := vx.isLt
              omega
            simp [hne]
        rw [hL, hR]
      have hmap :
          ((List.finRange (m + 1)).map fun x =>
            (if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, z0, z0) then 1 else 0) +
            (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, z0, z0) then 1 else 0)) =
          ((List.finRange (m + 1)).map fun x =>
            (if x = finSucc vx then 1 else 0) + (if x = finCastSucc vx then 1 else 0)) :=
        List.map_congr_left (fun x _ => hterm x)
      change (((List.finRange (m + 1)).map fun x =>
            (if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, z0, z0) then 1 else 0) +
            (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, z0, z0) then 1 else 0)).sum % 2 ≠ 1)
      rw [hmap]
      have hsum :
          ((List.finRange (m + 1)).map fun x =>
            (if x = finSucc vx then 1 else 0) + (if x = finCastSucc vx then 1 else 0)).sum = 2 := by
        have hadd : ∀ xs : List (Fin (m + 1)),
            (xs.map fun x => (if x = finSucc vx then 1 else 0) + (if x = finCastSucc vx then 1 else 0)).sum =
            (xs.map fun x => if x = finSucc vx then 1 else 0).sum +
            (xs.map fun x => if x = finCastSucc vx then 1 else 0).sum := by
          intro xs
          induction xs with
          | nil => rfl
          | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; omega
        rw [hadd, list_sum_map_finRange_ite_eq, list_sum_map_finRange_ite_eq]
      rw [hsum]
      omega
    · have hzero (x : Fin (m + 1)) :
          edgeIncNat (GCircEdge.eX x z0 z0) (vx, vy, vz) = 0 := by
        simp only [edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
        have hL0 :
            (if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
              some (vx, vy, vz) then 1 else 0) = 0 := by
          by_cases h0 : 0 < x.val
          · rw [dif_pos h0]
            apply if_neg
            intro hEq
            have hp := Option.some.inj hEq
            exact hyz ⟨(Prod.mk.inj (Prod.mk.inj hp).2).1.symm, (Prod.mk.inj (Prod.mk.inj hp).2).2.symm⟩
          · rw [dif_neg h0]
            exact if_neg (by intro hEq; cases hEq)
        have hR0 :
            (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
              some (vx, vy, vz) then 1 else 0) = 0 := by
          by_cases hm : x.val < m
          · rw [dif_pos hm]
            apply if_neg
            intro hEq
            have hp := Option.some.inj hEq
            exact hyz ⟨(Prod.mk.inj (Prod.mk.inj hp).2).1.symm, (Prod.mk.inj (Prod.mk.inj hp).2).2.symm⟩
          · rw [dif_neg hm]
            exact if_neg (by intro hEq; cases hEq)
        exact Nat.add_eq_zero_iff.mpr ⟨hL0, hR0⟩
      have hmap0 :
          ((List.finRange (m + 1)).map fun x =>
            (if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, vy, vz) then 1 else 0) +
            (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, vy, vz) then 1 else 0)) =
          (List.finRange (m + 1)).map (fun _ => (0 : Nat)) :=
        List.map_congr_left (fun x _ => hzero x)
      change (((List.finRange (m + 1)).map fun x =>
            (if (if h : 0 < x.val then (some (⟨x.val - 1, by omega⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, vy, vz) then 1 else 0) +
            (if (if h : x.val < m then (some (⟨x.val, h⟩, z0, z0) : Option (CheckNode m)) else none) =
                some (vx, vy, vz) then 1 else 0)).sum % 2 ≠ 1)
      rw [hmap0, list_sum_map_zero]
      omega
  · simp only [primalLogicalFlip, cutCount, straightLogicalChain, List.map_map, Function.comp_def,
      GCircEdge.cutSlice, Option.some.injEq]
    rw [list_sum_map_finRange_ite_eq]
    decide

/-! ## Section 3: Geometric 3D Plaquette `CZ` Fault Propagation & Unique Decoding (`≤ t`) -/

/-- Geometric 3D cubic plaquette in the primal RHG cell complex (`XY`, `XZ`, or `YZ` plane),
    fixing all 4 boundary edges and the adjacent `(c2, c3)` diagonal hook edge by coordinates. -/
inductive RHGPlaquette (m : Nat) : Type
  | plaqXY (x : Fin (m + 1)) (y : Fin m) (z : Fin (m + 1))
  | plaqXZ (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin m)
  | plaqYZ (x : Fin m)       (y : Fin m) (z : Fin m)

/-- The 4 cyclic boundary edges `(c0, c1, c2, c3)` and adjacent `(c2, c3)` diagonal hook edge
    geometrically determined by an `RHGPlaquette m`. -/
def RHGPlaquette.edge0 {m : Nat} : RHGPlaquette m → Option (GCircEdge m)
  | .plaqXY x y z => some (.eX x (finCastSucc y) z)
  | .plaqXZ x y z => some (.eX x y (finCastSucc z))
  | .plaqYZ x y z => some (.eY x y (finCastSucc z))

def RHGPlaquette.edge1 {m : Nat} : RHGPlaquette m → Option (GCircEdge m)
  | .plaqXY x y z => if h : x.val < m then some (.eY ⟨x.val, h⟩ y z) else none
  | .plaqXZ x y z => if h : x.val < m then some (.eZ ⟨x.val, h⟩ y z) else none
  | .plaqYZ x y z => some (.eZ x (finSucc y) z)

def RHGPlaquette.edge2 {m : Nat} : RHGPlaquette m → Option (GCircEdge m)
  | .plaqXY x y z => some (.eX x (finSucc y) z)
  | .plaqXZ x y z => some (.eX x y (finSucc z))
  | .plaqYZ x y z => some (.eY x y (finSucc z))

def RHGPlaquette.edge3 {m : Nat} : RHGPlaquette m → Option (GCircEdge m)
  | .plaqXY x y z => if h : 0 < x.val then some (.eY ⟨x.val - 1, by omega⟩ y z) else none
  | .plaqXZ x y z => if h : 0 < x.val then some (.eZ ⟨x.val - 1, by omega⟩ y z) else none
  | .plaqYZ x y z => some (.eZ x (finCastSucc y) z)

def RHGPlaquette.diag23 {m : Nat} : RHGPlaquette m → Option (GCircEdge m)
  | .plaqXY x y z => some (.hXY_pos x y z)
  | .plaqXZ x y z => some (.hXZ_pos x y z)
  | .plaqYZ x y z => some (.hYZ_pos x y z)

/-- Exact geometric verification that on every 3D plaquette `plaq` (across `XY`, `XZ`, `YZ`),
    the adjacent `(c2, c3)` hook edge pair `edge2 ++ edge3` has the **exact same syndrome AND
    `x`-cut parity** as the single diagonal edge `diag23`. -/
theorem plaq_hook_syndrome_and_cut_equiv {m : Nat} (plaq : RHGPlaquette m) :
    let pair := [plaq.edge2, plaq.edge3].filterMap id
    let diag := [plaq.diag23].filterMap id
    (∀ v : CheckNode m, syndromeBit pair v = syndromeBit diag v) ∧
    (∀ k : Fin (m + 1), cutCount pair k % 2 = cutCount diag k % 2) := by
  cases plaq with
  | plaqXY x y z =>
    constructor
    · intro v
      by_cases h0 : 0 < x.val
      · simp only [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23, h0, ↓reduceDIte,
          List.filterMap_cons, List.filterMap_nil, id_eq, syndromeBit, syndromeCount,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
        have hmod (a₁ a₂ b₁ b₂ c₁ c₂ : Nat) (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
            ((a₁ + b₁) + (c₁ + a₂)) % 2 = (c₂ + b₂) % 2 := by omega
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact iff_of_eq (congrArg (· = 1) (hmod _ _ _ _ _ _
          (by split_ifs <;> rfl)
          (by split_ifs <;> rfl)
          (by split_ifs <;> rfl)))
      · simp only [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23, h0, ↓reduceDIte,
          List.filterMap_cons, List.filterMap_nil, id_eq, syndromeBit, syndromeCount,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
        rfl
    · intro k
      by_cases h0 : 0 < x.val <;>
        simp [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23, h0,
          cutCount, GCircEdge.cutSlice]
  | plaqXZ x y z =>
    constructor
    · intro v
      by_cases h0 : 0 < x.val
      · simp only [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23, h0, ↓reduceDIte,
          List.filterMap_cons, List.filterMap_nil, id_eq, syndromeBit, syndromeCount,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
        have hmod (a₁ a₂ b₁ b₂ c₁ c₂ : Nat) (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
            ((a₁ + b₁) + (c₁ + a₂)) % 2 = (c₂ + b₂) % 2 := by omega
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        exact iff_of_eq (congrArg (· = 1) (hmod _ _ _ _ _ _
          (by split_ifs <;> rfl)
          (by split_ifs <;> rfl)
          (by split_ifs <;> rfl)))
      · simp only [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23, h0, ↓reduceDIte,
          List.filterMap_cons, List.filterMap_nil, id_eq, syndromeBit, syndromeCount,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
          edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
        rfl
    · intro k
      by_cases h0 : 0 < x.val <;>
        simp [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23, h0,
          cutCount, GCircEdge.cutSlice]
  | plaqYZ x y z =>
    constructor
    · intro v
      simp only [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23,
        List.filterMap_cons, List.filterMap_nil, id_eq, syndromeBit, syndromeCount,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        edgeIncNat, GCircEdge.leftNode, GCircEdge.rightNode]
      have hmod (a₁ a₂ b₁ b₂ c₁ c₂ : Nat) (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
          ((a₁ + b₁) + (c₁ + a₂)) % 2 = (c₂ + b₂) % 2 := by omega
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact iff_of_eq (congrArg (· = 1) (hmod _ _ _ _ _ _
        (by split_ifs <;> rfl)
        (by split_ifs <;> rfl)
        (by split_ifs <;> rfl)))
    · intro k
      simp [RHGPlaquette.edge2, RHGPlaquette.edge3, RHGPlaquette.diag23,
        cutCount, GCircEdge.cutSlice]

/-- A single circuit-level fault event in the 6-layer 3D RHG protocol:
    - `prepZ`: `|+⟩` preparation `Z` fault on an axis qubit
    - `measX`: single-qubit `X`-basis measurement fault
    - `czFault`: arbitrary 2-qubit Pauli fault `(pEdge, pFace)` on a `CZ` gate in cyclic layer `k`
      acting on a geometrically specified 3D plaquette `plaq : RHGPlaquette m`. -/
inductive CircuitFault (m : Nat) : Type
  | prepZ (e : GCircEdge m)
  | measX (e : GCircEdge m)
  | czFault (k : Color4) (pEdge pFace : Pauli1) (plaq : RHGPlaquette m)

/-- Exact circuit-level propagation of a single fault to at most ONE edge of `G_circ(d)`,
    geometrically justified by `rhg_cyclic_cz_all_paulis_single_gcirc_edge` and
    `plaq_hook_syndrome_and_cut_equiv`. -/
def propagateCircuitFault {m : Nat} : CircuitFault m → Option (GCircEdge m)
  | .prepZ e => some e
  | .measX e => some e
  | .czFault k pEdge pFace plaq =>
      match reduceCZPrimalFault k pEdge pFace with
      | .noneEdge   => none
      | .axis0      => plaq.edge0
      | .axis1      => plaq.edge1
      | .axis2      => plaq.edge2
      | .axis3      => plaq.edge3
      | .hookDiag23 => plaq.diag23

/-- Propagate a circuit-level fault pattern `F : List (CircuitFault m)` into `G_circ(d)`. -/
def propagateCircuitPattern {m : Nat} (F : List (CircuitFault m)) : List (GCircEdge m) :=
  F.filterMap propagateCircuitFault

theorem propagateCircuitPattern_length_le {m : Nat} :
    ∀ (F : List (CircuitFault m)), (propagateCircuitPattern F).length ≤ F.length
  | [] => Nat.le_refl 0
  | f :: rest => by
    unfold propagateCircuitPattern
    cases hf : propagateCircuitFault f with
    | none =>
      simp only [List.filterMap_cons, hf, List.length_cons]
      exact Nat.le_succ_of_le (propagateCircuitPattern_length_le rest)
    | some _ =>
      simp only [List.filterMap_cons, hf, List.length_cons]
      exact Nat.succ_le_succ (propagateCircuitPattern_length_le rest)

theorem syndromeCount_append {m : Nat} (E₁ E₂ : List (GCircEdge m)) (v : CheckNode m) :
    syndromeCount (E₁ ++ E₂) v = syndromeCount E₁ v + syndromeCount E₂ v := by
  simp [syndromeCount]

theorem cutCount_append {m : Nat} (E₁ E₂ : List (GCircEdge m)) (k : Fin (m + 1)) :
    cutCount (E₁ ++ E₂) k = cutCount E₁ k + cutCount E₂ k := by
  simp [cutCount]

/-- **Circuit-Level Homological Distance `>= d` (`rhg_circuit_level_distance_ge_d`):**
    Any circuit-level fault pattern `F` (combining prep, 4-layer cyclic `CZ`, and single-qubit
    measurement faults) that leaves zero primal syndrome while flipping the primal logical bit
    must contain at least `d = m + 1` physical circuit faults. -/
theorem rhg_circuit_level_distance_ge_d (m : Nat) (F : List (CircuitFault m))
    (hsyn : ∀ v : CheckNode m, syndromeBit (propagateCircuitPattern F) v = false)
    (hflip : primalLogicalFlip (propagateCircuitPattern F) = true) :
    m + 1 ≤ F.length :=
  Nat.le_trans
    (gcirc_homological_distance_ge_d m (propagateCircuitPattern F) hsyn hflip)
    (propagateCircuitPattern_length_le F)

/-- Two fault patterns of weight `<= t` (`2 * t + 1 <= m + 1`) producing identical syndromes
    necessarily induce identical primal logical flips. -/
theorem rhg_same_syndrome_le_t_same_logical (m t : Nat) (hd : 2 * t + 1 ≤ m + 1)
    (F₁ F₂ : List (CircuitFault m))
    (hw₁ : F₁.length ≤ t) (hw₂ : F₂.length ≤ t)
    (hsyn : ∀ v : CheckNode m,
      syndromeBit (propagateCircuitPattern F₁) v = syndromeBit (propagateCircuitPattern F₂) v) :
    primalLogicalFlip (propagateCircuitPattern F₁) =
      primalLogicalFlip (propagateCircuitPattern F₂) := by
  let E₁ := propagateCircuitPattern F₁
  let E₂ := propagateCircuitPattern F₂
  let E := E₁ ++ E₂
  have hsyn0 : ∀ v : CheckNode m, syndromeBit E v = false := by
    intro v
    have hv : syndromeCount E₁ v % 2 = 1 ↔ syndromeCount E₂ v % 2 = 1 := by
      have hv0 := hsyn v
      simpa only [E₁, E₂, syndromeBit, decide_eq_decide] using hv0
    simp only [E, syndromeBit, syndromeCount_append, decide_eq_false_iff_not]
    omega
  have hlen : E.length < m + 1 := by
    have h1 := propagateCircuitPattern_length_le F₁
    have h2 := propagateCircuitPattern_length_le F₂
    simp only [E, E₁, E₂, List.length_append]
    omega
  have hnoflip : primalLogicalFlip E = false := by
    cases hfl : primalLogicalFlip E with
    | false => rfl
    | true =>
      have hge := gcirc_homological_distance_ge_d m E hsyn0 hfl
      omega
  simp only [E, E₁, E₂, primalLogicalFlip, cutCount_append, decide_eq_false_iff_not] at hnoflip
  simp only [primalLogicalFlip, decide_eq_decide]
  omega

/-- Realizability of syndrome `s` by a circuit-level fault pattern of weight `n`. -/
def HasMatchingCircuitFault {m : Nat} (s : CheckNode m → Bool) (n : Nat) : Prop :=
  ∃ F' : List (CircuitFault m),
    F'.length = n ∧ ∀ v, syndromeBit (propagateCircuitPattern F') v = s v

open scoped Classical in
/-- Syndrome-only minimum-weight circuit-level decoder via `Nat.find` (classical):
    reads ONLY the observable 3D spacetime syndrome `s` (never peeking at the true fault pattern)
    and returns a matching circuit-level fault pattern of globally minimum weight. -/
noncomputable def minWeightSyndromeDecoder {m : Nat} (s : CheckNode m → Bool)
    (hex : ∃ n, HasMatchingCircuitFault s n) : List (CircuitFault m) :=
  Classical.choose (Nat.find_spec hex)

theorem minWeightSyndromeDecoder_spec {m : Nat} (s : CheckNode m → Bool)
    (hex : ∃ n, HasMatchingCircuitFault s n) :
    (∀ v, syndromeBit (propagateCircuitPattern (minWeightSyndromeDecoder s hex)) v = s v) ∧
    (∀ F' : List (CircuitFault m),
      (∀ v, syndromeBit (propagateCircuitPattern F') v = s v) →
      (minWeightSyndromeDecoder s hex).length ≤ F'.length) := by
  classical
  have hspec := Classical.choose_spec (Nat.find_spec hex)
  refine ⟨hspec.2, fun F' hF' => ?_⟩
  have hmin : Nat.find hex ≤ F'.length := Nat.find_min' hex ⟨F', rfl, hF'⟩
  have hlen : (minWeightSyndromeDecoder s hex).length = Nat.find hex := hspec.1
  omega

/-- Convenience wrapper invoking the syndrome-only decoder on the syndrome observed from `F_true`. -/
noncomputable def minWeightCircuitDecoder {m : Nat} (F_true : List (CircuitFault m)) :
    List (CircuitFault m) :=
  minWeightSyndromeDecoder (syndromeBit (propagateCircuitPattern F_true))
    ⟨F_true.length, F_true, rfl, fun _ => rfl⟩

/-- **Unique Zero-Logical-Flip Circuit Decoding Below `t = (d - 1) / 2`
    (`rhg_unique_decoding_zero_logical_flip_le_t`):**
    For every distance `d = m + 1`, every `t` with `2 * t + 1 ≤ d`, and every circuit-level fault
    pattern `F` of weight `F.length ≤ t`:
    1. `F_dec := minWeightCircuitDecoder F` (computed solely from `F`'s syndrome) has weight `≤ F.length ≤ t`,
    2. `F_dec` exactly matches `F`'s 3D spacetime syndrome,
    3. `F_dec` recovers the exact logical flip of `F` (zero residual logical flip), and
    4. Any other matching fault pattern `F'` of weight `≤ t` yields the exact same logical flip. -/
theorem rhg_unique_decoding_zero_logical_flip_le_t (m t : Nat) (hd : 2 * t + 1 ≤ m + 1)
    (F : List (CircuitFault m)) (hw : F.length ≤ t) :
    let F_dec := minWeightCircuitDecoder F
    F_dec.length ≤ F.length ∧
    (∀ v : CheckNode m,
      syndromeBit (propagateCircuitPattern F_dec) v = syndromeBit (propagateCircuitPattern F) v) ∧
    primalLogicalFlip (propagateCircuitPattern F_dec) =
      primalLogicalFlip (propagateCircuitPattern F) ∧
    primalLogicalFlip (propagateCircuitPattern F ++ propagateCircuitPattern F_dec) = false ∧
    (∀ F' : List (CircuitFault m), F'.length ≤ t →
      (∀ v : CheckNode m,
        syndromeBit (propagateCircuitPattern F') v = syndromeBit (propagateCircuitPattern F) v) →
      primalLogicalFlip (propagateCircuitPattern F') =
        primalLogicalFlip (propagateCircuitPattern F_dec)) := by
  have hdec := minWeightSyndromeDecoder_spec (syndromeBit (propagateCircuitPattern F))
    ⟨F.length, F, rfl, fun _ => rfl⟩
  have hsyn : ∀ v : CheckNode m,
      syndromeBit (propagateCircuitPattern (minWeightCircuitDecoder F)) v =
        syndromeBit (propagateCircuitPattern F) v := hdec.1
  have hlen : (minWeightCircuitDecoder F).length ≤ F.length :=
    hdec.2 F (fun _ => rfl)
  have hflip : primalLogicalFlip (propagateCircuitPattern (minWeightCircuitDecoder F)) =
      primalLogicalFlip (propagateCircuitPattern F) :=
    rhg_same_syndrome_le_t_same_logical m t hd (minWeightCircuitDecoder F) F
      (Nat.le_trans hlen hw) hw hsyn
  have hres : primalLogicalFlip (propagateCircuitPattern F ++ propagateCircuitPattern (minWeightCircuitDecoder F)) = false := by
    have hiff :
        cutCount (propagateCircuitPattern (minWeightCircuitDecoder F)) ⟨0, Nat.zero_lt_succ m⟩ % 2 = 1 ↔
        cutCount (propagateCircuitPattern F) ⟨0, Nat.zero_lt_succ m⟩ % 2 = 1 := by
      simpa only [primalLogicalFlip, decide_eq_decide] using hflip
    simp only [primalLogicalFlip, cutCount_append, decide_eq_false_iff_not]
    omega
  refine ⟨hlen, hsyn, hflip, hres, ?_⟩
  intro F' hw' hsyn'
  have heq1 := rhg_same_syndrome_le_t_same_logical m t hd F' F hw' hw hsyn'
  exact heq1.trans hflip.symm

/-! ## Section 4: Genuine 3D Dual Cell Complex (`y`-Cut Distance `>= d` & Decoding) -/

/-- Dual interior check node `(x, y, z)` where `y ∈ Fin m` separates the dual rough boundaries
    (`y = 0` and `y = m + 1`) and `x, z ∈ Fin (m + 1)` span the dual smooth boundaries. -/
abbrev DualCheckNode (m : Nat) := Fin (m + 1) × Fin m × Fin (m + 1)

/-- Exact 3D coordinate swap `(x, y, z) ↦ (y, x, z)` mapping dual check nodes to primal check nodes. -/
def dualToPrimalNode {m : Nat} (v : DualCheckNode m) : CheckNode m :=
  (v.2.1, v.1, v.2.2)

/-- Inverse 3D coordinate swap `(y, x, z) ↦ (x, y, z)`. -/
def primalToDualNode {m : Nat} (v : CheckNode m) : DualCheckNode m :=
  (v.2.1, v.1, v.2.2)

/-- Genuine 3D dual spacetime circuit-level syndrome graph edges with rough boundaries at
    `y = 0` and `y = m + 1` (crossing `y`-cuts `y : Fin (m + 1)`). -/
inductive DualGCircEdge (m : Nat) : Type
  | dY      (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin (m + 1))
  | dX      (x : Fin m)       (y : Fin m)       (z : Fin (m + 1))
  | dZ      (x : Fin (m + 1)) (y : Fin m)       (z : Fin m)
  | dYX_pos (x : Fin m)       (y : Fin (m + 1)) (z : Fin (m + 1))
  | dYX_neg (x : Fin m)       (y : Fin (m + 1)) (z : Fin (m + 1))
  | dYZ_pos (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin m)
  | dYZ_neg (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin m)
  | dXZ_pos (x : Fin m)       (y : Fin m)       (z : Fin m)
  | dXZ_neg (x : Fin m)       (y : Fin m)       (z : Fin m)

/-- Dual-edge bottom interior endpoint (`none` when anchored on the `y = 0` dual rough boundary). -/
def DualGCircEdge.lowNode {m : Nat} : DualGCircEdge m → Option (DualCheckNode m)
  | .dY x y z =>
      if h : 0 < y.val then some (x, ⟨y.val - 1, by omega⟩, z) else none
  | .dX x y z => some (finCastSucc x, y, z)
  | .dZ x y z => some (x, y, finCastSucc z)
  | .dYX_pos x y z =>
      if h : 0 < y.val then some (finCastSucc x, ⟨y.val - 1, by omega⟩, z) else none
  | .dYX_neg x y z =>
      if h : 0 < y.val then some (finSucc x, ⟨y.val - 1, by omega⟩, z) else none
  | .dYZ_pos x y z =>
      if h : 0 < y.val then some (x, ⟨y.val - 1, by omega⟩, finCastSucc z) else none
  | .dYZ_neg x y z =>
      if h : 0 < y.val then some (x, ⟨y.val - 1, by omega⟩, finSucc z) else none
  | .dXZ_pos x y z => some (finCastSucc x, y, finCastSucc z)
  | .dXZ_neg x y z => some (finSucc x, y, finCastSucc z)

/-- Dual-edge top interior endpoint (`none` when anchored on the `y = m + 1` dual rough boundary). -/
def DualGCircEdge.highNode {m : Nat} : DualGCircEdge m → Option (DualCheckNode m)
  | .dY x y z =>
      if h : y.val < m then some (x, ⟨y.val, h⟩, z) else none
  | .dX x y z => some (finSucc x, y, z)
  | .dZ x y z => some (x, y, finSucc z)
  | .dYX_pos x y z =>
      if h : y.val < m then some (finSucc x, ⟨y.val, h⟩, z) else none
  | .dYX_neg x y z =>
      if h : y.val < m then some (finCastSucc x, ⟨y.val, h⟩, z) else none
  | .dYZ_pos x y z =>
      if h : y.val < m then some (x, ⟨y.val, h⟩, finSucc z) else none
  | .dYZ_neg x y z =>
      if h : y.val < m then some (x, ⟨y.val, h⟩, finCastSucc z) else none
  | .dXZ_pos x y z => some (finSucc x, y, finSucc z)
  | .dXZ_neg x y z => some (finCastSucc x, y, finSucc z)

/-- Unique `y`-cut slice crossed by a dual edge (`none` for edges parallel to the `XZ` plane). -/
def DualGCircEdge.cutSliceY {m : Nat} : DualGCircEdge m → Option (Fin (m + 1))
  | .dY _ y _      => some y
  | .dX _ _ _      => none
  | .dZ _ _ _      => none
  | .dYX_pos _ y _ => some y
  | .dYX_neg _ y _ => some y
  | .dYZ_pos _ y _ => some y
  | .dYZ_neg _ y _ => some y
  | .dXZ_pos _ _ _ => none
  | .dXZ_neg _ _ _ => none

/-- Exact `(x ↔ y)` 3D duality map sending dual edges to primal edges. -/
def dualEdgeToPrimal {m : Nat} : DualGCircEdge m → GCircEdge m
  | .dY x y z      => .eX y x z
  | .dX x y z      => .eY y x z
  | .dZ x y z      => .eZ y x z
  | .dYX_pos x y z => .hXY_pos y x z
  | .dYX_neg x y z => .hXY_neg y x z
  | .dYZ_pos x y z => .hXZ_pos y x z
  | .dYZ_neg x y z => .hXZ_neg y x z
  | .dXZ_pos x y z => .hYZ_pos y x z
  | .dXZ_neg x y z => .hYZ_neg y x z

/-- Dual incidence count at dual check node `v : DualCheckNode m`. -/
def dualEdgeIncNat {m : Nat} (e : DualGCircEdge m) (v : DualCheckNode m) : Nat :=
  (if e.lowNode = some v then 1 else 0) + (if e.highNode = some v then 1 else 0)

def dualSyndromeCount {m : Nat} (E : List (DualGCircEdge m)) (v : DualCheckNode m) : Nat :=
  (E.map (fun e => dualEdgeIncNat e v)).sum

def dualEdgeSyndromeBit {m : Nat} (E : List (DualGCircEdge m)) (v : DualCheckNode m) : Bool :=
  decide (dualSyndromeCount E v % 2 = 1)

def dualCutCountY {m : Nat} (E : List (DualGCircEdge m)) (k : Fin (m + 1)) : Nat :=
  (E.map (fun e => if e.cutSliceY = some k then 1 else 0)).sum

/-- Dual logical `X` flip parity measured directly on the `y = 0` dual rough boundary slice. -/
def dualEdgeLogicalFlip {m : Nat} (E : List (DualGCircEdge m)) : Bool :=
  decide (dualCutCountY E ⟨0, Nat.zero_lt_succ m⟩ % 2 = 1)

theorem dualToPrimalNode_inj {m : Nat} (a b : DualCheckNode m)
    (h : dualToPrimalNode a = dualToPrimalNode b) : a = b := by
  rcases a with ⟨ax, ay, az⟩
  rcases b with ⟨bx, by_, bz⟩
  simp only [dualToPrimalNode, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  rfl

theorem dualEdgeIncNat_eq_primal {m : Nat} (e : DualGCircEdge m) (v : DualCheckNode m) :
    dualEdgeIncNat e v = edgeIncNat (dualEdgeToPrimal e) (dualToPrimalNode v) := by
  rcases v with ⟨vx, vy, vz⟩
  have hopt (a : Option (DualCheckNode m)) :
      (a = some (vx, vy, vz)) ↔ (a.map dualToPrimalNode = some (vy, vx, vz)) := by
    cases a with
    | none => simp
    | some u =>
      simp only [Option.map_some, Option.some.injEq]
      exact ⟨fun h => h ▸ rfl, fun h => dualToPrimalNode_inj u (vx, vy, vz) h⟩
  have hlow : (e.lowNode).map dualToPrimalNode = (dualEdgeToPrimal e).leftNode := by
    cases e <;> simp only [DualGCircEdge.lowNode, dualEdgeToPrimal, GCircEdge.leftNode] <;>
      first | rfl | (split_ifs <;> rfl)
  have hhigh : (e.highNode).map dualToPrimalNode = (dualEdgeToPrimal e).rightNode := by
    cases e <;> simp only [DualGCircEdge.highNode, dualEdgeToPrimal, GCircEdge.rightNode] <;>
      first | rfl | (split_ifs <;> rfl)
  unfold dualEdgeIncNat edgeIncNat dualToPrimalNode
  rw [← hlow, ← hhigh]
  have h1 := hopt e.lowNode
  have h2 := hopt e.highNode
  simp only [h1, h2]

theorem dualCutSliceY_eq_primal {m : Nat} (e : DualGCircEdge m) :
    e.cutSliceY = (dualEdgeToPrimal e).cutSlice := by
  cases e <;> rfl

/-- Geometric dual 3D plaquette for dual-sector `CZ` fault propagation. -/
inductive DualRHGPlaquette (m : Nat) : Type
  | dPlaqYX (x : Fin m)       (y : Fin (m + 1)) (z : Fin (m + 1))
  | dPlaqYZ (x : Fin (m + 1)) (y : Fin (m + 1)) (z : Fin m)
  | dPlaqXZ (x : Fin m)       (y : Fin m)       (z : Fin m)

def DualRHGPlaquette.toPrimal {m : Nat} : DualRHGPlaquette m → RHGPlaquette m
  | .dPlaqYX x y z => .plaqXY y x z
  | .dPlaqYZ x y z => .plaqXZ y x z
  | .dPlaqXZ x y z => .plaqYZ y x z

def DualRHGPlaquette.edge0 {m : Nat} : DualRHGPlaquette m → Option (DualGCircEdge m)
  | .dPlaqYX x y z => some (.dY (finCastSucc x) y z)
  | .dPlaqYZ x y z => some (.dY x y (finCastSucc z))
  | .dPlaqXZ x y z => some (.dX x y (finCastSucc z))

def DualRHGPlaquette.edge1 {m : Nat} : DualRHGPlaquette m → Option (DualGCircEdge m)
  | .dPlaqYX x y z => if h : y.val < m then some (.dX x ⟨y.val, h⟩ z) else none
  | .dPlaqYZ x y z => if h : y.val < m then some (.dZ x ⟨y.val, h⟩ z) else none
  | .dPlaqXZ x y z => some (.dZ (finSucc x) y z)

def DualRHGPlaquette.edge2 {m : Nat} : DualRHGPlaquette m → Option (DualGCircEdge m)
  | .dPlaqYX x y z => some (.dY (finSucc x) y z)
  | .dPlaqYZ x y z => some (.dY x y (finSucc z))
  | .dPlaqXZ x y z => some (.dX x y (finSucc z))

def DualRHGPlaquette.edge3 {m : Nat} : DualRHGPlaquette m → Option (DualGCircEdge m)
  | .dPlaqYX x y z => if h : 0 < y.val then some (.dX x ⟨y.val - 1, by omega⟩ z) else none
  | .dPlaqYZ x y z => if h : 0 < y.val then some (.dZ x ⟨y.val - 1, by omega⟩ z) else none
  | .dPlaqXZ x y z => some (.dZ (finCastSucc x) y z)

def DualRHGPlaquette.diag23 {m : Nat} : DualRHGPlaquette m → Option (DualGCircEdge m)
  | .dPlaqYX x y z => some (.dYX_pos x y z)
  | .dPlaqYZ x y z => some (.dYZ_pos x y z)
  | .dPlaqXZ x y z => some (.dXZ_pos x y z)

/-- Genuine dual-sector circuit-level fault event. -/
inductive DualCircuitFault (m : Nat) : Type
  | dualPrepZ (e : DualGCircEdge m)
  | dualMeasX (e : DualGCircEdge m)
  | dualCZFault (k : Color4) (pFace pEdge : Pauli1) (plaq : DualRHGPlaquette m)

def propagateDualCircuitFault {m : Nat} : DualCircuitFault m → Option (DualGCircEdge m)
  | .dualPrepZ e => some e
  | .dualMeasX e => some e
  | .dualCZFault k pFace pEdge plaq =>
      match reduceCZPrimalFault k pFace pEdge with
      | .noneEdge   => none
      | .axis0      => plaq.edge0
      | .axis1      => plaq.edge1
      | .axis2      => plaq.edge2
      | .axis3      => plaq.edge3
      | .hookDiag23 => plaq.diag23

def propagateDualPattern {m : Nat} (F : List (DualCircuitFault m)) : List (DualGCircEdge m) :=
  F.filterMap propagateDualCircuitFault

def dualSyndromeBit {m : Nat} (F : List (DualCircuitFault m)) (v : DualCheckNode m) : Bool :=
  dualEdgeSyndromeBit (propagateDualPattern F) v

def dualLogicalFlip {m : Nat} (F : List (DualCircuitFault m)) : Bool :=
  dualEdgeLogicalFlip (propagateDualPattern F)

def dualFaultToPrimal {m : Nat} : DualCircuitFault m → CircuitFault m
  | .dualPrepZ e => .prepZ (dualEdgeToPrimal e)
  | .dualMeasX e => .measX (dualEdgeToPrimal e)
  | .dualCZFault k pFace pEdge plaq => .czFault k pFace pEdge plaq.toPrimal

def primalEdgeToDual {m : Nat} : GCircEdge m → DualGCircEdge m
  | .eX y x z      => .dY x y z
  | .eY y x z      => .dX x y z
  | .eZ y x z      => .dZ x y z
  | .hXY_pos y x z => .dYX_pos x y z
  | .hXY_neg y x z => .dYX_neg x y z
  | .hXZ_pos y x z => .dYZ_pos x y z
  | .hXZ_neg y x z => .dYZ_neg x y z
  | .hYZ_pos y x z => .dXZ_pos x y z
  | .hYZ_neg y x z => .dXZ_neg x y z

def primalPlaqToDual {m : Nat} : RHGPlaquette m → DualRHGPlaquette m
  | .plaqXY y x z => .dPlaqYX x y z
  | .plaqXZ y x z => .dPlaqYZ x y z
  | .plaqYZ y x z => .dPlaqXZ x y z

def primalFaultToDual {m : Nat} : CircuitFault m → DualCircuitFault m
  | .prepZ e => .dualPrepZ (primalEdgeToDual e)
  | .measX e => .dualMeasX (primalEdgeToDual e)
  | .czFault k pFace pEdge plaq => .dualCZFault k pFace pEdge (primalPlaqToDual plaq)

theorem dualFaultToPrimal_primalFaultToDual {m : Nat} (f : CircuitFault m) :
    dualFaultToPrimal (primalFaultToDual f) = f := by
  cases f with
  | prepZ e => cases e <;> rfl
  | measX e => cases e <;> rfl
  | czFault k pF pE plaq => cases plaq <;> rfl

theorem propagateDual_map_eq {m : Nat} (F : List (DualCircuitFault m)) :
    (propagateDualPattern F).map dualEdgeToPrimal =
      propagateCircuitPattern (F.map dualFaultToPrimal) := by
  induction F with
  | nil => rfl
  | cons f rest ih =>
    have hsingle :
        (propagateDualCircuitFault f).map dualEdgeToPrimal =
          propagateCircuitFault (dualFaultToPrimal f) := by
      cases f with
      | dualPrepZ e => rfl
      | dualMeasX e => rfl
      | dualCZFault k pF pE plaq =>
        simp only [propagateDualCircuitFault, dualFaultToPrimal, propagateCircuitFault]
        cases reduceCZPrimalFault k pF pE with
        | noneEdge => rfl
        | axis0 => cases plaq <;> rfl
        | axis1 => cases plaq <;> simp only [DualRHGPlaquette.edge1, DualRHGPlaquette.toPrimal, RHGPlaquette.edge1] <;> first | rfl | (split_ifs <;> rfl)
        | axis2 => cases plaq <;> rfl
        | axis3 => cases plaq <;> simp only [DualRHGPlaquette.edge3, DualRHGPlaquette.toPrimal, RHGPlaquette.edge3] <;> first | rfl | (split_ifs <;> rfl)
        | hookDiag23 => cases plaq <;> rfl
    unfold propagateDualPattern propagateCircuitPattern at ih ⊢
    simp only [List.map_cons, List.filterMap_cons]
    cases hf : propagateDualCircuitFault f with
    | none =>
      rw [hf] at hsingle
      simp only [Option.map_none] at hsingle
      rw [← hsingle, ih]
    | some e =>
      rw [hf] at hsingle
      simp only [Option.map_some] at hsingle
      rw [← hsingle, List.map_cons, ih]

theorem dualSyndromeBit_eq_primal {m : Nat} (F : List (DualCircuitFault m)) (v : DualCheckNode m) :
    dualSyndromeBit F v =
      syndromeBit (propagateCircuitPattern (F.map dualFaultToPrimal)) (dualToPrimalNode v) := by
  unfold dualSyndromeBit dualEdgeSyndromeBit syndromeBit dualSyndromeCount syndromeCount
  rw [← propagateDual_map_eq, List.map_map]
  have hmap :
      (propagateDualPattern F).map (fun e => dualEdgeIncNat e v) =
      (propagateDualPattern F).map ((fun e => edgeIncNat e (dualToPrimalNode v)) ∘ dualEdgeToPrimal) := by
    congr 1
    funext e
    exact dualEdgeIncNat_eq_primal e v
  rw [hmap]

theorem dualLogicalFlip_eq_primal {m : Nat} (F : List (DualCircuitFault m)) :
    dualLogicalFlip F = primalLogicalFlip (propagateCircuitPattern (F.map dualFaultToPrimal)) := by
  unfold dualLogicalFlip dualEdgeLogicalFlip primalLogicalFlip dualCutCountY cutCount
  rw [← propagateDual_map_eq, List.map_map]
  have hmap :
      (propagateDualPattern F).map (fun e => if e.cutSliceY = some ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) =
      (propagateDualPattern F).map
        ((fun e : GCircEdge m => if e.cutSlice = some ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) ∘ dualEdgeToPrimal) := by
    congr 1
    funext e
    simp only [Function.comp_def, dualCutSliceY_eq_primal]
  rw [hmap]

/-- Syndrome-only minimum-weight dual circuit decoder via the `(x ↔ y)` duality isomorphism. -/
noncomputable def minWeightDualCircuitDecoder {m : Nat} (F : List (DualCircuitFault m)) :
    List (DualCircuitFault m) :=
  (minWeightCircuitDecoder (F.map dualFaultToPrimal)).map primalFaultToDual

/-- **Dual Circuit-Level Homological Distance `>= d` (`rhg_dual_circuit_level_distance_ge_d`):**
    On the genuine `y`-cut dual 3D complex, every zero-dual-syndrome circuit fault pattern flipping
    the dual (`X`) logical operator across `y = 0` has weight at least `d = m + 1`. -/
theorem rhg_dual_circuit_level_distance_ge_d (m : Nat) (F : List (DualCircuitFault m))
    (hsyn : ∀ v : DualCheckNode m, dualSyndromeBit F v = false)
    (hflip : dualLogicalFlip F = true) :
    m + 1 ≤ F.length := by
  have hprimalSyn : ∀ u : CheckNode m,
      syndromeBit (propagateCircuitPattern (F.map dualFaultToPrimal)) u = false := by
    intro u
    have hv := hsyn (primalToDualNode u)
    rw [dualSyndromeBit_eq_primal] at hv
    exact hv
  have hprimalFlip : primalLogicalFlip (propagateCircuitPattern (F.map dualFaultToPrimal)) = true := by
    rw [← dualLogicalFlip_eq_primal]
    exact hflip
  have hge := rhg_circuit_level_distance_ge_d m (F.map dualFaultToPrimal) hprimalSyn hprimalFlip
  simpa [List.length_map] using hge

/-- **Dual Unique Zero-Logical-Flip Decoding Below `t = (d - 1) / 2`
    (`rhg_dual_unique_decoding_zero_logical_flip_le_t`):**
    Every dual circuit-level fault pattern of weight `≤ t` (`2 * t + 1 ≤ m + 1`) is uniquely
    decoded on the `y`-cut dual complex with zero dual logical flip. -/
theorem rhg_dual_unique_decoding_zero_logical_flip_le_t (m t : Nat) (hd : 2 * t + 1 ≤ m + 1)
    (F : List (DualCircuitFault m)) (hw : F.length ≤ t) :
    let F_dec := minWeightDualCircuitDecoder F
    F_dec.length ≤ F.length ∧
    (∀ v : DualCheckNode m, dualSyndromeBit F_dec v = dualSyndromeBit F v) ∧
    dualLogicalFlip F_dec = dualLogicalFlip F := by
  have hwP : (F.map dualFaultToPrimal).length ≤ t := by
    simpa [List.length_map] using hw
  have hP := rhg_unique_decoding_zero_logical_flip_le_t m t hd (F.map dualFaultToPrimal) hwP
  have hround :
      (minWeightDualCircuitDecoder F).map dualFaultToPrimal =
        minWeightCircuitDecoder (F.map dualFaultToPrimal) := by
    unfold minWeightDualCircuitDecoder
    rw [List.map_map]
    have hid : (@dualFaultToPrimal m) ∘ (@primalFaultToDual m) = id := by
      funext f
      exact dualFaultToPrimal_primalFaultToDual f
    rw [hid, List.map_id]
  refine ⟨?_, ?_, ?_⟩
  · have hlen := hP.1
    unfold minWeightDualCircuitDecoder
    simpa [List.length_map] using hlen
  · intro v
    rw [dualSyndromeBit_eq_primal, dualSyndromeBit_eq_primal, hround]
    exact hP.2.1 (dualToPrimalNode v)
  · rw [dualLogicalFlip_eq_primal, dualLogicalFlip_eq_primal, hround]
    exact hP.2.2.1

end FaultTolerantShallowQuantum
