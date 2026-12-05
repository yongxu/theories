import Becoming.LinearGluing
import HarmonyAesthetics.HarmonyCore

/-!
# Cycle Holonomy, Triangle Frustration, and Odd-Cycle Gluing Contradictions (`FrustrationGluingCore`)

Zero-axiom (`[]`, `Init`-only, no transitive Mathlib) L1 core of HA2 Track 3. HA1 proved one
obstruction: the circle of twelve fifths cannot close, read through `Becoming.LinearGluing` as a
contradiction of a cycle whose whole defect sits on one edge
(`HarmonyAesthetics.comma_gluing_obstruction_int`). This module states what that obstruction is a
case of: on a cycle of any length, with any defect demanded on each edge, the `ℤ/2` holonomy
(the XOR of the edge defects) decides everything.

* **§1 Holonomy and potentials on a cycle of any length.** A closed walk `start, p₁, …, pₘ, start`
  assigns each edge the XOR of its endpoints (`cycleCoboundary`). Every such assignment has
  holonomy zero (`holonomy_cycleCoboundary`, a telescoping sum), and conversely every defect list
  with holonomy zero is realized by an explicit potential obtained by integrating the defects along
  the cycle (`integrate`, `walkCoboundary_integrate`). Together:
  `zero_holonomy_iff_potential_witness`, with the two-fold gauge freedom
  `potential_witness_gauge`. When the holonomy is odd no potential exists, and the integrated
  potential misses the demand on exactly one edge
  (`odd_holonomy_cycle_frustration_exactly_one_edge`): the frustration of a single cycle is one
  edge, at every length.
* **§2 The frustrated triangle.** `frustrated_triangle_no_zero_discrepancy` is the length-three
  case: with odd holonomy no three spins meet all three pairwise constraints, every assignment
  leaves at least one edge unmet, and some assignment leaves exactly one. The `Fin 3` spin form is
  `frustrated_triangle_no_spin_potential`; all three edges demanding disagreement is
  `antiferromagnetic_triangle_frustrated`.
* **§3 The lift to `Becoming.LinearGluing`.** `oddCycleDefectSystem L δ` is the cycle of `L` edges
  with an arbitrary defect `δ` on each edge as a `Becoming.LinearSystem` over
  `HarmonyAesthetics.parityAmounts`. Taking every edge once is an annihilating witness for every
  `δ` (`cycleWitness_annihilates`, one telescoping sum), so odd holonomy is a
  `LinearSystem.Contradicts` witness (`general_odd_cycle_gluing_contradiction`): no reading meets
  every edge, and every reading meets at most `L − 1` of the `L` edges. Cases:
  every edge demanding disagreement on a cycle of odd length
  (`antiferromagnetic_odd_cycle_frustrated`), HA1's one-edge comma defect at every length
  (`comma_cycle_as_concentrated_defect_case`), and its length twelve
  (`pythagorean_twelve_cycle_frustrated`).

## Limitations & Failure Walls
What is not proved: (1) no isomorphism of linear systems between the `Nat`-indexed
`oddCycleDefectSystem` and HA1's `Fin`-indexed `cycleCommaLinearSystem` is constructed; the two
contradictions are stated side by side in `comma_cycle_as_concentrated_defect_case`, and the HA1
result is cited there, not re-derived. (2) That `oddCycleDefectSystem` reads edge `k` as the XOR of
the spins at `k` and `k + 1` (wrapping at `L`) is checked by evaluation at `L = 3` only
(`triangle_system_matches_xor_constraints`); the contradiction theorems hold of the system as
defined. (3) Only a single cycle is treated: the cycle space of a general graph, the frustration
index of a graph (whose computation is NP-hard) and edge-disjoint cycle packing are outside this
module; the lab tests them on random cubic graphs without proof. (4) Holonomy here is `ℤ/2`-valued;
real-valued holonomy, the minimax bound and the wolf dichotomy are in `FrustrationPhaseBridge`.
(5) That an actual tuning, taste or cognitive system is such a cycle is a recognition no theorem
here gives (Non-Entailment 1), and no ethical or aesthetic preference is derived
(Non-Entailment 2).
-/

namespace AestheticCognitionMirror

open Becoming
open HarmonyAesthetics

/-! ## §0. Boolean (`ℤ/2`) identities and order helpers -/

private theorem xor_self_false : ∀ a : Bool, xor a a = false
  | false => rfl
  | true => rfl

private theorem xor_false_right : ∀ a : Bool, xor a false = a
  | false => rfl
  | true => rfl

private theorem xor_false_left : ∀ a : Bool, xor false a = a
  | false => rfl
  | true => rfl

private theorem xor_cancel_left : ∀ a b : Bool, xor a (xor a b) = b
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

private theorem xor_telescope (a b c : Bool) : xor (xor a b) (xor b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xor_shift (c d s : Bool) : xor (xor c d) s = xor d (xor c s) := by
  cases c <;> cases d <;> cases s <;> rfl

private theorem nat_le_add_right_self (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le.step (nat_le_add_right_self a b)

private theorem nat_le_add_left_self (a : Nat) : ∀ b : Nat, b ≤ a + b
  | 0 => Nat.zero_le (a + 0)
  | b + 1 => Nat.succ_le_succ (nat_le_add_left_self a b)

/-! ## §1. Holonomy and potentials on a cycle of any length -/

/-- The `ℤ/2` holonomy of a list of edge defects: the XOR of every defect around the cycle. -/
def holonomy : List Bool → Bool
  | [] => false
  | d :: ds => xor d (holonomy ds)

/-- The edge values of the walk `cur, p₁, …, pₘ` closed back to `start`: each edge carries the XOR
of its two endpoints, and the last edge returns from `pₘ` to `start`. -/
def walkCoboundary (start : Bool) : Bool → List Bool → List Bool
  | cur, [] => [xor cur start]
  | cur, nxt :: rest => xor cur nxt :: walkCoboundary start nxt rest

/-- The edge values of the closed walk `start, p₁, …, pₘ, start`: a cycle of `m + 1` edges with the
potential `start :: rest` on its vertices. -/
def cycleCoboundary (start : Bool) (rest : List Bool) : List Bool :=
  walkCoboundary start start rest

/-- The potential obtained by integrating a defect list from `cur`: each next vertex is the last
one XOR the demanded defect. The last defect belongs to the closing edge and is not consumed. -/
def integrate : Bool → List Bool → List Bool
  | _, [] => []
  | _, [_] => []
  | cur, d :: d' :: ds => xor cur d :: integrate (xor cur d) (d' :: ds)

/-- **Telescoping.** The holonomy of the edge values of a walk closed back to `start` is the XOR of
its first vertex and `start`. -/
theorem holonomy_walkCoboundary (start : Bool) :
    ∀ (rest : List Bool) (cur : Bool),
      holonomy (walkCoboundary start cur rest) = xor cur start
  | [], cur => by
    show xor (xor cur start) false = xor cur start
    exact xor_false_right (xor cur start)
  | nxt :: rest, cur => by
    show xor (xor cur nxt) (holonomy (walkCoboundary start nxt rest)) = xor cur start
    rw [holonomy_walkCoboundary start rest nxt]
    exact xor_telescope cur nxt start

/-- **Every potential has holonomy zero.** -/
theorem holonomy_cycleCoboundary (start : Bool) (rest : List Bool) :
    holonomy (cycleCoboundary start rest) = false :=
  (holonomy_walkCoboundary start rest start).trans (xor_self_false start)

/-- **Integration realizes the defects.** Where the holonomy of a nonempty defect list is the XOR of
the current vertex and `start`, the walk through the integrated potential carries exactly the
demanded defects, the closing edge included. -/
theorem walkCoboundary_integrate (start : Bool) :
    ∀ (ds : List Bool) (d cur : Bool), holonomy (d :: ds) = xor cur start →
      walkCoboundary start cur (integrate cur (d :: ds)) = d :: ds
  | [], d, cur, hHol => by
    have hLast : xor cur start = d := hHol.symm.trans (xor_false_right d)
    show [xor cur start] = [d]
    rw [hLast]
  | d' :: ds, d, cur, hHol => by
    have hTail : holonomy (d' :: ds) = xor (xor cur d) start :=
      ((xor_cancel_left d (holonomy (d' :: ds))).symm.trans (congrArg (xor d) hHol)).trans
        (xor_shift cur d start).symm
    have hRec := walkCoboundary_integrate start ds d' (xor cur d) hTail
    show xor cur (xor cur d) ::
        walkCoboundary start (xor cur d) (integrate (xor cur d) (d' :: ds)) = d :: d' :: ds
    rw [hRec, xor_cancel_left cur d]

/-- **Zero holonomy iff a potential witness (`zero_holonomy_iff_potential_witness`).** On a cycle of
any positive length, an edge-defect list `d :: ds` is the edge values of some vertex potential if
and only if its holonomy is zero. The witness in the reverse direction is constructed: integrate
the defects from `false`. -/
theorem zero_holonomy_iff_potential_witness (d : Bool) (ds : List Bool) :
    (∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds) ↔
      holonomy (d :: ds) = false := by
  constructor
  · intro hEx
    rcases hEx with ⟨start, rest, hEq⟩
    exact (congrArg holonomy hEq).symm.trans (holonomy_cycleCoboundary start rest)
  · intro hZero
    have hClose : holonomy (d :: ds) = xor false false := hZero
    exact ⟨false, integrate false (d :: ds), walkCoboundary_integrate false ds d false hClose⟩

/-- **Gauge freedom.** With zero holonomy, integrating from either value of the first vertex gives
a potential: the two witnesses differ by flipping every vertex. -/
theorem potential_witness_gauge (d : Bool) (ds : List Bool) (hZero : holonomy (d :: ds) = false)
    (start : Bool) : cycleCoboundary start (integrate start (d :: ds)) = d :: ds :=
  walkCoboundary_integrate start ds d start (hZero.trans (xor_self_false start).symm)

/-- `1` where the realized edge value `x` misses the demanded defect `y`, else `0`. -/
def mismatch (x y : Bool) : Nat := cond (xor x y) 1 0

/-- The number of positions at which two edge lists differ. -/
def hammingDistance : List Bool → List Bool → Nat
  | [] => fun _ => 0
  | x :: xs => fun ys =>
    match ys with
    | [] => 0
    | y :: ys' => mismatch x y + hammingDistance xs ys'

private theorem mismatch_self : ∀ a : Bool, mismatch a a = 0
  | false => rfl
  | true => rfl

private theorem mismatch_dichotomy : ∀ x y : Bool, x = y ∨ mismatch x y = 1
  | false, false => Or.inl rfl
  | false, true => Or.inr rfl
  | true, false => Or.inr rfl
  | true, true => Or.inl rfl

private theorem mismatch_shift (c d s t : Bool) :
    mismatch (xor (xor c d) s) t = mismatch (xor c s) (xor d t) := by
  cases c <;> cases d <;> cases s <;> cases t <;> rfl

/-- **The integrated potential misses only the closing edge.** The walk through the integrated
potential differs from the demanded defects in as many positions as the closing discrepancy:
`mismatch (cur XOR start) (holonomy)`, which is `0` or `1`. -/
theorem hamming_walk_integrate (start : Bool) :
    ∀ (ds : List Bool) (d cur : Bool),
      hammingDistance (walkCoboundary start cur (integrate cur (d :: ds))) (d :: ds) =
        mismatch (xor cur start) (holonomy (d :: ds))
  | [], d, cur => by
    show mismatch (xor cur start) d + 0 = mismatch (xor cur start) (xor d false)
    exact (congrArg (mismatch (xor cur start)) (xor_false_right d)).symm
  | d' :: ds, d, cur => by
    show mismatch (xor cur (xor cur d)) d +
        hammingDistance
          (walkCoboundary start (xor cur d) (integrate (xor cur d) (d' :: ds))) (d' :: ds) =
      mismatch (xor cur start) (xor d (holonomy (d' :: ds)))
    rw [hamming_walk_integrate start ds d' (xor cur d), xor_cancel_left cur d, mismatch_self d,
      Nat.zero_add]
    exact mismatch_shift cur d start (holonomy (d' :: ds))

/-- **The frustration of one cycle is exactly one edge, at every length.** With odd holonomy no
vertex potential realizes the demanded defects, and the integrated potential misses the demand on
exactly one edge. -/
theorem odd_holonomy_cycle_frustration_exactly_one_edge (d : Bool) (ds : List Bool)
    (hOdd : holonomy (d :: ds) = true) :
    (¬ ∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds) ∧
    (∃ start : Bool, ∃ rest : List Bool,
      hammingDistance (cycleCoboundary start rest) (d :: ds) = 1) := by
  have hNone : ¬ ∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds :=
    fun hEx =>
      Bool.noConfusion (hOdd.symm.trans ((zero_holonomy_iff_potential_witness d ds).mp hEx))
  have hOne :
      hammingDistance (cycleCoboundary false (integrate false (d :: ds))) (d :: ds) = 1 :=
    (hamming_walk_integrate false ds d false).trans
      (congrArg (mismatch (xor false false)) hOdd)
  exact ⟨hNone, false, integrate false (d :: ds), hOne⟩

/-! ## §2. The frustrated triangle -/

/-- The number of the three pairwise constraints `a XOR b = d01`, `b XOR c = d12`, `c XOR a = d20`
that the spins `a, b, c` leave unmet: the length-three case of `hammingDistance` against a
potential's edge values. -/
def triangleDiscrepancy (d01 d12 d20 a b c : Bool) : Nat :=
  hammingDistance (cycleCoboundary a [b, c]) [d01, d12, d20]

/-- **Frustrated triangle (`frustrated_triangle_no_zero_discrepancy`).** On a triangle whose three
edge defects have odd holonomy:
1. no binary spin assignment meets all three pairwise XOR constraints;
2. every assignment leaves at least one edge unmet;
3. some assignment leaves exactly one edge unmet, so the minimum is one.
The first is the length-three case of `zero_holonomy_iff_potential_witness` and the third of
`hamming_walk_integrate`. -/
theorem frustrated_triangle_no_zero_discrepancy (d01 d12 d20 : Bool)
    (hOdd : holonomy [d01, d12, d20] = true) :
    (∀ a b c : Bool, ¬ (xor a b = d01 ∧ xor b c = d12 ∧ xor c a = d20)) ∧
    (∀ a b c : Bool, 1 ≤ triangleDiscrepancy d01 d12 d20 a b c) ∧
    (∃ a b c : Bool, triangleDiscrepancy d01 d12 d20 a b c = 1) := by
  have hNone : ∀ a b c : Bool, ¬ (xor a b = d01 ∧ xor b c = d12 ∧ xor c a = d20) := by
    intro a b c hAll
    have hCob : cycleCoboundary a [b, c] = [d01, d12, d20] := by
      show [xor a b, xor b c, xor c a] = [d01, d12, d20]
      rw [hAll.1, hAll.2.1, hAll.2.2]
    have hZero : holonomy [d01, d12, d20] = false :=
      (zero_holonomy_iff_potential_witness d01 [d12, d20]).mp ⟨a, [b, c], hCob⟩
    exact Bool.noConfusion (hOdd.symm.trans hZero)
  have hFloor : ∀ a b c : Bool, 1 ≤ triangleDiscrepancy d01 d12 d20 a b c := by
    intro a b c
    show 1 ≤ mismatch (xor a b) d01 +
      (mismatch (xor b c) d12 + (mismatch (xor c a) d20 + 0))
    rcases mismatch_dichotomy (xor a b) d01 with h1 | h1
    · rcases mismatch_dichotomy (xor b c) d12 with h2 | h2
      · rcases mismatch_dichotomy (xor c a) d20 with h3 | h3
        · exact False.elim (hNone a b c ⟨h1, h2, h3⟩)
        · exact Nat.le_trans (Nat.le_of_eq h3.symm)
            (Nat.le_trans
              (nat_le_add_left_self (mismatch (xor b c) d12) (mismatch (xor c a) d20 + 0))
              (nat_le_add_left_self (mismatch (xor a b) d01)
                (mismatch (xor b c) d12 + (mismatch (xor c a) d20 + 0))))
      · exact Nat.le_trans (Nat.le_of_eq h2.symm)
          (Nat.le_trans
            (nat_le_add_right_self (mismatch (xor b c) d12) (mismatch (xor c a) d20 + 0))
            (nat_le_add_left_self (mismatch (xor a b) d01)
              (mismatch (xor b c) d12 + (mismatch (xor c a) d20 + 0))))
    · exact Nat.le_trans (Nat.le_of_eq h1.symm)
        (nat_le_add_right_self (mismatch (xor a b) d01)
          (mismatch (xor b c) d12 + (mismatch (xor c a) d20 + 0)))
  have hSharp : ∃ a b c : Bool, triangleDiscrepancy d01 d12 d20 a b c = 1 := by
    refine ⟨false, xor false d01, xor (xor false d01) d12, ?_⟩
    show hammingDistance (walkCoboundary false false (integrate false [d01, d12, d20]))
      [d01, d12, d20] = 1
    exact (hamming_walk_integrate false [d12, d20] d01 false).trans
      (congrArg (mismatch (xor false false)) hOdd)
  exact ⟨hNone, hFloor, hSharp⟩

/-- The three vertices of the triangle as elements of `Fin 3`. -/
def triVertex0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩

/-- The second vertex of the triangle. -/
def triVertex1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩

/-- The third vertex of the triangle. -/
def triVertex2 : Fin 3 := ⟨2, Nat.lt_succ_self 2⟩

/-- **No spin potential on a frustrated triangle, in `Fin 3` form.** No assignment
`s : Fin 3 → Bool` meets all three pairwise XOR constraints of a triangle with odd holonomy. -/
theorem frustrated_triangle_no_spin_potential (d01 d12 d20 : Bool)
    (hOdd : holonomy [d01, d12, d20] = true) (s : Fin 3 → Bool) :
    ¬ (xor (s triVertex0) (s triVertex1) = d01 ∧ xor (s triVertex1) (s triVertex2) = d12 ∧
        xor (s triVertex2) (s triVertex0) = d20) :=
  (frustrated_triangle_no_zero_discrepancy d01 d12 d20 hOdd).1
    (s triVertex0) (s triVertex1) (s triVertex2)

/-- **The antiferromagnetic triangle.** Where every edge demands that its two spins differ, no
assignment meets all three, every assignment leaves at least one edge unmet, and one is attained. -/
theorem antiferromagnetic_triangle_frustrated :
    (∀ a b c : Bool, ¬ (xor a b = true ∧ xor b c = true ∧ xor c a = true)) ∧
    (∀ a b c : Bool, 1 ≤ triangleDiscrepancy true true true a b c) ∧
    (∃ a b c : Bool, triangleDiscrepancy true true true a b c = 1) :=
  frustrated_triangle_no_zero_discrepancy true true true rfl

/-! ## §3. The lift to `Becoming.LinearGluing`: any length, any defect specification -/

/-- Equality of two natural numbers as a Boolean, by recursion on both. -/
def natEqb : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEqb a b

theorem natEqb_refl : ∀ n : Nat, natEqb n n = true
  | 0 => rfl
  | n + 1 => natEqb_refl n

/-- The vertex reached at walk position `j` on a cycle of `L` edges: position `L` is vertex `0`
again, every other position is itself. -/
def wrapIndex (L j : Nat) : Nat := cond (natEqb j L) 0 j

/-- What vertex `c`, at value `g`, contributes at walk position `j`: `g` where position `j` is
vertex `c`, nothing elsewhere. -/
def vertexMark (L c : Nat) (g : Bool) (j : Nat) : Bool :=
  cond (natEqb (wrapIndex L j) c) g false

/-- The indices `L − 1, …, 1, 0`: the vertices, and the edges, of a cycle of `L` edges. -/
def indexList : Nat → List Nat
  | 0 => []
  | n + 1 => n :: indexList n

private theorem cond_nat_same (x : Nat) : ∀ b : Bool, cond b x x = x
  | false => rfl
  | true => rfl

/-- Position `L` wraps to vertex `0`. -/
theorem wrapIndex_top (L : Nat) : wrapIndex L L = 0 :=
  congrArg (fun b => cond b 0 L) (natEqb_refl L)

/-- Position `0` is vertex `0`. -/
theorem wrapIndex_zero (L : Nat) : wrapIndex L 0 = 0 :=
  cond_nat_same 0 (natEqb 0 L)

/-- The walk closes: a vertex contributes the same at position `L` as at position `0`. -/
theorem vertexMark_closes (L c : Nat) (g : Bool) : vertexMark L c g L = vertexMark L c g 0 :=
  (congrArg (fun j => cond (natEqb j c) g false) (wrapIndex_top L)).trans
    (congrArg (fun j => cond (natEqb j c) g false) (wrapIndex_zero L)).symm

/-- **Telescoping over the edges.** The parity total of `F (k + 1) XOR F k` over the edges
`k < n` is `F n XOR F 0`. -/
theorem telescope_parity (F : Nat → Bool) : ∀ n : Nat,
    parityAmounts.totalOf (indexList n) (fun k => xor (F (k + 1)) (F k)) = xor (F n) (F 0)
  | 0 => (xor_self_false (F 0)).symm
  | n + 1 =>
    (congrArg (xor (xor (F (n + 1)) (F n))) (telescope_parity F n)).trans
      (xor_telescope (F (n + 1)) (F n) (F 0))

/-- The holonomy of the defects listed along some indices is their parity total. -/
theorem holonomy_map_eq_totalOf {X : Type} (δ : X → Bool) :
    ∀ l : List X, holonomy (l.map δ) = parityAmounts.totalOf l δ
  | [] => rfl
  | x :: xs => congrArg (xor (δ x)) (holonomy_map_eq_totalOf δ xs)

/-- **The cycle of `L` edges with an arbitrary defect on each edge**, as a linear system over
parity. Contexts are edges, claims are vertices, a reading gives each vertex a spin; edge `k` counts
the spins at walk positions `k` and `k + 1` and requires their XOR to be `δ k`. HA1's
`cycleCommaLinearSystem` is the case of one defect on one edge, indexed by `Fin N`. -/
def oddCycleDefectSystem (L : Nat) (δ : Nat → Bool) : LinearSystem Nat Nat Bool parityAmounts where
  claims := indexList L
  counts := fun _ _ => true
  part := fun k c g => xor (vertexMark L c g (k + 1)) (vertexMark L c g k)
  target := δ
  outside := fun _ _ _ hF => Bool.noConfusion hF

/-- The witness: every edge of the cycle once, read as it is. -/
def cycleWitness (L : Nat) : List (Nat × Amounts.Additive parityAmounts parityAmounts) :=
  (indexList L).map (fun k => (k, Amounts.Additive.id parityAmounts))

/-- The witness lists `L` edges. -/
theorem cycleWitness_length : ∀ L : Nat, (cycleWitness L).length = L
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (cycleWitness_length n)

private theorem fst_mem_of_mem_tagged {α β : Type} (t : β) :
    ∀ (l : List α) (w : α × β), w ∈ l.map (fun k => (k, t)) → w.1 ∈ l
  | [], w, hMem => by
    have hNil : w ∈ ([] : List (α × β)) := hMem
    cases hNil
  | x :: xs, w, hMem => by
    have hCons : w ∈ (x, t) :: xs.map (fun k => (k, t)) := hMem
    cases hCons with
    | head _ => exact List.Mem.head xs
    | tail _ hTail => exact List.Mem.tail x (fst_mem_of_mem_tagged t xs w hTail)

/-- **Every edge once annihilates, for every defect specification.** Each vertex, at each value,
enters the edges of the cycle twice, and the two contributions cancel: one telescoping sum, with no
premise on `L`, on `δ`, or on the vertex. -/
theorem cycleWitness_annihilates (L : Nat) (δ : Nat → Bool) :
    (oddCycleDefectSystem L δ).Annihilates (cycleWitness L) := by
  intro c _ g
  have hMap :
      parityAmounts.totalOf (cycleWitness L)
          (fun w => w.2.map ((oddCycleDefectSystem L δ).part w.1 c g)) =
        parityAmounts.totalOf (indexList L)
          (fun k => xor (vertexMark L c g (k + 1)) (vertexMark L c g k)) :=
    Amounts.totalOf_map (M := parityAmounts)
      (fun k : Nat => (k, Amounts.Additive.id parityAmounts))
      (fun w : Nat × Amounts.Additive parityAmounts parityAmounts =>
        w.2.map ((oddCycleDefectSystem L δ).part w.1 c g))
      (indexList L)
  have hEnds : xor (vertexMark L c g L) (vertexMark L c g 0) = false :=
    (congrArg (fun b => xor b (vertexMark L c g 0)) (vertexMark_closes L c g)).trans
      (xor_self_false (vertexMark L c g 0))
  exact hMap.trans ((telescope_parity (vertexMark L c g) L).trans hEnds)

/-- What a frustrated cycle means, in three statements: taking every edge once contradicts; no
spin reading meets every edge; and every spin reading meets at most `L − 1` of the `L` edges. -/
def FrustratedCycle (L : Nat) (δ : Nat → Bool) : Prop :=
  (oddCycleDefectSystem L δ).Contradicts (cycleWitness L) ∧
  (∀ v : Nat → Bool,
    ¬ ∀ k : Nat, k ∈ indexList L → (oddCycleDefectSystem L δ).support k v) ∧
  (∀ v : Nat → Bool,
    total (cycleWitness L) (fun w => cond ((oddCycleDefectSystem L δ).met w.1 v) 1 0) + 1 ≤ L)

/-- **Odd holonomy is a gluing contradiction, at every length and for every defect specification
(`general_odd_cycle_gluing_contradiction`).** On the cycle of `L` edges with defect `δ k` demanded
on edge `k`, if the holonomy of the defects is odd then:
1. the edges, each taken once, are a `Becoming.LinearSystem.Contradicts` witness;
2. no spin reading meets every edge (`LinearSystem.not_all_met`);
3. every spin reading meets at most `L − 1` of the `L` edges (`LinearSystem.met_le`), so at least
   one edge is always unmet.
HA1's `comma_gluing_obstruction_int` is the defect specification that puts the whole defect on one
edge (`comma_cycle_as_concentrated_defect_case`). -/
theorem general_odd_cycle_gluing_contradiction (L : Nat) (δ : Nat → Bool)
    (hOdd : holonomy ((indexList L).map δ) = true) : FrustratedCycle L δ := by
  have hParity : parityAmounts.totalOf (indexList L) δ = true :=
    (holonomy_map_eq_totalOf δ (indexList L)).symm.trans hOdd
  have hTarget :
      parityAmounts.totalOf (cycleWitness L)
          (fun w => w.2.map ((oddCycleDefectSystem L δ).target w.1)) =
        parityAmounts.totalOf (indexList L) δ :=
    Amounts.totalOf_map (M := parityAmounts)
      (fun k : Nat => (k, Amounts.Additive.id parityAmounts))
      (fun w : Nat × Amounts.Additive parityAmounts parityAmounts =>
        w.2.map ((oddCycleDefectSystem L δ).target w.1))
      (indexList L)
  have hContra : (oddCycleDefectSystem L δ).Contradicts (cycleWitness L) := by
    refine ⟨cycleWitness_annihilates L δ, ?_⟩
    intro hZero
    have hBad : true = false := (hParity.symm.trans hTarget.symm).trans hZero
    exact Bool.noConfusion hBad
  have hUnmet : ∀ v : Nat → Bool,
      ¬ ∀ k : Nat, k ∈ indexList L → (oddCycleDefectSystem L δ).support k v :=
    fun v hAll =>
      LinearSystem.not_all_met hContra v
        (fun w hw =>
          hAll w.1
            (fst_mem_of_mem_tagged (Amounts.Additive.id parityAmounts) (indexList L) w hw))
  have hCount : ∀ v : Nat → Bool,
      total (cycleWitness L) (fun w => cond ((oddCycleDefectSystem L δ).met w.1 v) 1 0) + 1 ≤ L :=
    fun v => Nat.le_trans (LinearSystem.met_le hContra v) (Nat.le_of_eq (cycleWitness_length L))
  exact ⟨hContra, hUnmet, hCount⟩

/-- Where every edge demands disagreement, the holonomy of a cycle is the parity of its length. -/
theorem antiferromagnetic_holonomy_eq_isOdd : ∀ L : Nat,
    holonomy ((indexList L).map (fun _ => true)) = isOdd L
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show xor true (xor true (holonomy ((indexList n).map (fun _ => true)))) = isOdd n
    exact (xor_cancel_left true (holonomy ((indexList n).map (fun _ => true)))).trans
      (antiferromagnetic_holonomy_eq_isOdd n)

/-- **The odd-cycle obstruction.** A cycle of odd length on which every edge demands that its two
spins differ is frustrated: the triangle, the pentagon and every longer odd cycle alike. -/
theorem antiferromagnetic_odd_cycle_frustrated (L : Nat) (hOdd : isOdd L = true) :
    FrustratedCycle L (fun _ => true) :=
  general_odd_cycle_gluing_contradiction L (fun _ => true)
    ((antiferromagnetic_holonomy_eq_isOdd L).trans hOdd)

/-- HA1's defect specification: the whole defect `H` on edge `0`, none on any other edge. -/
def concentratedDefect (H : Bool) : Nat → Bool
  | 0 => H
  | _ + 1 => false

/-- The holonomy of a defect concentrated on one edge is that defect. -/
theorem concentratedDefect_holonomy (H : Bool) : ∀ n : Nat,
    holonomy ((indexList (n + 1)).map (concentratedDefect H)) = H
  | 0 => by
    show xor H false = H
    exact xor_false_right H
  | n + 1 => by
    show xor false (holonomy ((indexList (n + 1)).map (concentratedDefect H))) = H
    exact (xor_false_left (holonomy ((indexList (n + 1)).map (concentratedDefect H)))).trans
      (concentratedDefect_holonomy H n)

/-- **HA1's comma obstruction as the one-edge case.** For every cycle length `N ≥ 2` and every odd
defect `H` (such as `7153 = 3^12 − 2^19`), the defect specification that puts `isOdd H` on one edge
is frustrated by `general_odd_cycle_gluing_contradiction`; beside it stands HA1's own witness for
its `Fin N`-indexed presentation of the same cycle, cited from
`HarmonyAesthetics.comma_gluing_obstruction_int`. -/
theorem comma_cycle_as_concentrated_defect_case (N : Nat) (hN : 2 ≤ N) (H : Nat)
    (hOdd : isOdd H = true) :
    FrustratedCycle N (concentratedDefect (isOdd H)) ∧
    (∃ ws : List (Fin N × Amounts.Additive parityAmounts parityAmounts),
      (cycleCommaLinearSystem N hN (isOdd H)).Contradicts ws) := by
  have hHol : holonomy ((indexList N).map (concentratedDefect (isOdd H))) = true := by
    cases N with
    | zero => exact absurd hN (Nat.not_succ_le_zero 1)
    | succ n => exact (concentratedDefect_holonomy (isOdd H) n).trans hOdd
  exact ⟨general_odd_cycle_gluing_contradiction N (concentratedDefect (isOdd H)) hHol,
    (comma_gluing_obstruction_int N hN H hOdd).2⟩

/-- **The circle of twelve fifths.** The length-twelve cycle with one odd defect on one edge is
frustrated: HA1's `L = 12` case of the general theorem. -/
theorem pythagorean_twelve_cycle_frustrated : FrustratedCycle 12 (concentratedDefect true) :=
  general_odd_cycle_gluing_contradiction 12 (concentratedDefect true)
    (concentratedDefect_holonomy true 11)

/-- The spin assignment on the triangle given by three Booleans. -/
def triSpin (a b c : Bool) : Nat → Bool
  | 0 => a
  | 1 => b
  | _ => c

/-- **The linear system at length three is the XOR triangle.** Under every spin assignment the
three edges of `oddCycleDefectSystem 3 δ` read the XOR of the spins at their two ends, the third
edge wrapping from vertex `2` back to vertex `0`. This checks, by evaluation, that the system
models the cycle at `L = 3`. -/
theorem triangle_system_matches_xor_constraints (δ : Nat → Bool) (a b c : Bool) :
    (oddCycleDefectSystem 3 δ).value 0 (triSpin a b c) = xor b a ∧
    (oddCycleDefectSystem 3 δ).value 1 (triSpin a b c) = xor c b ∧
    (oddCycleDefectSystem 3 δ).value 2 (triSpin a b c) = xor a c := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl, rfl⟩

end AestheticCognitionMirror
