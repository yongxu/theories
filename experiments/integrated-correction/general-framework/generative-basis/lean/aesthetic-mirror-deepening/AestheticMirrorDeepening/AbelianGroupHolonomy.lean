import Becoming.CoreHelpers
import Becoming.Kernel.FiniteCounting
import Becoming.LinearGluing
import AestheticCognitionMirror.FrustrationGluingCore

/-!
# Arbitrary Cyclic-Group `ℤ/mℤ` Cycle Holonomy, Frustration & Weighted Monotonicity (`AbelianGroupHolonomy`)

HA3 Route A, 6 December 2026. Zero-axiom (`[]`, `Init`-only, zero transitive Mathlib) L1 module
generalizing HA2 Track 3 (`AestheticCognitionMirror.FrustrationGluingCore`, `ℤ/2ℤ` XOR holonomy)
to arbitrary finite cyclic groups `ℤ/mℤ` (`m ≥ 2` additive modular residuals over `Nat`).

## What is proved
1. `zero_holonomy_mod_iff_potential_witness` & `zero_holonomy_canonical_iff_potential_witness`:
   for any `m ≥ 2` (in fact `0 < m`), a cycle defect list `d :: ds` has zero cycle sum mod `m`
   (`holonomyZ m (d :: ds) = 0`) iff an explicit `ℤ/mℤ` vertex potential (`rest.length = ds.length`)
   exists, constructed via path integration `integrateZ`, with `m`-fold gauge freedom
   (`potential_witness_gauge_mod`).
2. `nonzero_holonomy_cycle_frustration_lower_bound` & `nonzero_holonomy_residual_lower_bound`:
   when `holonomyZ m (d :: ds) ≠ 0`, no `ℤ/mℤ` vertex potential (`rest.length = ds.length`) realizes
   the cycle, every vertex potential leaves at least `1` edge unmet (`1 ≤ hammingZ`), the integrated
   potential attains the exact minimum `1`, and the total `Nat` modular residual sum over any closed
   cycle satisfies `holonomyZ m ((indexList L).map δ) ≤ totalResidualZ m L p δ`.
3. `weighted_discrepancy_monotonicity`: weighted edge discrepancy `∑ w_k * err_k` is monotone
   in both weights and edge discrepancies, scales linearly, and under uniform positive weight
   floor `wMin ≤ w_k` and nonzero holonomy satisfies both `wMin * holonomyZ ≤ weightedDiscrepancy`
   and `wMin ≤ weightedDiscrepancy` for the modular residual `edgeResidualZ m p δ`.
4. `general_zmod_cycle_gluing_contradiction`: lifts the arbitrary `ℤ/mℤ` cycle system to
   `Becoming.LinearGluing.LinearSystem` over `zmodAmounts m hm : Amounts (Fin m)`, proving
   `Annihilates`, `Contradicts`, `not_all_met`, and `met_le` (`met + 1 ≤ L`).
5. `ha2_xor_holonomy_recovered_from_zmod`: recovers HA2's binary (`m = 2`) XOR cycle holonomy
   (`zero_holonomy_iff_potential_witness` and no-potential + `hammingDistance = 1` witness from
   `m = 2` specialization, together with HA2's `frustrated_triangle_no_zero_discrepancy` packaged
   side-by-side).

## Limitations & Failure Walls
What is not proved: (1) empirical correspondence between any concrete tuning, taste, or neural
system and a single-cycle `ℤ/mℤ` model is outside the proof (Rule 2 correspondence boundary);
(2) only single cycles are treated here (multi-cycle graph cycle spaces and NP-hard frustration
index minimization over arbitrary graphs remain outside this module); (3) finite passing edge
checks never certify global graph consistency (`验 ⊭`), and no `EvalTriple` / normative parameter
enters these algebraic theorems (`独 ⊭`; explicit `Independent` / `FinitePrefixFirewall` witnesses
stand in sibling HA2/HA3 modules).
-/

namespace AestheticMirrorDeepening

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.FiniteCounting
open HarmonyAesthetics
open AestheticCognitionMirror

/-! ## §1. Zero-Axiom `ℤ/mℤ` Modular Arithmetic over `Nat` -/

/-- For `0 < m`, `a % m < m`. -/
theorem mod_lt_of_pos {m : Nat} (hm : 0 < m) (a : Nat) : a % m < m :=
  (div_mod_decomp hm a).2

/-- For `0 < m`, `(a % m) % m = a % m`. -/
theorem mod_mod_of_pos {m : Nat} (hm : 0 < m) (a : Nat) : (a % m) % m = a % m :=
  mod_eq_self_of_lt hm (mod_lt_of_pos hm a)

/-- For `0 < m`, `(a % m + b) % m = (a + b) % m` (proved without `propext`). -/
theorem add_mod_left_of_pos {m : Nat} (hm : 0 < m) (a b : Nat) : (a % m + b) % m = (a + b) % m := by
  have hDecomp : a = (a / m) * m + a % m := (div_mod_decomp hm a).1
  have hSum : a + b = (a / m) * m + (a % m + b) :=
    (congrArg (· + b) hDecomp).trans (Nat.add_assoc ((a / m) * m) (a % m) b)
  exact (mod_mul_add_self hm (a % m + b) (a / m)).symm.trans
    (congrArg (· % m) hSum.symm)

/-- For `0 < m`, `(a + b % m) % m = (a + b) % m`. -/
theorem add_mod_right_of_pos {m : Nat} (hm : 0 < m) (a b : Nat) : (a + b % m) % m = (a + b) % m :=
  (congrArg (· % m) (Nat.add_comm a (b % m))).trans
    ((add_mod_left_of_pos hm b a).trans (congrArg (· % m) (Nat.add_comm b a)))

/-- For `0 < m`, `(a % m + b % m) % m = (a + b) % m`. -/
theorem add_mod_both_of_pos {m : Nat} (hm : 0 < m) (a b : Nat) :
    (a % m + b % m) % m = (a + b) % m :=
  (add_mod_right_of_pos hm (a % m) b).trans (add_mod_left_of_pos hm a b)

/-- Modular addition in `ℤ/mℤ`. -/
def addZ (m a b : Nat) : Nat := (a + b) % m

/-- Modular additive inverse in `ℤ/mℤ`. -/
def negZ (m a : Nat) : Nat := (m - a % m) % m

/-- Modular subtraction `a - b (mod m)` in `ℤ/mℤ`. -/
def subZ (m a b : Nat) : Nat := (a + (m - b % m)) % m

theorem addZ_lt {m : Nat} (hm : 0 < m) (a b : Nat) : addZ m a b < m :=
  mod_lt_of_pos hm (a + b)

theorem subZ_lt {m : Nat} (hm : 0 < m) (a b : Nat) : subZ m a b < m :=
  mod_lt_of_pos hm (a + (m - b % m))

theorem addZ_comm (m a b : Nat) : addZ m a b = addZ m b a :=
  congrArg (· % m) (Nat.add_comm a b)

theorem addZ_assoc {m : Nat} (hm : 0 < m) (a b c : Nat) :
    addZ m (addZ m a b) c = addZ m a (addZ m b c) := by
  show ((a + b) % m + c) % m = (a + (b + c) % m) % m
  rw [add_mod_left_of_pos hm (a + b) c, add_mod_right_of_pos hm a (b + c), Nat.add_assoc a b c]

theorem addZ_zero_mod (m a : Nat) : addZ m a 0 = a % m := rfl

theorem zero_addZ_mod (m a : Nat) : addZ m 0 a = a % m :=
  congrArg (· % m) (Nat.zero_add a)

theorem addZ_zero_of_lt {m : Nat} (hm : 0 < m) {a : Nat} (ha : a < m) : addZ m a 0 = a :=
  mod_eq_self_of_lt hm ha

theorem zero_addZ_of_lt {m : Nat} (hm : 0 < m) {a : Nat} (ha : a < m) : addZ m 0 a = a :=
  (zero_addZ_mod m a).trans (mod_eq_self_of_lt hm ha)

theorem addZ_mod_left {m : Nat} (hm : 0 < m) (a b : Nat) : addZ m (a % m) b = addZ m a b :=
  add_mod_left_of_pos hm a b

theorem addZ_mod_right {m : Nat} (hm : 0 < m) (a b : Nat) : addZ m a (b % m) = addZ m a b :=
  add_mod_right_of_pos hm a b

theorem add_compl_mod_eq {m : Nat} (hm : 0 < m) (b : Nat) :
    b + (m - b % m) = (b / m + 1) * m := by
  have hDecomp : b = (b / m) * m + b % m := (div_mod_decomp hm b).1
  have hLe : b % m ≤ m := Nat.le_of_lt (mod_lt_of_pos hm b)
  calc b + (m - b % m)
      = ((b / m) * m + b % m) + (m - b % m) := congrArg (· + (m - b % m)) hDecomp
    _ = (b / m) * m + (b % m + (m - b % m)) := Nat.add_assoc _ _ _
    _ = (b / m) * m + m := congrArg ((b / m) * m + ·) (Naturals.add_sub_of_le hLe)
    _ = (b / m + 1) * m := (Nat.succ_mul (b / m) m).symm

/-- `subZ m a a = 0` for `0 < m`. -/
theorem subZ_self {m : Nat} (hm : 0 < m) (a : Nat) : subZ m a a = 0 := by
  have hSum : a + (m - a % m) = (a / m + 1) * m + 0 :=
    (add_compl_mod_eq hm a).trans (Nat.add_zero _).symm
  show (a + (m - a % m)) % m = 0
  rw [hSum]
  exact (mod_mul_add_self hm 0 (a / m + 1)).trans (mod_eq_self_of_lt hm hm)

/-- Telescoping law in `ℤ/mℤ`: `(b - a) + (c - b) ≡ c - a (mod m)`. -/
theorem subZ_telescope {m : Nat} (hm : 0 < m) (a b c : Nat) :
    addZ m (subZ m b a) (subZ m c b) = subZ m c a := by
  show ((b + (m - a % m)) % m + (c + (m - b % m)) % m) % m = (c + (m - a % m)) % m
  rw [add_mod_both_of_pos hm (b + (m - a % m)) (c + (m - b % m))]
  have hSwap : (b + (m - a % m)) + (c + (m - b % m)) = (b + (m - b % m)) + (c + (m - a % m)) :=
    (congrArg ((b + (m - a % m)) + ·) (Nat.add_comm c (m - b % m))).trans
      ((Nat.add_add_add_comm b (m - a % m) (m - b % m) c).trans
        (congrArg ((b + (m - b % m)) + ·) (Nat.add_comm (m - a % m) c)))
  rw [hSwap, add_compl_mod_eq hm b]
  exact mod_mul_add_self hm (c + (m - a % m)) (b / m + 1)

/-- `(cur + d) - cur ≡ d (mod m)`. -/
theorem subZ_addZ_cancel {m : Nat} (hm : 0 < m) (cur d : Nat) :
    subZ m (addZ m cur d) cur = d % m := by
  show ((cur + d) % m + (m - cur % m)) % m = d % m
  rw [add_mod_left_of_pos hm (cur + d) (m - cur % m),
      Nat.add_right_comm cur d (m - cur % m),
      add_compl_mod_eq hm cur]
  exact mod_mul_add_self hm d (cur / m + 1)

/-- `b + (a - b) ≡ a (mod m)`. -/
theorem addZ_subZ_cancel {m : Nat} (hm : 0 < m) (a b : Nat) :
    addZ m b (subZ m a b) = a % m := by
  show (b + (a + (m - b % m)) % m) % m = a % m
  rw [add_mod_right_of_pos hm b (a + (m - b % m)),
      ← Nat.add_assoc b a (m - b % m),
      Nat.add_comm b a,
      Nat.add_assoc a b (m - b % m),
      Nat.add_comm a (b + (m - b % m)),
      add_compl_mod_eq hm b]
  exact mod_mul_add_self hm a (b / m + 1)

/-- Left cancellation for modular addition: `addZ m d x = addZ m d y → x % m = y % m`. -/
theorem addZ_left_cancel {m : Nat} (hm : 0 < m) {d x y : Nat}
    (hEq : addZ m d x = addZ m d y) : x % m = y % m := by
  have hSub := congrArg (fun z => subZ m z d) hEq
  have hx : subZ m (addZ m d x) d = x % m := subZ_addZ_cancel hm d x
  have hy : subZ m (addZ m d y) d = y % m := subZ_addZ_cancel hm d y
  exact hx.symm.trans (hSub.trans hy)

/-- Shift equivalence along integration: `addZ m d h = subZ m start cur ↔ h % m = subZ m start (addZ m cur d)`. -/
theorem subZ_shift_iff {m : Nat} (hm : 0 < m) (d h start cur : Nat) :
    addZ m d h = subZ m start cur ↔ h % m = subZ m start (addZ m cur d) := by
  have hTel : addZ m d (subZ m start (addZ m cur d)) = subZ m start cur := by
    have h1 : addZ m (d % m) (subZ m start (addZ m cur d)) =
        addZ m d (subZ m start (addZ m cur d)) :=
      addZ_mod_left hm d (subZ m start (addZ m cur d))
    have h2 : addZ m (subZ m (addZ m cur d) cur) (subZ m start (addZ m cur d)) =
        subZ m start cur :=
      subZ_telescope hm cur (addZ m cur d) start
    rw [subZ_addZ_cancel hm cur d] at h2
    exact h1.symm.trans h2
  refine ⟨fun hEq => ?_, fun hEq => ?_⟩
  · have hEq' : addZ m d (subZ m start (addZ m cur d)) = addZ m d h := hTel.trans hEq.symm
    exact (addZ_left_cancel hm hEq').symm.trans (mod_eq_self_of_lt hm (subZ_lt hm start (addZ m cur d)))
  · have hL : addZ m d h = addZ m d (h % m) := (addZ_mod_right hm d h).symm
    have hR : addZ m d (h % m) = addZ m d (subZ m start (addZ m cur d)) :=
      congrArg (addZ m d) hEq
    exact (hL.trans hR).trans hTel

/-! ## §2. `ℤ/mℤ` Cycle Holonomy, Potentials, and Gauge Freedom -/

/-- The `ℤ/mℤ` holonomy of a list of edge defects: the sum mod `m` around the cycle. -/
def holonomyZ (m : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => addZ m d (holonomyZ m ds)

/-- Every nonempty defect list has holonomy strictly below `m` when `0 < m`. -/
theorem holonomyZ_lt {m : Nat} (hm : 0 < m) (d : Nat) (ds : List Nat) :
    holonomyZ m (d :: ds) < m :=
  addZ_lt hm d (holonomyZ m ds)

/-- Edge coboundary values of the walk `cur, p₁, …, pₖ` closed back to `start` in `ℤ/mℤ`:
each edge `(u, v)` carries `subZ m v u = (v - u) mod m`. -/
def walkCoboundaryZ (m start : Nat) : Nat → List Nat → List Nat
  | cur, [] => [subZ m start cur]
  | cur, nxt :: rest => subZ m nxt cur :: walkCoboundaryZ m start nxt rest

/-- Edge coboundary values of the closed walk `start, p₁, …, pₖ, start` in `ℤ/mℤ`. -/
def cycleCoboundaryZ (m start : Nat) (rest : List Nat) : List Nat :=
  walkCoboundaryZ m start start rest

/-- Path-integrated `ℤ/mℤ` vertex potential from `cur`: each next vertex is `addZ m cur d`. -/
def integrateZ (m : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | _, [_] => []
  | cur, d :: d' :: ds => addZ m cur d :: integrateZ m (addZ m cur d) (d' :: ds)

theorem walkCoboundaryZ_length (m start : Nat) :
    ∀ (rest : List Nat) (cur : Nat), (walkCoboundaryZ m start cur rest).length = rest.length + 1
  | [], _ => rfl
  | nxt :: rest, _ => congrArg Nat.succ (walkCoboundaryZ_length m start rest nxt)

theorem walkCoboundaryZ_lt {m : Nat} (hm : 0 < m) (start : Nat) :
    ∀ (rest : List Nat) (cur x : Nat), x ∈ walkCoboundaryZ m start cur rest → x < m
  | [], cur, _, .head _ => subZ_lt hm start cur
  | [], _, _, .tail _ mem => absurd mem ListTests.not_mem_nil
  | nxt :: _, cur, _, .head _ => subZ_lt hm nxt cur
  | nxt :: rest, _, x, .tail _ mem => walkCoboundaryZ_lt hm start rest nxt x mem

theorem integrateZ_lt {m : Nat} (hm : 0 < m) :
    ∀ (ds : List Nat) (cur p : Nat), p ∈ integrateZ m cur ds → p < m
  | [], _, _, mem => absurd mem ListTests.not_mem_nil
  | [_], _, _, mem => absurd mem ListTests.not_mem_nil
  | d :: _ :: _, cur, _, .head _ => addZ_lt hm cur d
  | d :: d' :: ds, cur, p, .tail _ mem => integrateZ_lt hm (d' :: ds) (addZ m cur d) p mem

/-- **Telescoping in `ℤ/mℤ`.** The holonomy of `walkCoboundaryZ m start cur rest` is `subZ m start cur`. -/
theorem holonomyZ_walkCoboundary {m : Nat} (hm : 0 < m) (start : Nat) :
    ∀ (rest : List Nat) (cur : Nat),
      holonomyZ m (walkCoboundaryZ m start cur rest) = subZ m start cur
  | [], cur => addZ_zero_of_lt hm (subZ_lt hm start cur)
  | nxt :: rest, cur => by
    show addZ m (subZ m nxt cur) (holonomyZ m (walkCoboundaryZ m start nxt rest)) = subZ m start cur
    rw [holonomyZ_walkCoboundary hm start rest nxt]
    exact subZ_telescope hm cur nxt start

/-- **Every `ℤ/mℤ` vertex potential has holonomy zero mod `m`.** -/
theorem holonomyZ_cycleCoboundary {m : Nat} (hm : 0 < m) (start : Nat) (rest : List Nat) :
    holonomyZ m (cycleCoboundaryZ m start rest) = 0 :=
  (holonomyZ_walkCoboundary hm start rest start).trans (subZ_self hm start)

/-- **Path integration realizes the demanded edge defects mod `m`.** -/
theorem walkCoboundaryZ_integrate {m : Nat} (hm : 0 < m) (start : Nat) :
    ∀ (ds : List Nat) (d cur : Nat),
      holonomyZ m (d :: ds) = subZ m start cur →
      walkCoboundaryZ m start cur (integrateZ m cur (d :: ds)) = (d :: ds).map (· % m)
  | [], d, cur, hHol => by
    have hD : holonomyZ m [d] = d % m := addZ_zero_mod m d
    have hLast : subZ m start cur = d % m := hHol.symm.trans hD
    show [subZ m start cur] = [d % m]
    rw [hLast]
  | d' :: ds, d, cur, hHol => by
    have hTailMod : (holonomyZ m (d' :: ds)) % m = subZ m start (addZ m cur d) :=
      (subZ_shift_iff hm d (holonomyZ m (d' :: ds)) start cur).mp hHol
    have hTail : holonomyZ m (d' :: ds) = subZ m start (addZ m cur d) :=
      (mod_eq_self_of_lt hm (holonomyZ_lt hm d' ds)).symm.trans hTailMod
    have hRec := walkCoboundaryZ_integrate hm start ds d' (addZ m cur d) hTail
    have hHead : subZ m (addZ m cur d) cur = d % m := subZ_addZ_cancel hm cur d
    show subZ m (addZ m cur d) cur ::
        walkCoboundaryZ m start (addZ m cur d) (integrateZ m (addZ m cur d) (d' :: ds)) =
      d % m :: (d' :: ds).map (· % m)
    rw [hHead, hRec]

/-- Mapping `(· % m)` leaves lists with entries `< m` unchanged. -/
theorem map_mod_eq_self {m : Nat} (hm : 0 < m) :
    ∀ (xs : List Nat), (∀ x, x ∈ xs → x < m) → xs.map (· % m) = xs
  | [], _ => rfl
  | x :: xs, hLt =>
    have hx : x % m = x := mod_eq_self_of_lt hm (hLt x (.head xs))
    have hxs : xs.map (· % m) = xs := map_mod_eq_self hm xs (fun y hy => hLt y (.tail x hy))
    (congrArg (· :: xs.map (· % m)) hx).trans (congrArg (x :: ·) hxs)

theorem holonomyZ_map_mod {m : Nat} (hm : 0 < m) :
    ∀ xs : List Nat, holonomyZ m (xs.map (· % m)) = holonomyZ m xs
  | [] => rfl
  | x :: xs => by
    show addZ m (x % m) (holonomyZ m (xs.map (· % m))) = addZ m x (holonomyZ m xs)
    rw [holonomyZ_map_mod hm xs, addZ_mod_left hm x (holonomyZ m xs)]

/-- **Zero Cycle Sum Mod `m` iff a `ℤ/mℤ` Vertex Potential Exists (`zero_holonomy_mod_iff_potential_witness`):**
For any `m ≥ 2` and any nonempty defect list `d :: ds`, a `ℤ/mℤ` vertex potential (`start < m`,
`∀ p ∈ rest, p < m`) realizes `(d :: ds).map (· % m)` iff `holonomyZ m (d :: ds) = 0`. -/
theorem zero_holonomy_mod_iff_potential_witness {m : Nat} (hm : 2 ≤ m) (d : Nat) (ds : List Nat) :
    (∃ start : Nat, ∃ rest : List Nat,
      start < m ∧ (∀ p, p ∈ rest → p < m) ∧
      cycleCoboundaryZ m start rest = (d :: ds).map (· % m)) ↔
    holonomyZ m (d :: ds) = 0 := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  refine ⟨fun ⟨start, rest, _, _, hEq⟩ => ?_, fun hZero => ?_⟩
  · have hHol : holonomyZ m (cycleCoboundaryZ m start rest) = holonomyZ m ((d :: ds).map (· % m)) :=
      congrArg (holonomyZ m) hEq
    exact (holonomyZ_map_mod hmPos (d :: ds)).symm.trans
      (hHol.symm.trans (holonomyZ_cycleCoboundary hmPos start rest))
  · have hClose : holonomyZ m (d :: ds) = subZ m 0 0 :=
      hZero.trans (subZ_self hmPos 0).symm
    exact ⟨0, integrateZ m 0 (d :: ds), hmPos,
      fun p hp => integrateZ_lt hmPos (d :: ds) 0 p hp,
      walkCoboundaryZ_integrate hmPos 0 ds d 0 hClose⟩

/-- **Canonical-residue form (`zero_holonomy_canonical_iff_potential_witness`):**
When every defect entry lies in `{0, …, m - 1}`, a `ℤ/mℤ` vertex potential realizes `d :: ds`
literally iff `holonomyZ m (d :: ds) = 0`. -/
theorem zero_holonomy_canonical_iff_potential_witness {m : Nat} (hm : 2 ≤ m)
    (d : Nat) (ds : List Nat) (hCan : ∀ x, x ∈ d :: ds → x < m) :
    (∃ start : Nat, ∃ rest : List Nat,
      start < m ∧ (∀ p, p ∈ rest → p < m) ∧
      cycleCoboundaryZ m start rest = d :: ds) ↔
    holonomyZ m (d :: ds) = 0 := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  have hMap : (d :: ds).map (· % m) = d :: ds := map_mod_eq_self hmPos (d :: ds) hCan
  have hBase := zero_holonomy_mod_iff_potential_witness hm d ds
  rw [hMap] at hBase
  exact hBase

/-- **`m`-fold gauge freedom (`potential_witness_gauge_mod`):**
When `holonomyZ m (d :: ds) = 0`, integrating from ANY starting residue `start < m` yields a
valid `ℤ/mℤ` vertex potential. -/
theorem potential_witness_gauge_mod {m : Nat} (hm : 2 ≤ m) (d : Nat) (ds : List Nat)
    (hZero : holonomyZ m (d :: ds) = 0) (start : Nat) :
    (∀ p, p ∈ integrateZ m start (d :: ds) → p < m) ∧
    cycleCoboundaryZ m start (integrateZ m start (d :: ds)) = (d :: ds).map (· % m) := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  exact ⟨fun p hp => integrateZ_lt hmPos (d :: ds) start p hp,
    walkCoboundaryZ_integrate hmPos start ds d start (hZero.trans (subZ_self hmPos start).symm)⟩

/-! ## §3. Nonzero Holonomy Frustration Lower Bounds & Weighted Monotonicity -/

/-- `0` when `x ≡ y (mod m)`, else `1`. -/
def mismatchZ (m x y : Nat) : Nat := cond (Nat.beq (x % m) (y % m)) 0 1

/-- Number of edges at which two edge-defect lists differ mod `m`. -/
def hammingZ (m : Nat) : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, ys =>
    match ys with
    | [] => 0
    | y :: ys' => mismatchZ m x y + hammingZ m xs ys'

theorem mismatchZ_self (m a : Nat) : mismatchZ m a a = 0 := by
  show cond (Nat.beq (a % m) (a % m)) 0 1 = 0
  rw [beq_self (a % m)]
  rfl

theorem mismatchZ_congr_iff {m a b c d : Nat} (hIff : a % m = b % m ↔ c % m = d % m) :
    mismatchZ m a b = mismatchZ m c d := by
  show cond (Nat.beq (a % m) (b % m)) 0 1 = cond (Nat.beq (c % m) (d % m)) 0 1
  cases h1 : Nat.beq (a % m) (b % m) with
  | true =>
    cases h2 : Nat.beq (c % m) (d % m) with
    | true => rfl
    | false =>
      have hab : a % m = b % m := CoreHelpers.natBeq_true_iff.mp h1
      have hcd : c % m = d % m := hIff.mp hab
      have h2t : Nat.beq (c % m) (d % m) = true := CoreHelpers.natBeq_true_iff.mpr hcd
      exact absurd (h2t.symm.trans h2) Bool.noConfusion
  | false =>
    cases h2 : Nat.beq (c % m) (d % m) with
    | true =>
      have hcd : c % m = d % m := CoreHelpers.natBeq_true_iff.mp h2
      have hab : a % m = b % m := hIff.mpr hcd
      have h1t : Nat.beq (a % m) (b % m) = true := CoreHelpers.natBeq_true_iff.mpr hab
      exact absurd (h1t.symm.trans h1) Bool.noConfusion
    | false => rfl

/-- **The integrated potential misses only on the closing edge in `ℤ/mℤ`.** -/
theorem hammingZ_walk_integrate {m : Nat} (hm : 0 < m) (start : Nat) :
    ∀ (ds : List Nat) (d cur : Nat),
      hammingZ m (walkCoboundaryZ m start cur (integrateZ m cur (d :: ds))) (d :: ds) =
        mismatchZ m (subZ m start cur) (holonomyZ m (d :: ds))
  | [], d, cur => by
    show mismatchZ m (subZ m start cur) d + 0 = mismatchZ m (subZ m start cur) (addZ m d 0)
    exact mismatchZ_congr_iff
      ⟨fun h => h.trans (mod_eq_self_of_lt hm (mod_lt_of_pos hm d)).symm,
       fun h => h.trans (mod_eq_self_of_lt hm (mod_lt_of_pos hm d))⟩
  | d' :: ds, d, cur => by
    have hRec := hammingZ_walk_integrate hm start ds d' (addZ m cur d)
    have hHead : mismatchZ m (subZ m (addZ m cur d) cur) d = 0 := by
      rw [subZ_addZ_cancel hm cur d]
      have hModD : (d % m) % m = d % m := mod_mod_of_pos hm d
      exact (mismatchZ_congr_iff (a := d % m) (b := d) (c := d) (d := d)
        ⟨fun h => hModD.symm.trans h, fun h => hModD.trans h⟩).trans (mismatchZ_self m d)
    have hShift :
        mismatchZ m (subZ m start (addZ m cur d)) (holonomyZ m (d' :: ds)) =
        mismatchZ m (subZ m start cur) (addZ m d (holonomyZ m (d' :: ds))) := by
      refine mismatchZ_congr_iff ?_
      have h1 : (subZ m start (addZ m cur d)) % m = subZ m start (addZ m cur d) :=
        mod_eq_self_of_lt hm (subZ_lt hm start (addZ m cur d))
      have h2 : (holonomyZ m (d' :: ds)) % m = holonomyZ m (d' :: ds) :=
        mod_eq_self_of_lt hm (holonomyZ_lt hm d' ds)
      have h3 : (subZ m start cur) % m = subZ m start cur :=
        mod_eq_self_of_lt hm (subZ_lt hm start cur)
      have h4 : (addZ m d (holonomyZ m (d' :: ds))) % m = addZ m d (holonomyZ m (d' :: ds)) :=
        mod_eq_self_of_lt hm (addZ_lt hm d (holonomyZ m (d' :: ds)))
      rw [h1, h2, h3, h4]
      have hEq := subZ_shift_iff hm d (holonomyZ m (d' :: ds)) start cur
      rw [h2] at hEq
      exact ⟨fun he => (hEq.mpr he.symm).symm, fun he => (hEq.mp he.symm).symm⟩
    show mismatchZ m (subZ m (addZ m cur d) cur) d +
        hammingZ m (walkCoboundaryZ m start (addZ m cur d) (integrateZ m (addZ m cur d) (d' :: ds)))
          (d' :: ds) =
      mismatchZ m (subZ m start cur) (addZ m d (holonomyZ m (d' :: ds)))
    rw [hHead, Nat.zero_add, hRec]
    exact hShift

theorem eq_mod_of_hammingZ_zero {m : Nat} :
    ∀ (xs ys : List Nat), xs.length = ys.length → hammingZ m xs ys = 0 →
      xs.map (· % m) = ys.map (· % m)
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => Nat.noConfusion hLen
  | _ :: _, [], hLen, _ => Nat.noConfusion hLen
  | x :: xs, y :: ys, hLen, hZero => by
    have hHead0 : mismatchZ m x y = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right _ (hammingZ m xs ys)) (Nat.le_of_eq hZero))
    have hTail0 : hammingZ m xs ys = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left _ (mismatchZ m x y)) (Nat.le_of_eq hZero))
    have hEqMod : x % m = y % m := by
      cases hb : Nat.beq (x % m) (y % m) with
      | true => exact CoreHelpers.natBeq_true_iff.mp hb
      | false =>
        have hBad : (1 : Nat) = 0 := by
          change cond (Nat.beq (x % m) (y % m)) 0 1 = 0 at hHead0
          rw [hb] at hHead0
          exact hHead0
        exact Nat.noConfusion hBad
    have hRec := eq_mod_of_hammingZ_zero xs ys (Nat.succ.inj hLen) hTail0
    show x % m :: xs.map (· % m) = y % m :: ys.map (· % m)
    rw [hEqMod, hRec]

/-- **Nonzero `ℤ/mℤ` Holonomy Frustration Lower Bound (`nonzero_holonomy_cycle_frustration_lower_bound`):**
Whenever `holonomyZ m (d :: ds) ≠ 0` (`m ≥ 2`):
1. no `ℤ/mℤ` vertex potential realizes `(d :: ds).map (· % m)`;
2. every vertex potential `start, rest` of matching length leaves at least `1` edge unmet
   (`1 ≤ hammingZ m (cycleCoboundaryZ m start rest) (d :: ds)`);
3. the integrated potential attains the exact minimum `1`. -/
theorem nonzero_holonomy_cycle_frustration_lower_bound {m : Nat} (hm : 2 ≤ m)
    (d : Nat) (ds : List Nat) (hNonzero : holonomyZ m (d :: ds) ≠ 0) :
    (¬ ∃ start : Nat, ∃ rest : List Nat, cycleCoboundaryZ m start rest = (d :: ds).map (· % m)) ∧
    (∀ (start : Nat) (rest : List Nat), rest.length = ds.length →
      1 ≤ hammingZ m (cycleCoboundaryZ m start rest) (d :: ds)) ∧
    (∃ start : Nat, ∃ rest : List Nat,
      start < m ∧ (∀ p, p ∈ rest → p < m) ∧
      hammingZ m (cycleCoboundaryZ m start rest) (d :: ds) = 1) := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  have hNone : ¬ ∃ start : Nat, ∃ rest : List Nat,
      cycleCoboundaryZ m start rest = (d :: ds).map (· % m) := fun ⟨start, rest, hEq⟩ =>
    hNonzero ((zero_holonomy_mod_iff_potential_witness hm d ds).mp
      ⟨start % m, rest.map (· % m), mod_lt_of_pos hmPos start,
       fun p hp => match ListTests.mem_map_iff.mp hp with
         | ⟨q, _, hq⟩ => hq ▸ mod_lt_of_pos hmPos q,
       by
         have hSame : cycleCoboundaryZ m (start % m) (rest.map (· % m)) =
             cycleCoboundaryZ m start rest := by
           have aux : ∀ (r : List Nat) (c : Nat),
               walkCoboundaryZ m (start % m) (c % m) (r.map (· % m)) =
                 walkCoboundaryZ m start c r := by
             intro r
             induction r with
             | nil =>
               intro c
               show [subZ m (start % m) (c % m)] = [subZ m start c]
               have hs : subZ m (start % m) (c % m) = subZ m start c := by
                 show ((start % m) + (m - (c % m) % m)) % m = (start + (m - c % m)) % m
                 rw [mod_mod_of_pos hmPos c, add_mod_left_of_pos hmPos start (m - c % m)]
               rw [hs]
             | cons nxt r' ih =>
               intro c
               show subZ m (nxt % m) (c % m) :: walkCoboundaryZ m (start % m) (nxt % m) (r'.map (· % m)) =
                 subZ m nxt c :: walkCoboundaryZ m start nxt r'
               have he : subZ m (nxt % m) (c % m) = subZ m nxt c := by
                 show ((nxt % m) + (m - (c % m) % m)) % m = (nxt + (m - c % m)) % m
                 rw [mod_mod_of_pos hmPos c, add_mod_left_of_pos hmPos nxt (m - c % m)]
               rw [he, ih nxt]
           exact aux rest start
         exact hSame.trans hEq⟩)
  have hFloor : ∀ (start : Nat) (rest : List Nat), rest.length = ds.length →
      1 ≤ hammingZ m (cycleCoboundaryZ m start rest) (d :: ds) := by
    intro start rest hLen
    have hLenEq : (cycleCoboundaryZ m start rest).length = (d :: ds).length :=
      (walkCoboundaryZ_length m start rest start).trans (congrArg Nat.succ hLen)
    cases hHam : hammingZ m (cycleCoboundaryZ m start rest) (d :: ds) with
    | zero =>
      have hMapEq := eq_mod_of_hammingZ_zero (cycleCoboundaryZ m start rest) (d :: ds) hLenEq hHam
      have hSelf : (cycleCoboundaryZ m start rest).map (· % m) = cycleCoboundaryZ m start rest :=
        map_mod_eq_self hmPos (cycleCoboundaryZ m start rest)
          (fun x hx => walkCoboundaryZ_lt hmPos start rest start x hx)
      exact False.elim (hNone ⟨start, rest, hSelf.symm.trans hMapEq⟩)
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hMismatch : mismatchZ m (subZ m 0 0) (holonomyZ m (d :: ds)) = 1 := by
    rw [subZ_self hmPos 0]
    have hMod : holonomyZ m (d :: ds) % m = holonomyZ m (d :: ds) :=
      mod_eq_self_of_lt hmPos (holonomyZ_lt hmPos d ds)
    show cond (Nat.beq (0 % m) (holonomyZ m (d :: ds) % m)) 0 1 = 1
    rw [mod_eq_self_of_lt hmPos hmPos, hMod]
    cases hb : Nat.beq 0 (holonomyZ m (d :: ds)) with
    | false => rfl
    | true => exact absurd (CoreHelpers.natBeq_true_iff.mp hb).symm hNonzero
  have hOne : hammingZ m (cycleCoboundaryZ m 0 (integrateZ m 0 (d :: ds))) (d :: ds) = 1 :=
    (hammingZ_walk_integrate hmPos 0 ds d 0).trans hMismatch
  exact ⟨hNone, hFloor, ⟨0, integrateZ m 0 (d :: ds), hmPos,
    fun p hp => integrateZ_lt hmPos (d :: ds) 0 p hp, hOne⟩⟩

/-- Modular residual discrepancy on edge `k`: `δ k - (p (k + 1) - p k) (mod m)`. -/
def edgeResidualZ (m : Nat) (p δ : Nat → Nat) (k : Nat) : Nat :=
  subZ m (δ k) (subZ m (p (k + 1)) (p k))

/-- Total additive `Nat` residual discrepancy around a cycle of `L` edges. -/
def totalResidualZ (m L : Nat) (p δ : Nat → Nat) : Nat :=
  total (indexList L) (edgeResidualZ m p δ)

theorem total_coboundary_mod_eq {m : Nat} (hm : 0 < m) (p : Nat → Nat) :
    ∀ n : Nat,
      total (indexList n) (fun k => subZ m (p (k + 1)) (p k)) % m = subZ m (p n) (p 0)
  | 0 => (mod_eq_self_of_lt hm hm).trans (subZ_self hm (p 0)).symm
  | n + 1 => by
    show (subZ m (p (n + 1)) (p n) + total (indexList n) (fun k => subZ m (p (k + 1)) (p k))) % m =
      subZ m (p (n + 1)) (p 0)
    rw [← add_mod_right_of_pos hm (subZ m (p (n + 1)) (p n)) _,
        total_coboundary_mod_eq hm p n]
    exact (addZ_comm m _ _).trans (subZ_telescope hm (p 0) (p n) (p (n + 1)))

theorem total_coboundary_add_residual_mod {m : Nat} (hm : 0 < m) (p δ : Nat → Nat) :
    ∀ n : Nat,
      (total (indexList n) (fun k => subZ m (p (k + 1)) (p k)) +
        total (indexList n) (edgeResidualZ m p δ)) % m =
      holonomyZ m ((indexList n).map δ)
  | 0 => mod_eq_self_of_lt hm hm
  | n + 1 => by
    have hIh := total_coboundary_add_residual_mod hm p δ n
    let a := subZ m (p (n + 1)) (p n)
    let S₁ := total (indexList n) (fun k => subZ m (p (k + 1)) (p k))
    let b := edgeResidualZ m p δ n
    let S₂ := total (indexList n) (edgeResidualZ m p δ)
    have hRearr : (a + S₁) + (b + S₂) = (a + b) + (S₁ + S₂) :=
      Nat.add_add_add_comm a S₁ b S₂
    show ((a + S₁) + (b + S₂)) % m = addZ m (δ n) (holonomyZ m ((indexList n).map δ))
    rw [hRearr, ← add_mod_both_of_pos hm (a + b) (S₁ + S₂), hIh]
    have hCancel : (a + b) % m = (δ n) % m := addZ_subZ_cancel hm (δ n) (subZ m (p (n + 1)) (p n))
    rw [hCancel]
    exact addZ_mod_left hm (δ n) (holonomyZ m ((indexList n).map δ))

/-- **Modular Residual Lower Bound (`nonzero_holonomy_residual_lower_bound`):**
For any closed vertex assignment `p L = p 0`, the total `Nat` residual discrepancy satisfies
`totalResidualZ m L p δ % m = holonomyZ m ((indexList L).map δ)`, and therefore
`holonomyZ m ((indexList L).map δ) ≤ totalResidualZ m L p δ` (with `1 ≤ totalResidualZ` whenever
holonomy is nonzero mod `m`). -/
theorem nonzero_holonomy_residual_lower_bound {m : Nat} (hm : 2 ≤ m)
    (L : Nat) (p δ : Nat → Nat) (hClose : p L = p 0) :
    totalResidualZ m L p δ % m = holonomyZ m ((indexList L).map δ) ∧
    holonomyZ m ((indexList L).map δ) ≤ totalResidualZ m L p δ ∧
    (holonomyZ m ((indexList L).map δ) ≠ 0 → 1 ≤ totalResidualZ m L p δ) := by
  have hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
  let S₁ := total (indexList L) (fun k => subZ m (p (k + 1)) (p k))
  let S₂ := totalResidualZ m L p δ
  have hS₁ : S₁ % m = 0 := by
    change total (indexList L) (fun k => subZ m (p (k + 1)) (p k)) % m = 0
    rw [total_coboundary_mod_eq hmPos p L, hClose, subZ_self hmPos (p 0)]
  have hSum : (S₁ + S₂) % m = holonomyZ m ((indexList L).map δ) :=
    total_coboundary_add_residual_mod hmPos p δ L
  have hModEq : S₂ % m = holonomyZ m ((indexList L).map δ) := by
    have hL : (S₁ + S₂) % m = (S₁ % m + S₂) % m := (add_mod_left_of_pos hmPos S₁ S₂).symm
    rw [hS₁, Nat.zero_add] at hL
    exact hL.symm.trans hSum
  have hDecomp : S₂ = (S₂ / m) * m + S₂ % m := (div_mod_decomp hmPos S₂).1
  have hLe : holonomyZ m ((indexList L).map δ) ≤ S₂ := by
    rw [← hModEq]
    exact Nat.le_trans (Nat.le_add_left (S₂ % m) ((S₂ / m) * m)) (Nat.le_of_eq hDecomp.symm)
  have hOne : holonomyZ m ((indexList L).map δ) ≠ 0 → 1 ≤ S₂ := by
    intro hNz
    cases hVal : holonomyZ m ((indexList L).map δ) with
    | zero => exact absurd hVal hNz
    | succ k =>
      have hLeK : k + 1 ≤ S₂ := by rw [← hVal]; exact hLe
      exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) hLeK
  exact ⟨hModEq, hLe, hOne⟩

/-- Weighted discrepancy across an edge list: `∑ k ∈ edges, w k * err k`. -/
def weightedDiscrepancy (w err : Nat → Nat) (edges : List Nat) : Nat :=
  total edges (fun k => w k * err k)

theorem weightedDiscrepancy_mono_weights (err w₁ w₂ : Nat → Nat) :
    ∀ edges : List Nat, (∀ k, k ∈ edges → w₁ k ≤ w₂ k) →
      weightedDiscrepancy w₁ err edges ≤ weightedDiscrepancy w₂ err edges
  | [], _ => Nat.le_refl 0
  | k :: ks, hW =>
    Nat.add_le_add
      (Nat.mul_le_mul_right (err k) (hW k (.head ks)))
      (weightedDiscrepancy_mono_weights err w₁ w₂ ks (fun j hj => hW j (.tail k hj)))

theorem weightedDiscrepancy_mono_err (w err₁ err₂ : Nat → Nat) :
    ∀ edges : List Nat, (∀ k, k ∈ edges → err₁ k ≤ err₂ k) →
      weightedDiscrepancy w err₁ edges ≤ weightedDiscrepancy w err₂ edges
  | [], _ => Nat.le_refl 0
  | k :: ks, hE =>
    Nat.add_le_add
      (Nat.mul_le_mul_left (w k) (hE k (.head ks)))
      (weightedDiscrepancy_mono_err w err₁ err₂ ks (fun j hj => hE j (.tail k hj)))

theorem weightedDiscrepancy_scale (c : Nat) (w err : Nat → Nat) :
    ∀ edges : List Nat,
      weightedDiscrepancy (fun k => c * w k) err edges = c * weightedDiscrepancy w err edges
  | [] => (Nat.mul_zero c).symm
  | k :: ks => by
    show (c * w k) * err k + weightedDiscrepancy (fun j => c * w j) err ks =
      c * (w k * err k + weightedDiscrepancy w err ks)
    rw [weightedDiscrepancy_scale c w err ks, CoreHelpers.mul_add_nat c,
        Becoming.mul_assoc_nat c (w k) (err k)]

theorem weightedDiscrepancy_floor_ge_mul_total (wMin : Nat) (w err : Nat → Nat) :
    ∀ edges : List Nat, (∀ k, k ∈ edges → wMin ≤ w k) →
      wMin * total edges err ≤ weightedDiscrepancy w err edges
  | [], _ => by change wMin * 0 ≤ 0; rw [Nat.mul_zero]; exact Nat.le_refl 0
  | k :: ks, hW => by
    have hHead : wMin * err k ≤ w k * err k := Nat.mul_le_mul_right (err k) (hW k (.head ks))
    have hTail : wMin * total ks err ≤ weightedDiscrepancy w err ks :=
      weightedDiscrepancy_floor_ge_mul_total wMin w err ks (fun j hj => hW j (.tail k hj))
    show wMin * (err k + total ks err) ≤ w k * err k + weightedDiscrepancy w err ks
    rw [CoreHelpers.mul_add_nat]
    exact Nat.add_le_add hHead hTail

/-- **Weighted Discrepancy Monotonicity & Nonzero-Holonomy Lower Bound (`weighted_discrepancy_monotonicity`):**
1. Monotone in weights (`w₁ ≤ w₂`);
2. monotone in per-edge discrepancy (`err₁ ≤ err₂`);
3. scales linearly under weight multiplication;
4. for any cycle of length `L` with closed vertex assignment `p L = p 0`, nonzero `ℤ/mℤ` holonomy,
   and weight floor `wMin ≤ w k`, weighted modular residual discrepancy `edgeResidualZ m p δ` is at
   least `wMin * holonomyZ m ((indexList L).map δ)` (hence at least `wMin`). -/
theorem weighted_discrepancy_monotonicity {m : Nat} (hm : 2 ≤ m)
    (w₁ w₂ err₁ err₂ : Nat → Nat) (edges : List Nat) :
    ((∀ k, k ∈ edges → w₁ k ≤ w₂ k) →
      weightedDiscrepancy w₁ err₁ edges ≤ weightedDiscrepancy w₂ err₁ edges) ∧
    ((∀ k, k ∈ edges → err₁ k ≤ err₂ k) →
      weightedDiscrepancy w₁ err₁ edges ≤ weightedDiscrepancy w₁ err₂ edges) ∧
    (∀ c : Nat, weightedDiscrepancy (fun k => c * w₁ k) err₁ edges =
      c * weightedDiscrepancy w₁ err₁ edges) ∧
    (∀ (L wMin : Nat) (p δ : Nat → Nat),
      p L = p 0 → holonomyZ m ((indexList L).map δ) ≠ 0 →
      (∀ k, k ∈ indexList L → wMin ≤ w₁ k) →
      wMin * holonomyZ m ((indexList L).map δ) ≤
        weightedDiscrepancy w₁ (edgeResidualZ m p δ) (indexList L) ∧
      wMin ≤ weightedDiscrepancy w₁ (edgeResidualZ m p δ) (indexList L)) := by
  refine ⟨weightedDiscrepancy_mono_weights err₁ w₁ w₂ edges,
    weightedDiscrepancy_mono_err w₁ err₁ err₂ edges,
    fun c => weightedDiscrepancy_scale c w₁ err₁ edges,
    fun L wMin p δ hClose hNz hFloor => ?_⟩
  have hRes := nonzero_holonomy_residual_lower_bound hm L p δ hClose
  have hMul : wMin * holonomyZ m ((indexList L).map δ) ≤
      wMin * totalResidualZ m L p δ :=
    Nat.mul_le_mul_left wMin hRes.2.1
  have hFloorMul := weightedDiscrepancy_floor_ge_mul_total wMin w₁ (edgeResidualZ m p δ)
    (indexList L) hFloor
  have hMain : wMin * holonomyZ m ((indexList L).map δ) ≤
      weightedDiscrepancy w₁ (edgeResidualZ m p δ) (indexList L) :=
    Nat.le_trans hMul hFloorMul
  have hPos : 1 ≤ holonomyZ m ((indexList L).map δ) := by
    cases hVal : holonomyZ m ((indexList L).map δ) with
    | zero => exact absurd hVal hNz
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  have hWMin : wMin ≤ wMin * holonomyZ m ((indexList L).map δ) :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one wMin).symm) (Nat.mul_le_mul_left wMin hPos)
  exact ⟨hMain, Nat.le_trans hWMin hMain⟩

/-! ## §4. Lift to `Becoming.LinearGluing` over `Fin m` (`m ≥ 2`) -/

/-- Addition on `Fin m` (`0 < m`). -/
def addFin (m : Nat) (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨addZ m a.val b.val, addZ_lt hm a.val b.val⟩

/-- Subtraction on `Fin m` (`0 < m`). -/
def subFin (m : Nat) (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨subZ m a.val b.val, subZ_lt hm a.val b.val⟩

/-- `ℤ/mℤ` as commutative `Becoming.Amounts (Fin m)` with zero axioms. -/
def zmodAmounts (m : Nat) (hm : 0 < m) : Amounts (Fin m) :=
  Amounts.unordered ⟨0, hm⟩ (addFin m hm)
    (fun a b c => Fin.ext (addZ_assoc hm a.val b.val c.val))
    (fun a b => Fin.ext (addZ_comm m a.val b.val))
    (fun a => Fin.ext (zero_addZ_of_lt hm a.isLt))

/-- What vertex `c`, at value `g : Fin m`, contributes at walk position `j`. -/
def vertexMarkZ (m : Nat) (hm : 0 < m) (L c : Nat) (g : Fin m) (j : Nat) : Fin m :=
  cond (natEqb (wrapIndex L j) c) g ⟨0, hm⟩

theorem vertexMarkZ_closes (m : Nat) (hm : 0 < m) (L c : Nat) (g : Fin m) :
    vertexMarkZ m hm L c g L = vertexMarkZ m hm L c g 0 :=
  (congrArg (fun j => cond (natEqb j c) g ⟨0, hm⟩) (wrapIndex_top L)).trans
    (congrArg (fun j => cond (natEqb j c) g ⟨0, hm⟩) (wrapIndex_zero L)).symm

theorem telescope_zmod (m : Nat) (hm : 0 < m) (F : Nat → Fin m) : ∀ n : Nat,
    (zmodAmounts m hm).totalOf (indexList n) (fun k => subFin m hm (F (k + 1)) (F k)) =
      subFin m hm (F n) (F 0)
  | 0 => Fin.ext (subZ_self hm (F 0).val).symm
  | n + 1 => by
    show addFin m hm (subFin m hm (F (n + 1)) (F n))
        ((zmodAmounts m hm).totalOf (indexList n) (fun k => subFin m hm (F (k + 1)) (F k))) =
      subFin m hm (F (n + 1)) (F 0)
    rw [telescope_zmod m hm F n]
    exact Fin.ext ((addZ_comm m _ _).trans (subZ_telescope hm (F 0).val (F n).val (F (n + 1)).val))

theorem holonomyZ_map_eq_totalOf {m : Nat} (hm : 0 < m) {X : Type} (δ : X → Fin m) :
    ∀ l : List X,
      holonomyZ m (l.map (fun x => (δ x).val)) =
        ((zmodAmounts m hm).totalOf l δ).val
  | [] => rfl
  | x :: xs => by
    show addZ m (δ x).val (holonomyZ m (xs.map (fun y => (δ y).val))) =
      addZ m (δ x).val ((zmodAmounts m hm).totalOf xs δ).val
    rw [holonomyZ_map_eq_totalOf hm δ xs]

/-- The cycle of `L` edges with arbitrary `ℤ/mℤ` defect `δ k : Fin m` on edge `k`, as a
`Becoming.LinearSystem` over `zmodAmounts m hm`. -/
def cycleDefectSystemZ (m : Nat) (hm : 0 < m) (L : Nat) (δ : Nat → Fin m) :
    LinearSystem Nat Nat (Fin m) (zmodAmounts m hm) where
  claims := indexList L
  counts := fun _ _ => true
  part := fun k c g => subFin m hm (vertexMarkZ m hm L c g (k + 1)) (vertexMarkZ m hm L c g k)
  target := δ
  outside := fun _ _ _ hF => Bool.noConfusion hF

/-- The annihilating witness: every edge of the cycle once, read identically. -/
def cycleWitnessZ (m : Nat) (hm : 0 < m) (L : Nat) :
    List (Nat × Amounts.Additive (zmodAmounts m hm) (zmodAmounts m hm)) :=
  (indexList L).map (fun k => (k, Amounts.Additive.id (zmodAmounts m hm)))

theorem cycleWitnessZ_length (m : Nat) (hm : 0 < m) :
    ∀ L : Nat, (cycleWitnessZ m hm L).length = L
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (cycleWitnessZ_length m hm n)

theorem fst_mem_tagged {α β : Type} (t : β) :
    ∀ (l : List α) (w : α × β), w ∈ l.map (fun k => (k, t)) → w.1 ∈ l
  | [], w, hMem => by
    have hNil : w ∈ ([] : List (α × β)) := hMem
    cases hNil
  | x :: xs, w, hMem => by
    have hCons : w ∈ (x, t) :: xs.map (fun k => (k, t)) := hMem
    cases hCons with
    | head _ => exact List.Mem.head xs
    | tail _ hTail => exact List.Mem.tail x (fst_mem_tagged t xs w hTail)

/-- **Every edge once annihilates in `ℤ/mℤ`, for every `L` and every defect `δ`.** -/
theorem cycleWitnessZ_annihilates (m : Nat) (hm : 0 < m) (L : Nat) (δ : Nat → Fin m) :
    (cycleDefectSystemZ m hm L δ).Annihilates (cycleWitnessZ m hm L) := by
  intro c _ g
  have hMap :
      (zmodAmounts m hm).totalOf (cycleWitnessZ m hm L)
          (fun w => w.2.map ((cycleDefectSystemZ m hm L δ).part w.1 c g)) =
        (zmodAmounts m hm).totalOf (indexList L)
          (fun k => subFin m hm (vertexMarkZ m hm L c g (k + 1)) (vertexMarkZ m hm L c g k)) :=
    Amounts.totalOf_map (M := zmodAmounts m hm)
      (fun k : Nat => (k, Amounts.Additive.id (zmodAmounts m hm)))
      (fun w => w.2.map ((cycleDefectSystemZ m hm L δ).part w.1 c g))
      (indexList L)
  have hEnds : subFin m hm (vertexMarkZ m hm L c g L) (vertexMarkZ m hm L c g 0) = ⟨0, hm⟩ :=
    (congrArg (fun b => subFin m hm b (vertexMarkZ m hm L c g 0)) (vertexMarkZ_closes m hm L c g)).trans
      (Fin.ext (subZ_self hm (vertexMarkZ m hm L c g 0).val))
  exact hMap.trans ((telescope_zmod m hm (vertexMarkZ m hm L c g) L).trans hEnds)

/-- **`ℤ/mℤ` Gluing Contradiction (`general_zmod_cycle_gluing_contradiction`):**
Whenever the `ℤ/mℤ` holonomy of `(indexList L).map (fun k => (δ k).val)` is nonzero:
1. `cycleWitnessZ m hm L` is a `Becoming.LinearSystem.Contradicts` witness;
2. no `ℤ/mℤ` vertex assignment meets every edge;
3. every `ℤ/mℤ` vertex assignment meets at most `L - 1` of the `L` edges. -/
theorem general_zmod_cycle_gluing_contradiction {m : Nat} (hm : 2 ≤ m) (L : Nat)
    (δ : Nat → Fin m)
    (hNonzero : holonomyZ m ((indexList L).map (fun k => (δ k).val)) ≠ 0) :
    let hmPos : 0 < m := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hm
    (cycleDefectSystemZ m hmPos L δ).Contradicts (cycleWitnessZ m hmPos L) ∧
    (∀ v : Nat → Fin m,
      ¬ ∀ k : Nat, k ∈ indexList L → (cycleDefectSystemZ m hmPos L δ).support k v) ∧
    (∀ v : Nat → Fin m,
      total (cycleWitnessZ m hmPos L)
        (fun w => cond ((cycleDefectSystemZ m hmPos L δ).met w.1 v) 1 0) + 1 ≤ L) := by
  intro hmPos
  have hTarget :
      (zmodAmounts m hmPos).totalOf (cycleWitnessZ m hmPos L)
          (fun w => w.2.map ((cycleDefectSystemZ m hmPos L δ).target w.1)) =
        (zmodAmounts m hmPos).totalOf (indexList L) δ :=
    Amounts.totalOf_map (M := zmodAmounts m hmPos)
      (fun k : Nat => (k, Amounts.Additive.id (zmodAmounts m hmPos)))
      (fun w => w.2.map ((cycleDefectSystemZ m hmPos L δ).target w.1))
      (indexList L)
  have hContra : (cycleDefectSystemZ m hmPos L δ).Contradicts (cycleWitnessZ m hmPos L) := by
    refine ⟨cycleWitnessZ_annihilates m hmPos L δ, ?_⟩
    intro hZero
    have hVal : ((zmodAmounts m hmPos).totalOf (indexList L) δ).val = 0 :=
      congrArg Fin.val (hTarget.symm.trans hZero)
    exact hNonzero ((holonomyZ_map_eq_totalOf hmPos δ (indexList L)).trans hVal)
  have hUnmet : ∀ v : Nat → Fin m,
      ¬ ∀ k : Nat, k ∈ indexList L → (cycleDefectSystemZ m hmPos L δ).support k v :=
    fun v hAll =>
      LinearSystem.not_all_met hContra v
        (fun w hw => hAll w.1 (fst_mem_tagged (Amounts.Additive.id (zmodAmounts m hmPos))
          (indexList L) w hw))
  have hCount : ∀ v : Nat → Fin m,
      total (cycleWitnessZ m hmPos L)
        (fun w => cond ((cycleDefectSystemZ m hmPos L δ).met w.1 v) 1 0) + 1 ≤ L :=
    fun v => Nat.le_trans (LinearSystem.met_le hContra v)
      (Nat.le_of_eq (cycleWitnessZ_length m hmPos L))
  exact ⟨hContra, hUnmet, hCount⟩

/-! ## §5. Recovering HA2's Binary (`m = 2`) XOR Holonomy as an Instance -/

/-- Canonical embedding `Bool → ℤ/2ℤ` (`false ↦ 0`, `true ↦ 1`). -/
def boolToZ2 (b : Bool) : Nat := cond b 1 0

/-- Canonical projection `ℤ/2ℤ → Bool` (`n ≡ 1 mod 2 ↦ true`, else `false`). -/
def z2ToBool (n : Nat) : Bool := Nat.beq (n % 2) 1

theorem boolToZ2_lt_two : ∀ b : Bool, boolToZ2 b < 2
  | false => Nat.succ_pos 1
  | true => Nat.lt_succ_self 1

theorem boolToZ2_inj : ∀ {a b : Bool}, boolToZ2 a = boolToZ2 b → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl
  | false, true, h => absurd h (fun e => Nat.noConfusion e)
  | true, false, h => absurd h (fun e => Nat.noConfusion e)

theorem boolToZ2_z2ToBool_of_lt : ∀ {n : Nat}, n < 2 → boolToZ2 (z2ToBool n) = n
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, hLt => absurd hLt (Nat.not_lt_of_le (Nat.le_add_left 2 k))

theorem map_boolToZ2_inj : ∀ {xs ys : List Bool}, xs.map boolToZ2 = ys.map boolToZ2 → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    have hCons : boolToZ2 x :: xs.map boolToZ2 = boolToZ2 y :: ys.map boolToZ2 := h
    injection hCons with hHd hTl
    rw [boolToZ2_inj hHd, map_boolToZ2_inj hTl]

theorem boolToZ2_xor (a b : Bool) :
    boolToZ2 (xor a b) = addZ 2 (boolToZ2 a) (boolToZ2 b) := by
  cases a <;> cases b <;> rfl

theorem boolToZ2_sub (a b : Bool) :
    boolToZ2 (xor a b) = subZ 2 (boolToZ2 a) (boolToZ2 b) := by
  cases a <;> cases b <;> rfl

theorem holonomy_eq_holonomyZ2 :
    ∀ ds : List Bool, boolToZ2 (holonomy ds) = holonomyZ 2 (ds.map boolToZ2)
  | [] => rfl
  | d :: ds => by
    show boolToZ2 (xor d (holonomy ds)) = addZ 2 (boolToZ2 d) (holonomyZ 2 (ds.map boolToZ2))
    rw [boolToZ2_xor d (holonomy ds), holonomy_eq_holonomyZ2 ds]

theorem walkCoboundary_eq_walkCoboundaryZ2 (start : Bool) :
    ∀ (rest : List Bool) (cur : Bool),
      (walkCoboundary start cur rest).map boolToZ2 =
        walkCoboundaryZ 2 (boolToZ2 start) (boolToZ2 cur) (rest.map boolToZ2)
  | [], cur => by
    show [boolToZ2 (xor cur start)] = [subZ 2 (boolToZ2 start) (boolToZ2 cur)]
    rw [Bool.xor_comm cur start, boolToZ2_sub start cur]
  | nxt :: rest, cur => by
    show boolToZ2 (xor cur nxt) :: (walkCoboundary start nxt rest).map boolToZ2 =
      subZ 2 (boolToZ2 nxt) (boolToZ2 cur) ::
        walkCoboundaryZ 2 (boolToZ2 start) (boolToZ2 nxt) (rest.map boolToZ2)
    rw [Bool.xor_comm cur nxt, boolToZ2_sub nxt cur, walkCoboundary_eq_walkCoboundaryZ2 start rest nxt]

theorem cycleCoboundary_eq_cycleCoboundaryZ2 (start : Bool) (rest : List Bool) :
    (cycleCoboundary start rest).map boolToZ2 =
      cycleCoboundaryZ 2 (boolToZ2 start) (rest.map boolToZ2) :=
  walkCoboundary_eq_walkCoboundaryZ2 start rest start

theorem mismatch_eq_mismatchZ2 : ∀ x y : Bool, mismatch x y = mismatchZ 2 (boolToZ2 x) (boolToZ2 y)
  | false, false => rfl
  | false, true => rfl
  | true, false => rfl
  | true, true => rfl

theorem hamming_eq_hammingZ2 :
    ∀ (xs ys : List Bool),
      hammingDistance xs ys = hammingZ 2 (xs.map boolToZ2) (ys.map boolToZ2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    show mismatch x y + hammingDistance xs ys =
      mismatchZ 2 (boolToZ2 x) (boolToZ2 y) + hammingZ 2 (xs.map boolToZ2) (ys.map boolToZ2)
    rw [mismatch_eq_mismatchZ2 x y, hamming_eq_hammingZ2 xs ys]

/-- **HA2 Binary (`m = 2`) XOR Holonomy Bridge (`ha2_xor_holonomy_recovered_from_zmod`):**
Specializing `zero_holonomy_canonical_iff_potential_witness` and
`nonzero_holonomy_cycle_frustration_lower_bound` to `m = 2` recovers:
1. HA2's `zero_holonomy_iff_potential_witness`: `cycleCoboundary` realizes `d :: ds` iff
   `holonomy (d :: ds) = false`;
2. the binary frustration core: odd holonomy forbids any `Bool` potential and attains
   `hammingDistance = 1` via `integrateZ 2` (with length matching `ds.length`);
3. HA2's `frustrated_triangle_no_zero_discrepancy` packaged alongside the `m = 2` specialization. -/
theorem ha2_xor_holonomy_recovered_from_zmod :
    (∀ (d : Bool) (ds : List Bool),
      (∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds) ↔
        holonomy (d :: ds) = false) ∧
    (∀ (d : Bool) (ds : List Bool), holonomy (d :: ds) = true →
      (¬ ∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds) ∧
      (∃ start : Bool, ∃ rest : List Bool,
        hammingDistance (cycleCoboundary start rest) (d :: ds) = 1)) ∧
    (∀ d01 d12 d20 : Bool, holonomy [d01, d12, d20] = true →
      (∀ a b c : Bool, ¬ (xor a b = d01 ∧ xor b c = d12 ∧ xor c a = d20)) ∧
      (∀ a b c : Bool, 1 ≤ triangleDiscrepancy d01 d12 d20 a b c) ∧
      (∃ a b c : Bool, triangleDiscrepancy d01 d12 d20 a b c = 1)) := by
  have hZero : ∀ (d : Bool) (ds : List Bool),
      (∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds) ↔
        holonomy (d :: ds) = false := by
    intro d ds
    have hCan : ∀ x, x ∈ (d :: ds).map boolToZ2 → x < 2 := fun x hx =>
      match ListTests.mem_map_iff.mp hx with
      | ⟨b, _, hb⟩ => hb ▸ boolToZ2_lt_two b
    have hZ2 := zero_holonomy_canonical_iff_potential_witness (m := 2) (Nat.le_refl 2)
      (boolToZ2 d) (ds.map boolToZ2) hCan
    refine ⟨fun ⟨start, rest, hEq⟩ => ?_, fun hFalse => ?_⟩
    · have hEq2 : cycleCoboundaryZ 2 (boolToZ2 start) (rest.map boolToZ2) = (d :: ds).map boolToZ2 :=
        (cycleCoboundary_eq_cycleCoboundaryZ2 start rest).symm.trans (congrArg (List.map boolToZ2) hEq)
      have hHol0 : holonomyZ 2 ((d :: ds).map boolToZ2) = 0 :=
        hZ2.mp ⟨boolToZ2 start, rest.map boolToZ2, boolToZ2_lt_two start,
          fun p hp => match ListTests.mem_map_iff.mp hp with
            | ⟨b, _, hb⟩ => hb ▸ boolToZ2_lt_two b, hEq2⟩
      have hB : boolToZ2 (holonomy (d :: ds)) = 0 := (holonomy_eq_holonomyZ2 (d :: ds)).trans hHol0
      cases hH : holonomy (d :: ds) with
      | false => rfl
      | true =>
        rw [hH] at hB
        exact absurd hB (fun e => Nat.noConfusion e)
    · have hHol0 : holonomyZ 2 ((d :: ds).map boolToZ2) = 0 := by
        rw [← holonomy_eq_holonomyZ2 (d :: ds), hFalse]
        rfl
      obtain ⟨startN, restN, hStartLt, hRestLt, hEq2⟩ := hZ2.mpr hHol0
      have hStartEq : boolToZ2 (z2ToBool startN) = startN := boolToZ2_z2ToBool_of_lt hStartLt
      have hRestEq : (restN.map z2ToBool).map boolToZ2 = restN := by
        have aux : ∀ l : List Nat, (∀ p, p ∈ l → p < 2) → (l.map z2ToBool).map boolToZ2 = l := by
          intro l hl
          induction l with
          | nil => rfl
          | cons a as ih =>
            have ha := boolToZ2_z2ToBool_of_lt (hl a (.head as))
            have has := ih (fun y hy => hl y (.tail a hy))
            show boolToZ2 (z2ToBool a) :: (as.map z2ToBool).map boolToZ2 = a :: as
            rw [ha, has]
        exact aux restN hRestLt
      have hCob : (cycleCoboundary (z2ToBool startN) (restN.map z2ToBool)).map boolToZ2 =
          (d :: ds).map boolToZ2 := by
        rw [cycleCoboundary_eq_cycleCoboundaryZ2, hStartEq, hRestEq]
        exact hEq2
      exact ⟨z2ToBool startN, restN.map z2ToBool, map_boolToZ2_inj hCob⟩
  have hOdd : ∀ (d : Bool) (ds : List Bool), holonomy (d :: ds) = true →
      (¬ ∃ start : Bool, ∃ rest : List Bool, cycleCoboundary start rest = d :: ds) ∧
      (∃ start : Bool, ∃ rest : List Bool,
        hammingDistance (cycleCoboundary start rest) (d :: ds) = 1) := by
    intro d ds hTrue
    have hNz : holonomyZ 2 ((d :: ds).map boolToZ2) ≠ 0 := by
      rw [← holonomy_eq_holonomyZ2 (d :: ds), hTrue]
      exact fun e => Nat.noConfusion e
    have hF := nonzero_holonomy_cycle_frustration_lower_bound (m := 2) (Nat.le_refl 2)
      (boolToZ2 d) (ds.map boolToZ2) hNz
    refine ⟨fun hEx => Bool.noConfusion (hTrue.symm.trans ((hZero d ds).mp hEx)), ?_⟩
    obtain ⟨startN, restN, hStartLt, hRestLt, hHam1⟩ := hF.2.2
    have hStartEq : boolToZ2 (z2ToBool startN) = startN := boolToZ2_z2ToBool_of_lt hStartLt
    have hRestEq : (restN.map z2ToBool).map boolToZ2 = restN := by
      have aux : ∀ l : List Nat, (∀ p, p ∈ l → p < 2) → (l.map z2ToBool).map boolToZ2 = l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as ih =>
          have ha := boolToZ2_z2ToBool_of_lt (hl a (.head as))
          have has := ih (fun y hy => hl y (.tail a hy))
          show boolToZ2 (z2ToBool a) :: (as.map z2ToBool).map boolToZ2 = a :: as
          rw [ha, has]
      exact aux restN hRestLt
    refine ⟨z2ToBool startN, restN.map z2ToBool, ?_⟩
    rw [hamming_eq_hammingZ2, cycleCoboundary_eq_cycleCoboundaryZ2, hStartEq, hRestEq]
    exact hHam1
  have hTri : ∀ d01 d12 d20 : Bool, holonomy [d01, d12, d20] = true →
      (∀ a b c : Bool, ¬ (xor a b = d01 ∧ xor b c = d12 ∧ xor c a = d20)) ∧
      (∀ a b c : Bool, 1 ≤ triangleDiscrepancy d01 d12 d20 a b c) ∧
      (∃ a b c : Bool, triangleDiscrepancy d01 d12 d20 a b c = 1) :=
    fun d01 d12 d20 hT => frustrated_triangle_no_zero_discrepancy d01 d12 d20 hT
  exact ⟨hZero, hOdd, hTri⟩

end AestheticMirrorDeepening
