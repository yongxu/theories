import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Observation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Quantitative Coboundary Expansion and Local Triangle Testing on Finite Complexes

**Main theorem.** `coboundaryExpanderLocalDetectionFloor`: on any finite simplicial 2-complex with
positive 1-coboundary expansion constant `h`, every 1-cochain at Hamming distance at least `d > 0`
from the space of global coboundaries violates at least `h * d` local triangle checks, ensuring at
least one violated triangle and a uniform random triangle spot-check detection probability at least
`h * d / |T|`.

**Main theorem.** `coboundaryExpansionSharpnessWitness`: on the same 4-vertex, 6-edge 1-skeleton,
the filled tetrahedron `filledK4Complex` (4 triangles) achieves exact coboundary expansion constant
`h = 2` (sharp), whereas the hollow complex `hollowK4Complex` (2 triangles) admits a globally
inconsistent 1-cochain with zero local triangle violations, producing a `FiniteLog.PrefixSplit` that
silences every sound local-check alarm and collapses coboundary expansion to zero.

## Original Question

When a distributed 1-cochain assignment `g : E → Bool` on a finite 2-complex is globally
inconsistent (cannot be glued as `coboundary0 f` from any 0-cochain `f : V → Bool`), what
quantitative fraction of local 2-cell (triangle) parity checks `coboundary1 g t` must fail?

This module complements `Dao.Core.Structure.HypergraphGluing` (which establishes exact 0/1 gluing
criteria on join trees, principal bundles, and parity systems) with a quantitative local-testability
lower bound over `𝔽₂` cochain complexes and finite separation witnesses.

## Source -> Transformation -> Cost Ledger

- **Source (explicit premises)**: A finite `𝔽₂` 2-complex `Simplicial2Complex V E T` whose triangle
  boundaries close (`boundaryClosed`), together with an explicit coboundary expansion constant
  `h > 0` (`CoboundaryExpander`) and a global Hamming distance floor `DistAtLeast` (`d > 0`).
- **Transformation (mechanism)**: The linear `𝔽₂` cochain complex `C⁰ → C¹ → C²` satisfies
  `coboundary_sq_zero` (`δ₁ ∘ δ₀ = 0`), so local triangle violations depend only on the cohomology
  class of `g`. Under `CoboundaryExpander C h`, global distance `d` from `im δ₀` converts linearly
  into at least `h * d` violated local triangle checks, amplifying to exponentially decaying miss
  probability `(1 - h * d / |T|)^k` under `k` independent uniform triangle spot-checks
  (`coboundaryExpanderSpotCheckMissBound`).
- **Cost and baseline contrast**: Local consistency checks alone do not yield positive detection.
  Removing 1 triangle from `filledK4Complex` leaves a contractible 2-disk with trivial first
  cohomology, whereas removing 2 triangles (`hollowK4Complex`, same 4 vertices and 6 edges) opens a
  non-trivial 1-cycle whose cocycle witness passes every local check (`triViolations = 0`) while
  staying at distance `1` from every global coboundary. Positive local testability pays the
  topological cost of 2-cell coverage that quantitatively fills every 1-cycle.

## Honest Scope

- **Assumes.** Finite vertex, edge, and triangle index types, `𝔽₂` (Boolean parity) cochains, and an
  explicit coboundary expansion constant `h` in the general floor theorem.
- **Does not show.** Existence of infinite families of bounded-degree coboundary expanders in
  dimension 2 or higher, derivation of `h > 0` from local 1-skeleton degree alone, or non-abelian /
  real-valued approximate gluing.
-/

namespace Dao.Analysis.Geometry.CoboundaryLocalTesting

open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Observation

/-! ## 1. Finite `𝔽₂` 2-Complexes & Cochain Complex -/

/-- An edge `e` has unordered boundary endpoints `{u, v}`. -/
def HasEndpoints {V E : Type*} (eSrc eDst : E → V) (e : E) (u v : V) : Prop :=
  (eSrc e = u ∧ eDst e = v) ∨ (eSrc e = v ∧ eDst e = u)

/-- A finite simplicial 2-complex specified by vertex, edge, and triangle index types, edge
endpoints `eSrc` / `eDst`, triangle boundary edges `tE0` / `tE1` / `tE2`, and orientation-free
triangle boundary closure (each triangle's three edges meet pairwise at three vertices
`v0, v1, v2`, so every vertex appears an even number of times in `∂₁ (∂₂ t)`). -/
structure Simplicial2Complex (V E T : Type*) [Fintype V] [Fintype E] [Fintype T] where
  eSrc : E → V
  eDst : E → V
  tE0 : T → E
  tE1 : T → E
  tE2 : T → E
  boundaryClosed : ∀ t : T, ∃ v0 v1 v2 : V,
    HasEndpoints eSrc eDst (tE0 t) v0 v1 ∧
    HasEndpoints eSrc eDst (tE1 t) v1 v2 ∧
    HasEndpoints eSrc eDst (tE2 t) v2 v0

/-- Construct a `Simplicial2Complex` directly from cyclically oriented triangle boundaries
`v0 → v1 → v2 → v0`. -/
def Simplicial2Complex.ofCyclic {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]
    (eSrc eDst : E → V) (tE0 tE1 tE2 : T → E)
    (hCyclic : ∀ t : T,
      eDst (tE0 t) = eSrc (tE1 t) ∧
      eDst (tE1 t) = eSrc (tE2 t) ∧
      eDst (tE2 t) = eSrc (tE0 t)) : Simplicial2Complex V E T where
  eSrc := eSrc
  eDst := eDst
  tE0 := tE0
  tE1 := tE1
  tE2 := tE2
  boundaryClosed t := by
    rcases hCyclic t with ⟨h01, h12, h20⟩
    exact ⟨eSrc (tE0 t), eSrc (tE1 t), eSrc (tE2 t),
      Or.inl ⟨rfl, h01⟩, Or.inl ⟨rfl, h12⟩, Or.inl ⟨rfl, h20⟩⟩

section Cochains

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]

/-- 0-coboundary operator `δ₀ : C⁰(X, 𝔽₂) → C¹(X, 𝔽₂)`. -/
def Simplicial2Complex.coboundary0 (C : Simplicial2Complex V E T) (f : V → Bool) (e : E) : Bool :=
  xor (f (C.eSrc e)) (f (C.eDst e))

/-- 1-coboundary operator `δ₁ : C¹(X, 𝔽₂) → C²(X, 𝔽₂)` (local triangle parity check). -/
def Simplicial2Complex.coboundary1 (C : Simplicial2Complex V E T) (g : E → Bool) (t : T) : Bool :=
  xor (g (C.tE0 t)) (xor (g (C.tE1 t)) (g (C.tE2 t)))

/-- Top-level alias for `Simplicial2Complex.coboundary0`. -/
abbrev coboundary0 (C : Simplicial2Complex V E T) (f : V → Bool) (e : E) : Bool :=
  C.coboundary0 f e

/-- Top-level alias for `Simplicial2Complex.coboundary1`. -/
abbrev coboundary1 (C : Simplicial2Complex V E T) (g : E → Bool) (t : T) : Bool :=
  C.coboundary1 g t

private theorem coboundary0OfHasEndpoints (C : Simplicial2Complex V E T)
    {f : V → Bool} {e : E} {u v : V} (h : HasEndpoints C.eSrc C.eDst e u v) :
    C.coboundary0 f e = xor (f u) (f v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [Simplicial2Complex.coboundary0, h1, h2]
  · simp [Simplicial2Complex.coboundary0, h1, h2, Bool.xor_comm]

/-- Exact chain-complex identity `δ₁ ∘ δ₀ = 0`: every globally consistent 1-cochain
`coboundary0 f` passes every local triangle check. -/
theorem coboundary_sq_zero (C : Simplicial2Complex V E T) (f : V → Bool) (t : T) :
    C.coboundary1 (C.coboundary0 f) t = false := by
  rcases C.boundaryClosed t with ⟨v0, v1, v2, h0, h1, h2⟩
  simp only [Simplicial2Complex.coboundary1,
    coboundary0OfHasEndpoints C h0,
    coboundary0OfHasEndpoints C h1,
    coboundary0OfHasEndpoints C h2]
  cases f v0 <;> cases f v1 <;> cases f v2 <;> rfl

/-- `δ₀` is `𝔽₂`-linear. -/
theorem coboundary0Xor (C : Simplicial2Complex V E T) (f₁ f₂ : V → Bool) (e : E) :
    C.coboundary0 (fun v => xor (f₁ v) (f₂ v)) e = xor (C.coboundary0 f₁ e) (C.coboundary0 f₂ e) := by
  simp only [Simplicial2Complex.coboundary0]
  cases f₁ (C.eSrc e) <;> cases f₂ (C.eSrc e) <;> cases f₁ (C.eDst e) <;> cases f₂ (C.eDst e) <;> rfl

/-- `δ₁` is `𝔽₂`-linear. -/
theorem coboundary1Xor (C : Simplicial2Complex V E T) (g₁ g₂ : E → Bool) (t : T) :
    C.coboundary1 (fun e => xor (g₁ e) (g₂ e)) t = xor (C.coboundary1 g₁ t) (C.coboundary1 g₂ t) := by
  simp only [Simplicial2Complex.coboundary1]
  cases g₁ (C.tE0 t) <;> cases g₂ (C.tE0 t) <;>
  cases g₁ (C.tE1 t) <;> cases g₂ (C.tE1 t) <;>
  cases g₁ (C.tE2 t) <;> cases g₂ (C.tE2 t) <;> rfl

/-- Adding a 0-coboundary leaves every local triangle check invariant. -/
theorem coboundary1XorCoboundary0 (C : Simplicial2Complex V E T)
    (g : E → Bool) (f : V → Bool) (t : T) :
    C.coboundary1 (fun e => xor (g e) (C.coboundary0 f e)) t = C.coboundary1 g t := by
  rw [coboundary1Xor, coboundary_sq_zero, Bool.xor_false]

/-- The zero 0-cochain has zero coboundary. -/
theorem coboundary0False (C : Simplicial2Complex V E T) (e : E) :
    C.coboundary0 (fun _ => false) e = false := rfl

/-- The zero 1-cochain passes every local triangle check. -/
theorem coboundary1False (C : Simplicial2Complex V E T) (t : T) :
    C.coboundary1 (fun _ => false) t = false := rfl

/-! ## 2. Hamming Weight, Distance to Global Consistency & Coboundary Expansion -/

/-- Hamming weight of a 1-cochain `g : E → Bool`. -/
def edgeWeight (g : E → Bool) : ℕ :=
  (Finset.univ.filter (fun e => g e = true)).card

/-- Number of local triangles whose parity check fails (`coboundary1 g t = true`). -/
def Simplicial2Complex.triViolations (C : Simplicial2Complex V E T) (g : E → Bool) : ℕ :=
  (Finset.univ.filter (fun t => C.coboundary1 g t = true)).card

/-- Top-level alias for `Simplicial2Complex.triViolations`. -/
abbrev triViolations (C : Simplicial2Complex V E T) (g : E → Bool) : ℕ :=
  C.triViolations g

/-- A 1-cochain is globally consistent (a 1-coboundary) if it equals `coboundary0 f` for some
0-cochain `f : V → Bool`. -/
def Simplicial2Complex.IsCoboundary (C : Simplicial2Complex V E T) (g : E → Bool) : Prop :=
  ∃ f : V → Bool, g = C.coboundary0 f

/-- A 1-cochain is a 1-cocycle if it passes every local triangle check. -/
def Simplicial2Complex.IsCocycle (C : Simplicial2Complex V E T) (g : E → Bool) : Prop :=
  ∀ t : T, C.coboundary1 g t = false

/-- A 1-cochain `g` is at Hamming distance at least `d` from every global coboundary `coboundary0 f`. -/
def Simplicial2Complex.DistAtLeast (C : Simplicial2Complex V E T) (g : E → Bool) (d : ℕ) : Prop :=
  ∀ f : V → Bool, d ≤ edgeWeight (fun e => xor (g e) (C.coboundary0 f e))

/-- Top-level alias for `Simplicial2Complex.DistAtLeast`. -/
abbrev DistAtLeast (C : Simplicial2Complex V E T) (g : E → Bool) (d : ℕ) : Prop :=
  C.DistAtLeast g d

/-- Quantitative 1-coboundary expansion with constant `h`: for every 1-cochain `g`, some global
coboundary `coboundary0 f` approximates `g` within Hamming distance bounded by `|δ₁ g| / h`,
equivalently `h * dist(g, im δ₀) ≤ triViolations g` (proved for `0 ≤ h` in
`coboundaryExpanderIffDistAtLeast` and `coboundaryExpanderIffMinDist`). -/
def Simplicial2Complex.CoboundaryExpander (C : Simplicial2Complex V E T) (h : ℝ) : Prop :=
  ∀ g : E → Bool, ∃ f : V → Bool,
    h * (edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) : ℝ) ≤ (C.triViolations g : ℝ)

/-- Top-level alias for `Simplicial2Complex.CoboundaryExpander`. -/
abbrev CoboundaryExpander (C : Simplicial2Complex V E T) (h : ℝ) : Prop :=
  C.CoboundaryExpander h

theorem edgeWeightEqZeroIff (g : E → Bool) :
    edgeWeight g = 0 ↔ ∀ e : E, g e = false := by
  simp only [edgeWeight, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, Bool.not_eq_true]

theorem edgeWeightXorEqZeroIff (g₁ g₂ : E → Bool) :
    edgeWeight (fun e => xor (g₁ e) (g₂ e)) = 0 ↔ g₁ = g₂ := by
  rw [edgeWeightEqZeroIff]
  constructor
  · intro h
    funext e
    have he := h e
    cases h1 : g₁ e <;> cases h2 : g₂ e <;> simp [h1, h2] at he ⊢
  · intro h e
    rw [h]
    exact Bool.xor_self (g₂ e)

theorem triViolationsLeCard (C : Simplicial2Complex V E T) (g : E → Bool) :
    C.triViolations g ≤ Fintype.card T :=
  Finset.card_filter_le _ _

theorem triViolationsEqZeroIff (C : Simplicial2Complex V E T) (g : E → Bool) :
    C.triViolations g = 0 ↔ C.IsCocycle g := by
  simp only [Simplicial2Complex.triViolations, Simplicial2Complex.IsCocycle,
    Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies,
    Bool.not_eq_true]

theorem triViolationsCoboundary0 (C : Simplicial2Complex V E T) (f : V → Bool) :
    C.triViolations (C.coboundary0 f) = 0 :=
  (triViolationsEqZeroIff C _).mpr (coboundary_sq_zero C f)

theorem triViolationsOfIsCoboundary (C : Simplicial2Complex V E T) {g : E → Bool}
    (h : C.IsCoboundary g) : C.triViolations g = 0 := by
  rcases h with ⟨f, rfl⟩
  exact triViolationsCoboundary0 C f

theorem triViolationsXorCoboundary0 (C : Simplicial2Complex V E T)
    (g : E → Bool) (f : V → Bool) :
    C.triViolations (fun e => xor (g e) (C.coboundary0 f e)) = C.triViolations g := by
  simp only [Simplicial2Complex.triViolations, coboundary1XorCoboundary0]

theorem isCoboundaryFalse (C : Simplicial2Complex V E T) :
    C.IsCoboundary (fun _ => false) :=
  ⟨fun _ => false, funext fun _ => rfl⟩

/-- Global inconsistency (`¬ IsCoboundary g`) is exact equivalence to `DistAtLeast g 1`. -/
theorem distAtLeastOneIffNotIsCoboundary (C : Simplicial2Complex V E T) (g : E → Bool) :
    C.DistAtLeast g 1 ↔ ¬ C.IsCoboundary g := by
  constructor
  · rintro hDist ⟨f, rfl⟩
    have h1 := hDist f
    have h0 : edgeWeight (fun e => xor (C.coboundary0 f e) (C.coboundary0 f e)) = 0 :=
      (edgeWeightXorEqZeroIff _ _).mpr rfl
    omega
  · intro hNot f
    by_contra hlt
    have h0 : edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) = 0 := by omega
    exact hNot ⟨f, (edgeWeightXorEqZeroIff _ _).mp h0⟩

/-- Exact minimum Hamming distance from a 1-cochain `g` to the space of 0-coboundaries `im δ₀`. -/
noncomputable def Simplicial2Complex.minDistToCoboundary
    (C : Simplicial2Complex V E T) (g : E → Bool) : ℕ := by
  classical
  exact Nat.find (⟨edgeWeight (fun e => xor (g e) (C.coboundary0 (fun _ => false) e)),
    ⟨fun _ => false, rfl⟩⟩ : ∃ w : ℕ, ∃ f : V → Bool,
      edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) = w)

theorem existsAttainMinDistToCoboundary (C : Simplicial2Complex V E T) (g : E → Bool) :
    ∃ f : V → Bool, edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) = C.minDistToCoboundary g := by
  classical
  exact Nat.find_spec (⟨edgeWeight (fun e => xor (g e) (C.coboundary0 (fun _ => false) e)),
    ⟨fun _ => false, rfl⟩⟩ : ∃ w : ℕ, ∃ f : V → Bool,
      edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) = w)

theorem minDistToCoboundaryLe (C : Simplicial2Complex V E T) (g : E → Bool) (f : V → Bool) :
    C.minDistToCoboundary g ≤ edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) := by
  classical
  exact Nat.find_min' _ ⟨f, rfl⟩

theorem distAtLeastMinDistToCoboundary (C : Simplicial2Complex V E T) (g : E → Bool) :
    C.DistAtLeast g (C.minDistToCoboundary g) :=
  fun f => minDistToCoboundaryLe C g f

theorem distAtLeastIffLeMinDistToCoboundary (C : Simplicial2Complex V E T) (g : E → Bool) (d : ℕ) :
    C.DistAtLeast g d ↔ d ≤ C.minDistToCoboundary g := by
  constructor
  · intro hDist
    rcases existsAttainMinDistToCoboundary C g with ⟨f, hf⟩
    rw [← hf]
    exact hDist f
  · intro hle f
    exact le_trans hle (minDistToCoboundaryLe C g f)

/-- For `0 ≤ h`, `CoboundaryExpander C h` is equivalent to the universal distance-floor inequality
`∀ g d, DistAtLeast g d → h * d ≤ triViolations g`. -/
theorem coboundaryExpanderIffDistAtLeast (C : Simplicial2Complex V E T) {h : ℝ} (hh : 0 ≤ h) :
    C.CoboundaryExpander h ↔
      ∀ (g : E → Bool) (d : ℕ), C.DistAtLeast g d → h * (d : ℝ) ≤ (C.triViolations g : ℝ) := by
  constructor
  · intro hExp g d hDist
    rcases hExp g with ⟨f, hf⟩
    have hd : (d : ℝ) ≤ (edgeWeight (fun e => xor (g e) (C.coboundary0 f e)) : ℝ) := by
      exact_mod_cast hDist f
    exact le_trans (mul_le_mul_of_nonneg_left hd hh) hf
  · intro hAll g
    rcases existsAttainMinDistToCoboundary C g with ⟨f, hf⟩
    refine ⟨f, ?_⟩
    rw [hf]
    exact hAll g (C.minDistToCoboundary g) (distAtLeastMinDistToCoboundary C g)

/-- For `0 ≤ h`, `CoboundaryExpander C h` is equivalent to
`∀ g, h * minDistToCoboundary g ≤ triViolations g`. -/
theorem coboundaryExpanderIffMinDist (C : Simplicial2Complex V E T) {h : ℝ} (hh : 0 ≤ h) :
    C.CoboundaryExpander h ↔
      ∀ g : E → Bool, h * (C.minDistToCoboundary g : ℝ) ≤ (C.triViolations g : ℝ) := by
  rw [coboundaryExpanderIffDistAtLeast C hh]
  constructor
  · intro hAll g
    exact hAll g (C.minDistToCoboundary g) (distAtLeastMinDistToCoboundary C g)
  · intro hMin g d hDist
    have hd : (d : ℝ) ≤ (C.minDistToCoboundary g : ℝ) := by
      exact_mod_cast (distAtLeastIffLeMinDistToCoboundary C g d).mp hDist
    exact le_trans (mul_le_mul_of_nonneg_left hd hh) (hMin g)

/-- **Main quantitative local-testability floor.**
On any finite 2-complex with 1-coboundary expansion constant `h > 0`, any 1-cochain `g` at
Hamming distance at least `d > 0` from every global coboundary:
1. violates at least `h * d` local triangle checks (`h * d ≤ triViolations g`),
2. has strictly positive local violation count (`0 < triViolations g`, so local checks catch it),
3. implies the complex has at least one triangle (`0 < Fintype.card T`), and
4. yields uniform random triangle spot-check detection probability at least `h * d / |T|`. -/
theorem coboundaryExpanderLocalDetectionFloor
    (C : Simplicial2Complex V E T) {h : ℝ} {g : E → Bool} {d : ℕ}
    (hExp : C.CoboundaryExpander h) (hh : 0 < h)
    (hDist : C.DistAtLeast g d) (hd : 0 < d) :
    h * (d : ℝ) ≤ (C.triViolations g : ℝ) ∧
    0 < C.triViolations g ∧
    0 < Fintype.card T ∧
    h * (d : ℝ) / (Fintype.card T : ℝ) ≤ (C.triViolations g : ℝ) / (Fintype.card T : ℝ) := by
  have hFloor : h * (d : ℝ) ≤ (C.triViolations g : ℝ) :=
    (coboundaryExpanderIffDistAtLeast C (le_of_lt hh)).mp hExp g d hDist
  have hhdPos : 0 < h * (d : ℝ) := mul_pos hh (by exact_mod_cast hd)
  have hViolRealPos : (0 : ℝ) < (C.triViolations g : ℝ) := lt_of_lt_of_le hhdPos hFloor
  have hViolPos : 0 < C.triViolations g := by exact_mod_cast hViolRealPos
  have hCardPos : 0 < Fintype.card T := lt_of_lt_of_le hViolPos (triViolationsLeCard C g)
  have hCardNonneg : (0 : ℝ) ≤ (Fintype.card T : ℝ) := by positivity
  have hProb : h * (d : ℝ) / (Fintype.card T : ℝ) ≤
      (C.triViolations g : ℝ) / (Fintype.card T : ℝ) :=
    div_le_div_of_nonneg_right hFloor hCardNonneg
  exact ⟨hFloor, hViolPos, hCardPos, hProb⟩

/-- Multi-sample spot-check miss bound: under `k` independent uniform random triangle checks,
the probability `(1 - triViolations g / |T|)^k` of missing all violations is at most
`(1 - h * d / |T|)^k`. -/
theorem coboundaryExpanderSpotCheckMissBound
    (C : Simplicial2Complex V E T) {h : ℝ} {g : E → Bool} {d : ℕ}
    (hExp : C.CoboundaryExpander h) (hh : 0 < h)
    (hDist : C.DistAtLeast g d) (hd : 0 < d) (k : ℕ) :
    (1 - (C.triViolations g : ℝ) / (Fintype.card T : ℝ)) ^ k ≤
      (1 - h * (d : ℝ) / (Fintype.card T : ℝ)) ^ k := by
  rcases coboundaryExpanderLocalDetectionFloor C hExp hh hDist hd with
    ⟨_, _, hCardPos, hProb⟩
  have hCardPosR : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast hCardPos
  have hLeOne : (C.triViolations g : ℝ) / (Fintype.card T : ℝ) ≤ 1 := by
    rw [div_le_one hCardPosR]
    exact_mod_cast triViolationsLeCard C g
  have hNonneg : 0 ≤ 1 - (C.triViolations g : ℝ) / (Fintype.card T : ℝ) := sub_nonneg.mpr hLeOne
  have hSub : 1 - (C.triViolations g : ℝ) / (Fintype.card T : ℝ) ≤
      1 - h * (d : ℝ) / (Fintype.card T : ℝ) := by
    linarith
  exact pow_le_pow_left₀ hNonneg hSub k

/-! ## 3. Connection to Kernel `Observation.FiberSplit` and `FiniteLog.PrefixSplit` -/

/-- Horizon-independent local triangle-check channel mapping a 1-cochain `g` to its syndrome
`coboundary1 g : T → Bool`. -/
def Simplicial2Complex.localCheckPrefix (C : Simplicial2Complex V E T) :
    Nat → (E → Bool) → (T → Bool) :=
  fun _ g => C.coboundary1 g

/-- Positive coboundary expansion forces trivial first cohomology (`H¹ = 0`): every local cocycle
is a global coboundary. -/
theorem isCoboundaryOfIsCocycleOfExpander (C : Simplicial2Complex V E T) {h : ℝ}
    (hExp : C.CoboundaryExpander h) (hh : 0 < h) {g : E → Bool} (hCoc : C.IsCocycle g) :
    C.IsCoboundary g := by
  by_contra hNot
  have hDist : C.DistAtLeast g 1 := (distAtLeastOneIffNotIsCoboundary C g).mpr hNot
  have hPos := (coboundaryExpanderLocalDetectionFloor C hExp hh hDist Nat.zero_lt_one).2.1
  have hZero : C.triViolations g = 0 := (triViolationsEqZeroIff C g).mpr hCoc
  omega

/-- On a positive coboundary expander, local triangle checks have no `Observation.FiberSplit` for
global consistency `IsCoboundary`. -/
theorem noFiberSplitOfExpander (C : Simplicial2Complex V E T) {h : ℝ}
    (hExp : C.CoboundaryExpander h) (hh : 0 < h) :
    ¬ FiberSplit C.coboundary1 C.IsCoboundary := by
  rintro ⟨g₁, g₂, hEq, hCob₁, hNotCob₂⟩
  have hCoc₁ : C.IsCocycle g₁ := (triViolationsEqZeroIff C g₁).mp (triViolationsOfIsCoboundary C hCob₁)
  have hCoc₂ : C.IsCocycle g₂ := fun t => by
    have ht := congrFun hEq t
    rw [← ht]
    exact hCoc₁ t
  exact hNotCob₂ (isCoboundaryOfIsCocycleOfExpander C hExp hh hCoc₂)

/-- On a positive coboundary expander, local triangle checks provide an exact `FiniteLog` certificate
for global consistency at every horizon `k`. -/
theorem exactLocalCheckCertOfExpander (C : Simplicial2Complex V E T) {h : ℝ}
    (hExp : C.CoboundaryExpander h) (hh : 0 < h) (k : Nat) :
    ExactPrefixCert C.localCheckPrefix (fun _ => True) C.IsCoboundary k := by
  refine ⟨fun s => ∀ t : T, s t = false, fun g _ => ?_⟩
  constructor
  · intro hCob
    exact (triViolationsEqZeroIff C g).mp (triViolationsOfIsCoboundary C hCob)
  · intro hCoc
    exact isCoboundaryOfIsCocycleOfExpander C hExp hh hCoc

/-- Any non-trivial 1-cocycle (`triViolations g = 0` and `DistAtLeast g 1`) splits the local
triangle-check fiber between `0` and `g`, induces a `FiniteLog.PrefixSplit`, silences every sound
local-check alarm on `g`, refutes any exact local-check decoder, and collapses coboundary expansion
below every `h > 0`. -/
theorem prefixSplitOfNontrivialCocycle (C : Simplicial2Complex V E T) {g : E → Bool}
    (hZero : C.triViolations g = 0) (hDist : C.DistAtLeast g 1) :
    FiberSplit C.coboundary1 C.IsCoboundary ∧
    (∀ k : Nat, PrefixSplit C.localCheckPrefix (fun _ => True) C.IsCoboundary k) ∧
    (∀ (k : Nat) (alarm : (T → Bool) → Bool),
      SoundAlarm C.localCheckPrefix (fun _ => True) C.IsCoboundary k alarm →
      alarm (C.coboundary1 g) = false) ∧
    (∀ k : Nat, ¬ ExactPrefixCert C.localCheckPrefix (fun _ => True) C.IsCoboundary k) ∧
    (∀ h : ℝ, 0 < h → ¬ C.CoboundaryExpander h) := by
  have hCoc : C.IsCocycle g := (triViolationsEqZeroIff C g).mp hZero
  have hEqObs : C.coboundary1 (fun _ => false) = C.coboundary1 g := by
    funext t
    rw [coboundary1False, hCoc t]
  have hNotCob : ¬ C.IsCoboundary g := (distAtLeastOneIffNotIsCoboundary C g).mp hDist
  have hFiber : FiberSplit C.coboundary1 C.IsCoboundary :=
    ⟨fun _ => false, g, hEqObs, isCoboundaryFalse C, hNotCob⟩
  have hPrefix : ∀ k : Nat, PrefixSplit C.localCheckPrefix (fun _ => True) C.IsCoboundary k :=
    fun _ => ⟨fun _ => false, g, trivial, trivial, hEqObs, isCoboundaryFalse C, hNotCob⟩
  refine ⟨hFiber, hPrefix, ?_, ?_, ?_⟩
  · intro k alarm hSound
    exact soundAlarmPassesMate (T := k) trivial (isCoboundaryFalse C) hEqObs alarm hSound
  · intro k
    exact splitRefutesExactCert (hPrefix k)
  · intro h hh hExp
    have hPos := (coboundaryExpanderLocalDetectionFloor C hExp hh hDist Nat.zero_lt_one).2.1
    omega

end Cochains

/-! ## 4. Sharp Separation Witnesses on the `K₄` 1-Skeleton (`filledK4Complex` vs `hollowK4Complex`) -/

/-- Source vertex of each of the 6 edges of `K₄`:
`0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3)`. -/
def k4EdgeSrc : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Destination vertex of each of the 6 edges of `K₄`. -/
def k4EdgeDst : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Positive witness: the filled tetrahedron `K₄` with 4 vertices, 6 edges, and all 4 triangles
`{0,1,2}`, `{0,1,3}`, `{0,2,3}`, `{1,2,3}`. -/
def filledK4Complex : Simplicial2Complex (Fin 4) (Fin 6) (Fin 4) where
  eSrc := k4EdgeSrc
  eDst := k4EdgeDst
  tE0 := ![0, 0, 1, 3]
  tE1 := ![3, 4, 5, 5]
  tE2 := ![1, 2, 2, 4]
  boundaryClosed t := by
    fin_cases t
    · exact ⟨0, 1, 2, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, 3, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, 3, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨1, 2, 3, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

private def k4StarGauge (g : Fin 6 → Bool) : Fin 4 → Bool :=
  ![false, g 0, g 1, g 2]

private def k4Adjust (a b c : Bool) : Fin 4 → Bool :=
  match a, b, c with
  | true, true, false => ![false, true, false, false]
  | true, true, true => ![false, true, false, false]
  | true, false, true => ![false, false, true, false]
  | false, true, true => ![false, false, false, true]
  | _, _, _ => ![false, false, false, false]

private theorem filledK4StarReduced (a b c : Bool) :
    2 * edgeWeight (fun e => xor (![false, false, false, a, b, c] e)
        (filledK4Complex.coboundary0 (k4Adjust a b c) e)) ≤
      filledK4Complex.triViolations ![false, false, false, a, b, c] := by
  cases a <;> cases b <;> cases c <;> decide

/-- Exact positive expansion witness: `filledK4Complex` is a 1-coboundary expander with
constant `h = 2`. -/
theorem filledK4ComplexExpanderTwo : filledK4Complex.CoboundaryExpander 2 := by
  intro g
  let f0 := k4StarGauge g
  let g' : Fin 6 → Bool := fun e => xor (g e) (filledK4Complex.coboundary0 f0 e)
  let a := g' 3
  let b := g' 4
  let c := g' 5
  have hg' : g' = ![false, false, false, a, b, c] := by
    funext e
    fin_cases e
    · change xor (g 0) (xor false (g 0)) = false
      cases g 0 <;> rfl
    · change xor (g 1) (xor false (g 1)) = false
      cases g 1 <;> rfl
    · change xor (g 2) (xor false (g 2)) = false
      cases g 2 <;> rfl
    · rfl
    · rfl
    · rfl
  let adj := k4Adjust a b c
  refine ⟨fun v => xor (f0 v) (adj v), ?_⟩
  have hPoint : (fun e => xor (g e) (filledK4Complex.coboundary0 (fun v => xor (f0 v) (adj v)) e)) =
      (fun e => xor (![false, false, false, a, b, c] e) (filledK4Complex.coboundary0 adj e)) := by
    funext e
    rw [coboundary0Xor, ← Bool.xor_assoc]
    exact congrArg (fun x => xor x (filledK4Complex.coboundary0 adj e)) (congrFun hg' e)
  have hViol : filledK4Complex.triViolations g =
      filledK4Complex.triViolations ![false, false, false, a, b, c] := by
    rw [← hg', triViolationsXorCoboundary0]
  rw [hPoint, hViol]
  exact_mod_cast filledK4StarReduced a b c

/-- Single-edge 1-cochain supported on edge `0 = (0,1)` of `K₄`. -/
def k4SingleEdgeCochain : Fin 6 → Bool := fun e => decide (e = 0)

theorem k4SingleEdgeViolations :
    filledK4Complex.triViolations k4SingleEdgeCochain = 2 := by
  decide

theorem k4SingleEdgeDistAtLeastOne :
    filledK4Complex.DistAtLeast k4SingleEdgeCochain 1 := by
  rw [distAtLeastOneIffNotIsCoboundary]
  intro hCob
  have h0 := triViolationsOfIsCoboundary filledK4Complex hCob
  rw [k4SingleEdgeViolations] at h0
  omega

/-- Sharpness of `h = 2` on `filledK4Complex`: no constant strictly above `2` satisfies
`CoboundaryExpander filledK4Complex h`. -/
theorem filledK4ComplexNotExpanderAboveTwo {h : ℝ} (hh : 2 < h) :
    ¬ filledK4Complex.CoboundaryExpander h := by
  intro hExp
  have hFloor := (coboundaryExpanderLocalDetectionFloor filledK4Complex hExp (by linarith)
    k4SingleEdgeDistAtLeastOne Nat.zero_lt_one).1
  rw [k4SingleEdgeViolations] at hFloor
  norm_num at hFloor
  linarith

/-- Two-disjoint-edge 1-cochain supported on edges `0 = (0,1)` and `5 = (2,3)` of `K₄`,
achieving distance `2` and violating all `4` triangles (`100%` local violation rate). -/
def k4DisjointPairCochain : Fin 6 → Bool := fun e => decide (e = 0 ∨ e = 5)

theorem k4DisjointPairViolations :
    filledK4Complex.triViolations k4DisjointPairCochain = 4 := by
  decide

theorem k4DisjointPairDistAtLeastTwo :
    filledK4Complex.DistAtLeast k4DisjointPairCochain 2 := by
  intro f
  have hle : ∀ (v0 v1 v2 v3 : Bool),
      2 ≤ edgeWeight (fun e => xor (k4DisjointPairCochain e)
        (filledK4Complex.coboundary0 ![v0, v1, v2, v3] e)) := by
    decide
  have hf : f = ![f 0, f 1, f 2, f 3] := by
    funext v
    fin_cases v <;> rfl
  rw [hf]
  exact hle (f 0) (f 1) (f 2) (f 3)

/-- Negative witness on the exact same 4-vertex, 6-edge 1-skeleton as `filledK4Complex`:
retains triangles `{0,1,2}` and `{0,1,3}` while removing `{0,2,3}` and `{1,2,3}` (the minimal
puncture of the 2-sphere `K₄` that creates a non-trivial 1-cycle, since removing only one face
leaves a contractible 2-disk with trivial first cohomology). -/
def hollowK4Complex : Simplicial2Complex (Fin 4) (Fin 6) (Fin 2) where
  eSrc := k4EdgeSrc
  eDst := k4EdgeDst
  tE0 := ![0, 0]
  tE1 := ![3, 4]
  tE2 := ![1, 2]
  boundaryClosed t := by
    fin_cases t
    · exact ⟨0, 1, 2, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, 3, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩

/-- Explicit globally inconsistent 1-cochain on `hollowK4Complex` (supported on edge `5 = (2,3)`)
that passes 100% of local triangle checks. -/
def hollowK4NontrivialCocycle : Fin 6 → Bool := fun e => decide (e = 5)

theorem hollowK4NontrivialCocycleViolations :
    hollowK4Complex.triViolations hollowK4NontrivialCocycle = 0 := by
  decide

theorem hollowK4NontrivialCocycleDistAtLeastOne :
    hollowK4Complex.DistAtLeast hollowK4NontrivialCocycle 1 := by
  rw [distAtLeastOneIffNotIsCoboundary]
  rintro ⟨f, hf⟩
  have h1 : hollowK4NontrivialCocycle 1 = hollowK4Complex.coboundary0 f 1 := congrFun hf 1
  have h2 : hollowK4NontrivialCocycle 2 = hollowK4Complex.coboundary0 f 2 := congrFun hf 2
  have h5 : hollowK4NontrivialCocycle 5 = hollowK4Complex.coboundary0 f 5 := congrFun hf 5
  simp [hollowK4NontrivialCocycle, hollowK4Complex, Simplicial2Complex.coboundary0,
    k4EdgeSrc, k4EdgeDst] at h1 h2 h5
  exact h5 (h1.symm.trans h2)

/-- **Sharp separation witness on the `K₄` 1-skeleton.**
1. `filledK4Complex` (4 vertices, 6 edges, 4 triangles) is a coboundary expander with exact
   constant `h = 2` (and no constant `h > 2` holds), so every globally inconsistent 1-cochain fails
   at least `2` of the `4` triangle checks (`≥ 1/2` detection probability) and admits an exact
   local-check certificate.
2. `hollowK4Complex` (same 4 vertices and 6 edges, 2 triangles) admits `hollowK4NontrivialCocycle`
   with `triViolations = 0` (`0%` local detection) yet `DistAtLeast 1` (globally ungluable),
   inducing a `FiniteLog.PrefixSplit` at every horizon `k` that silences every sound local-check
   alarm and collapses coboundary expansion below every `h > 0`. -/
theorem coboundaryExpansionSharpnessWitness :
    (filledK4Complex.CoboundaryExpander 2 ∧
      (∀ h : ℝ, 2 < h → ¬ filledK4Complex.CoboundaryExpander h) ∧
      (∀ g : Fin 6 → Bool, ¬ filledK4Complex.IsCoboundary g →
        (1 / 2 : ℝ) ≤ (filledK4Complex.triViolations g : ℝ) / (Fintype.card (Fin 4) : ℝ)) ∧
      (∀ k : Nat, ExactPrefixCert filledK4Complex.localCheckPrefix
        (fun _ => True) filledK4Complex.IsCoboundary k)) ∧
    (hollowK4Complex.triViolations hollowK4NontrivialCocycle = 0 ∧
      hollowK4Complex.DistAtLeast hollowK4NontrivialCocycle 1 ∧
      FiberSplit hollowK4Complex.coboundary1 hollowK4Complex.IsCoboundary ∧
      (∀ k : Nat, PrefixSplit hollowK4Complex.localCheckPrefix
        (fun _ => True) hollowK4Complex.IsCoboundary k) ∧
      (∀ (k : Nat) (alarm : (Fin 2 → Bool) → Bool),
        SoundAlarm hollowK4Complex.localCheckPrefix
          (fun _ => True) hollowK4Complex.IsCoboundary k alarm →
        alarm (hollowK4Complex.coboundary1 hollowK4NontrivialCocycle) = false) ∧
      (∀ h : ℝ, 0 < h → ¬ hollowK4Complex.CoboundaryExpander h)) := by
  have hNeg := prefixSplitOfNontrivialCocycle hollowK4Complex
    hollowK4NontrivialCocycleViolations hollowK4NontrivialCocycleDistAtLeastOne
  refine ⟨⟨filledK4ComplexExpanderTwo, fun _ hh => filledK4ComplexNotExpanderAboveTwo hh, ?_, ?_⟩,
    ⟨hollowK4NontrivialCocycleViolations, hollowK4NontrivialCocycleDistAtLeastOne,
      hNeg.1, hNeg.2.1, hNeg.2.2.1, hNeg.2.2.2.2⟩⟩
  · intro g hNotCob
    have hDist : filledK4Complex.DistAtLeast g 1 :=
      (distAtLeastOneIffNotIsCoboundary filledK4Complex g).mpr hNotCob
    have hProb := (coboundaryExpanderLocalDetectionFloor filledK4Complex filledK4ComplexExpanderTwo
      (by norm_num) hDist Nat.zero_lt_one).2.2.2
    have hCard : (Fintype.card (Fin 4) : ℝ) = 4 := by norm_num
    rw [hCard] at hProb ⊢
    linarith
  · intro k
    exact exactLocalCheckCertOfExpander filledK4Complex filledK4ComplexExpanderTwo (by norm_num) k

end Dao.Analysis.Geometry.CoboundaryLocalTesting
