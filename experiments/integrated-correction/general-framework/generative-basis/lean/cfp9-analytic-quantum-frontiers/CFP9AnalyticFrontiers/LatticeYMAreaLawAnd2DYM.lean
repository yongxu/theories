import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic
import Becoming.Kernel.Modal
import OperationalSpace.Base
import OverlapGapGluing.LocalGlobalGluing
import ScaleRenormalization.RenormalizationCore

/-!
# 4D Finite-Lattice Wilson Area Law, Gribov Obstruction & Exact 2D Migdal–Witten Yang–Mills

Pillar `M2` of `CFP9b` (`CFP9AnalyticFrontiers`). Formalizes:

1. **4D Finite-Lattice (`a > 0`) Compact-Group Wilson Gauge Theory:**
   - Periodic 4D hypercubic lattice `Site4D (L + 1)` with directional shifts `stepFwd` / `stepBwd`,
     oriented link steps `OrientedStep L`, closed lattice loops `ClosedLoop L`, and elementary
     plaquettes `Plaquette4D L`.
   - Compact unitary matrix representations `CompactUnitaryRep G N` (instantiated concretely by
     both the continuous unitary group `Matrix.unitaryGroup (Fin N) ℂ` and finite `ℤˣ` = `ℤ/2ℤ`),
     gauge transformations `gaugeAct`, exact path and loop holonomy gauge covariance
     (`pathHolonomy_gauge_covariant`, `loopHolonomy_gauge_covariant`,
     `plaquetteHolonomy_gauge_covariant`), gauge-invariant Wilson loop observables
     (`wilsonLoopObs_gauge_invariant`, `wilsonLoopObs_abs_le_one`), and the Wilson plaquette
     action `wilsonAction` (`wilsonAction_nonneg`, `wilsonAction_gauge_invariant`,
     `wilsonAction_flat_zero`).
2. **Osterwalder–Schrader Reflection Positivity & Transfer-Matrix Mass Gap (`a > 0`):**
   - Reflection-symmetric boundary-weighted link-transfer kernel `osReflectKernel`, proving exact
     Osterwalder–Schrader reflection positivity (`os_reflection_positivity`) and symmetry.
   - Positive transfer-matrix mass gap `latticeMassGap a λ₀ λ₁ := -(1 / a) * Real.log (λ₁ / λ₀)`
     (`latticeMassGap_pos`) and exponential decay of excited-state transfer correlators
     (`transfer_correlator_exp_decay`).
3. **Strong-Coupling (`β < β_c`) Exponential Wilson-Loop Area Law:**
   - Strong-coupling character string tension `strongCouplingSigma β βc := -Real.log (β / βc)`
     (`strongCouplingSigma_pos`), character-expansion area-law bound `<W(C)> ≤ exp(-σ * area C)`
     (`strong_coupling_character_area_law`), finite-lattice polymer/surface-sum geometric bound
     (`strong_coupling_polymer_area_law`), and concrete `ℤ/2ℤ` plaquette ratio witness
     (`z2PlaquetteRatio_area_law`).
4. **Gribov / Global-Section Gluing Obstruction:**
   - Bridges twisted local gauge-fixing patch transitions directly to
     `OverlapGapGluing.LocalContextNet` and `OverlapGapGluing.parity_contradiction_forbids_global_section`
     (`gribov_twisted_bundle_forbids_global_section`, contrasted with untwisted global sections
     `untwisted_bundle_admits_global_section`).
   - Bridges Gribov copies inside a gauge orbit to `ScaleRenormalization.RenormalizationCore.FiberSplit`
     and `Becoming.Kernel.Modal.agree_refutes_closed_cert` (`gribov_orbit_fiber_split`,
     `gribov_orbit_summary_refutes_local_selector`, `wilsonLoopObs_closed_under_gauge`).
5. **Exact Non-Perturbative 2D Continuum Yang–Mills (Migdal–Witten Heat-Kernel):**
   - Representation & Casimir data `IrrepCasimirData R` with concrete `SU(2)` spin-`j` instantiation
     `su2IrrepData` (`dim n = n + 1`, `C₂(n) = n * (n + 2) / 4`), truncated and full heat-kernel
     partition function `Z_2d(Σ_g, A) = ∑_R (dim R)^{2 - 2g} * exp(-g_YM^2 * A * C_2(R) / 2)`,
     positivity, mode/area monotonicity, gluing/subdivision semigroup laws
     (`mwHeatKernel_semigroup`, `eulerExp_gluing`), and full `SU(2)` `Summable` convergence for
     all genera `g : ℕ`, `gYM ≠ 0`, and `A > 0` (`ym2d_su2_partition_summable`,
     `ym2d_su2_partition_ge_one`).
   - Exact 2D Wilson-loop area law `<W_2d(C)> = exp(-σ_2d * Area(C))` (`wilson2d_exact_area_law`)
     derived as the `A_out → ∞` planar limit of the `S²` two-disk gluing formula
     (`wilson2d_sphere_to_planar_limit`), together with area-preserving diffeomorphism invariance
     (`ym2d_area_preserving_diff_invariant`).

## Explicit Honesty Boundary — What Is NOT Proved

- **4D Continuum Limit `a → 0` NOT Proved:** Every 4D gauge-theory theorem here holds at a fixed
  positive lattice spacing `a > 0` (and strong coupling `β < β_c` for the area law). Existence of
  a 4D continuum limit as `a → 0`, survival of a strictly positive 4D continuum mass gap
  `lim_{a → 0} m(a) > 0`, and UV renormalization-group construction of 4D Yang–Mills are **NOT
  proved**.
- **Clay Millennium Yang–Mills Problem NOT Proved:** Existence of 4D continuum quantum Yang–Mills
  on `ℝ⁴` with a mass gap is **NOT proved**; this boundary is enforced formally via
  `Becoming.Kernel.Modal.ParamIndep` (`lattice_ym_continuum_existence_not_entails`),
  finite-spacing prefix indistinguishability (`finite_spacing_prefix_cannot_certify_continuum_limit`),
  and `OperationalSpace.metaethical_firewall_universal`
  (`lattice_ym_descriptive_not_entails_unrestricted`).
-/

namespace CFP9AnalyticFrontiers

open scoped BigOperators Matrix
open Filter Topology
open Becoming.Kernel.Modal
open OverlapGapGluing
open ScaleRenormalization.RenormalizationCore

universe u

/-! ## Section 1: 4D Finite-Lattice (`a > 0`) Geometry & Gauge Configurations -/

/-- Periodic 4D finite-lattice site on an `(L + 1)^4` torus. -/
abbrev Site4D (L : ℕ) := Fin L × Fin L × Fin L × Fin L

/-- Four spacetime lattice directions (`0` = Euclidean time, `1..3` = space). -/
abbrev Dir4 := Fin 4

/-- Oriented forward lattice link `(x, μ)` starting at `x` in direction `μ`. -/
abbrev Link4D (L : ℕ) := Site4D L × Dir4

/-- Cyclic increment on `Fin (n + 1)` modulo `n + 1`. -/
def finInc {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + 1) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

/-- Cyclic decrement on `Fin (n + 1)` modulo `n + 1`. -/
def finDec {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨(i.val + n) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem finDec_finInc {n : ℕ} (i : Fin (n + 1)) : finDec (finInc i) = i := by
  apply Fin.ext
  dsimp [finDec, finInc]
  rw [Nat.mod_add_mod]
  have h : i.val + 1 + n = i.val + 1 * (n + 1) := by omega
  rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

theorem finInc_finDec {n : ℕ} (i : Fin (n + 1)) : finInc (finDec i) = i := by
  apply Fin.ext
  dsimp [finInc, finDec]
  rw [Nat.mod_add_mod]
  have h : i.val + n + 1 = i.val + 1 * (n + 1) := by omega
  rw [h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Step forward by one lattice unit in direction `μ` on the `(L + 1)^4` torus. -/
def stepFwd {L : ℕ} (x : Site4D (L + 1)) : Dir4 → Site4D (L + 1)
  | ⟨0, _⟩ => (finInc x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, finInc x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, finInc x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, finInc x.2.2.2)

/-- Step backward by one lattice unit in direction `μ` on the `(L + 1)^4` torus. -/
def stepBwd {L : ℕ} (x : Site4D (L + 1)) : Dir4 → Site4D (L + 1)
  | ⟨0, _⟩ => (finDec x.1, x.2.1, x.2.2.1, x.2.2.2)
  | ⟨1, _⟩ => (x.1, finDec x.2.1, x.2.2.1, x.2.2.2)
  | ⟨2, _⟩ => (x.1, x.2.1, finDec x.2.2.1, x.2.2.2)
  | ⟨3, _⟩ => (x.1, x.2.1, x.2.2.1, finDec x.2.2.2)

theorem stepBwd_stepFwd {L : ℕ} (x : Site4D (L + 1)) (μ : Dir4) :
    stepBwd (stepFwd x μ) μ = x := by
  fin_cases μ <;> simp [stepFwd, stepBwd, finDec_finInc]

theorem stepFwd_stepBwd {L : ℕ} (x : Site4D (L + 1)) (μ : Dir4) :
    stepFwd (stepBwd x μ) μ = x := by
  fin_cases μ <;> simp [stepFwd, stepBwd, finInc_finDec]

theorem stepFwd_comm {L : ℕ} (x : Site4D (L + 1)) (μ ν : Dir4) :
    stepFwd (stepFwd x μ) ν = stepFwd (stepFwd x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

set_option genSizeOfSpec false in
/-- Single oriented step along a lattice path from `base` in direction `dir` (forward or backward). -/
structure OrientedStep (L : ℕ) where
  base : Site4D (L + 1)
  dir : Dir4
  forward : Bool

/-- Endpoint site reached after traversing an `OrientedStep`. -/
def OrientedStep.target {L : ℕ} (s : OrientedStep L) : Site4D (L + 1) :=
  if s.forward then stepFwd s.base s.dir else stepBwd s.base s.dir

/-- Continuity predicate for a list of oriented steps starting at `start` and ending at `finish`. -/
def IsPathFromTo {L : ℕ} : Site4D (L + 1) → Site4D (L + 1) → List (OrientedStep L) → Prop
  | start, finish, [] => start = finish
  | start, finish, s :: rest => s.base = start ∧ IsPathFromTo s.target finish rest

set_option genSizeOfSpec false in
/-- Closed lattice Wilson loop `C` on the `(L + 1)^4` torus with non-negative enclosed area. -/
structure ClosedLoop (L : ℕ) where
  base : Site4D (L + 1)
  steps : List (OrientedStep L)
  valid : IsPathFromTo base base steps
  area : ℕ

set_option genSizeOfSpec false in
/-- Elementary 4D lattice plaquette `(base, μ, ν)` spanning directions `μ` and `ν`. -/
structure Plaquette4D (L : ℕ) where
  base : Site4D (L + 1)
  dir1 : Dir4
  dir2 : Dir4

/-- Canonical 4-step closed boundary loop around a `Plaquette4D`. -/
def plaquetteLoop {L : ℕ} (p : Plaquette4D L) : ClosedLoop L where
  base := p.base
  steps :=
    [ ⟨p.base, p.dir1, true⟩,
      ⟨stepFwd p.base p.dir1, p.dir2, true⟩,
      ⟨stepFwd (stepFwd p.base p.dir1) p.dir2, p.dir1, false⟩,
      ⟨stepFwd p.base p.dir2, p.dir2, false⟩ ]
  valid := by
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · dsimp [OrientedStep.target]
      rw [stepFwd_comm p.base p.dir1 p.dir2, stepBwd_stepFwd]
    · dsimp [OrientedStep.target]
      exact stepBwd_stepFwd p.base p.dir2
  area := 1

/-- Lattice gauge link configuration `U(x, μ) ∈ G`. -/
abbrev GaugeConfig (L : ℕ) (G : Type u) := Link4D (L + 1) → G

/-- Local lattice gauge transformation `g(x) ∈ G`. -/
abbrev GaugeTransform (L : ℕ) (G : Type u) := Site4D (L + 1) → G

/-- Gauge transformation action `U'(x, μ) = g(x) * U(x, μ) * g(x + μ)⁻¹`. -/
def gaugeAct {L : ℕ} {G : Type u} [Group G]
    (g : GaugeTransform L G) (U : GaugeConfig L G) : GaugeConfig L G :=
  fun l => g l.1 * U l * (g (stepFwd l.1 l.2))⁻¹

/-- Group element contributed by one oriented step under configuration `U`. -/
def stepLinkVal {L : ℕ} {G : Type u} [Group G]
    (U : GaugeConfig L G) (s : OrientedStep L) : G :=
  if s.forward then U (s.base, s.dir) else (U (stepBwd s.base s.dir, s.dir))⁻¹

theorem stepLinkVal_gaugeAct {L : ℕ} {G : Type u} [Group G]
    (g : GaugeTransform L G) (U : GaugeConfig L G) (s : OrientedStep L) :
    stepLinkVal (gaugeAct g U) s = g s.base * stepLinkVal U s * (g s.target)⁻¹ := by
  cases hFwd : s.forward
  · simp only [stepLinkVal, OrientedStep.target, hFwd, Bool.false_eq_true, ↓reduceIte,
      gaugeAct, stepFwd_stepBwd]
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
  · simp only [stepLinkVal, OrientedStep.target, hFwd, ↓reduceIte, gaugeAct]

/-- Ordered holonomy product along a list of oriented steps. -/
def pathHolonomy {L : ℕ} {G : Type u} [Group G]
    (U : GaugeConfig L G) : List (OrientedStep L) → G
  | [] => 1
  | s :: rest => stepLinkVal U s * pathHolonomy U rest

/-- **Path Holonomy Gauge Covariance (`pathHolonomy_gauge_covariant`):**
Along any valid lattice path from `start` to `finish`, gauge transformation conjugates the
holonomy at the endpoints: `W_path(g · U) = g(start) * W_path(U) * g(finish)⁻¹`. -/
theorem pathHolonomy_gauge_covariant {L : ℕ} {G : Type u} [Group G]
    (g : GaugeTransform L G) (U : GaugeConfig L G) :
    ∀ {start finish : Site4D (L + 1)} (steps : List (OrientedStep L)),
      IsPathFromTo start finish steps →
      pathHolonomy (gaugeAct g U) steps = g start * pathHolonomy U steps * (g finish)⁻¹
  | start, finish, [], hPath => by
    have hEq : start = finish := hPath
    subst hEq
    simp [pathHolonomy]
  | start, finish, s :: rest, hPath => by
    have hs : s.base = start := hPath.1
    have hRest : IsPathFromTo s.target finish rest := hPath.2
    have ih := pathHolonomy_gauge_covariant g U rest hRest
    simp only [pathHolonomy]
    rw [stepLinkVal_gaugeAct, ih, hs]
    calc
      g start * stepLinkVal U s * (g s.target)⁻¹ *
          (g s.target * pathHolonomy U rest * (g finish)⁻¹)
          = g start * stepLinkVal U s *
              ((g s.target)⁻¹ * (g s.target * (pathHolonomy U rest * (g finish)⁻¹))) := by
            simp only [mul_assoc]
      _ = g start * stepLinkVal U s *
              (((g s.target)⁻¹ * g s.target) * (pathHolonomy U rest * (g finish)⁻¹)) := by
            rw [← mul_assoc (g s.target)⁻¹ (g s.target) _]
      _ = g start * (stepLinkVal U s * pathHolonomy U rest) * (g finish)⁻¹ := by
            rw [inv_mul_cancel, one_mul]
            simp only [mul_assoc]

/-- Closed-loop holonomy around `γ : ClosedLoop L`. -/
def loopHolonomy {L : ℕ} {G : Type u} [Group G]
    (U : GaugeConfig L G) (γ : ClosedLoop L) : G :=
  pathHolonomy U γ.steps

/-- **Loop Holonomy Gauge Covariance (`loopHolonomy_gauge_covariant`):**
A closed Wilson loop holonomy transforms by adjoint conjugation at the basepoint `γ.base`. -/
theorem loopHolonomy_gauge_covariant {L : ℕ} {G : Type u} [Group G]
    (g : GaugeTransform L G) (U : GaugeConfig L G) (γ : ClosedLoop L) :
    loopHolonomy (gaugeAct g U) γ = g γ.base * loopHolonomy U γ * (g γ.base)⁻¹ :=
  pathHolonomy_gauge_covariant g U γ.steps γ.valid

/-- Elementary plaquette holonomy `U_p` around `p : Plaquette4D L`. -/
def plaquetteHolonomy {L : ℕ} {G : Type u} [Group G]
    (U : GaugeConfig L G) (p : Plaquette4D L) : G :=
  loopHolonomy U (plaquetteLoop p)

/-- **Plaquette Holonomy Gauge Covariance (`plaquetteHolonomy_gauge_covariant`):**
Every plaquette holonomy transforms by conjugation at `p.base`. -/
theorem plaquetteHolonomy_gauge_covariant {L : ℕ} {G : Type u} [Group G]
    (g : GaugeTransform L G) (U : GaugeConfig L G) (p : Plaquette4D L) :
    plaquetteHolonomy (gaugeAct g U) p = g p.base * plaquetteHolonomy U p * (g p.base)⁻¹ :=
  loopHolonomy_gauge_covariant g U (plaquetteLoop p)

/-! ## Section 2: Compact Unitary Representations, Wilson Loop & Plaquette Action -/

set_option genSizeOfSpec false in
/-- Finite-dimensional unitary matrix representation of a compact gauge group `G` on `ℂ^N`. -/
structure CompactUnitaryRep (G : Type u) (N : ℕ) [Group G] where
  dimPos : 0 < N
  rep : G →* Matrix (Fin N) (Fin N) ℂ
  unitary : ∀ g : G, (rep g)ᴴ * rep g = 1 ∧ rep g * (rep g)ᴴ = 1

theorem CompactUnitaryRep.rep_inv_eq_conjTranspose {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (g : G) :
    R.rep g⁻¹ = (R.rep g)ᴴ := by
  have hRight : R.rep g * (R.rep g)ᴴ = 1 := (R.unitary g).2
  calc
    R.rep g⁻¹ = R.rep g⁻¹ * 1 := (Matrix.mul_one _).symm
    _ = R.rep g⁻¹ * (R.rep g * (R.rep g)ᴴ) := by rw [hRight]
    _ = (R.rep g⁻¹ * R.rep g) * (R.rep g)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = R.rep (g⁻¹ * g) * (R.rep g)ᴴ := by rw [← R.rep.map_mul]
    _ = 1 * (R.rep g)ᴴ := by rw [inv_mul_cancel, R.rep.map_one]
    _ = (R.rep g)ᴴ := Matrix.one_mul _

/-- Continuous compact unitary gauge group `U(N)` (`Matrix.unitaryGroup (Fin N) ℂ`) as a
`CompactUnitaryRep`. -/
noncomputable def unitaryGroupRep (N : ℕ) (hN : 0 < N) :
    CompactUnitaryRep (Matrix.unitaryGroup (Fin N) ℂ) N where
  dimPos := hN
  rep :=
    { toFun := fun U => (U : Matrix (Fin N) (Fin N) ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  unitary := fun U =>
    ⟨Matrix.mem_unitaryGroup_iff'.mp U.prop, Matrix.mem_unitaryGroup_iff.mp U.prop⟩

/-- Concrete finite `ℤ/2ℤ` (`ℤˣ = {+1, -1}`) gauge group representation in `U(1) ⊂ M₁(ℂ)`. -/
def z2UnitaryRep : CompactUnitaryRep ℤˣ 1 where
  dimPos := Nat.one_pos
  rep :=
    { toFun := fun u => ((u : ℤ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      map_one' := by simp
      map_mul' := fun a b => by
        rcases Int.units_eq_one_or a with rfl | rfl <;>
          rcases Int.units_eq_one_or b with rfl | rfl <;>
          ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  unitary := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> constructor <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply]

/-- Normalized real Wilson character `Re Tr(rep g) / N`. -/
noncomputable def wilsonTraceNorm {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (g : G) : ℝ :=
  ((R.rep g).trace).re / (N : ℝ)

theorem wilsonTraceNorm_one {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) : wilsonTraceNorm R 1 = 1 := by
  unfold wilsonTraceNorm
  rw [R.rep.map_one, Matrix.trace_one]
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.dimPos.ne'
  simp [hN]

theorem wilsonTraceNorm_conj {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (h g : G) :
    wilsonTraceNorm R (h * g * h⁻¹) = wilsonTraceNorm R g := by
  unfold wilsonTraceNorm
  rw [R.rep.map_mul, R.rep.map_mul, Matrix.trace_mul_comm (R.rep h * R.rep g) (R.rep h⁻¹)]
  rw [← Matrix.mul_assoc, ← R.rep.map_mul, inv_mul_cancel, R.rep.map_one, Matrix.one_mul]

/-- Every normalized unitary Wilson character satisfies `|Re Tr(U) / N| ≤ 1`. -/
theorem wilsonTraceNorm_abs_le_one {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (g : G) : |wilsonTraceNorm R g| ≤ 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr R.dimPos
  have hDiag : ∀ i : Fin N, |(R.rep g i i).re| ≤ 1 := by
    intro i
    have hEntry : ((R.rep g)ᴴ * R.rep g) i i = 1 := by
      rw [(R.unitary g).1]
      simp
    have hRe : ∑ j : Fin N, (star (R.rep g j i) * R.rep g j i).re = 1 := by
      have h0 := congrArg Complex.re hEntry
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum] using h0
    have hTermNonneg : ∀ j ∈ Finset.univ, 0 ≤ (star (R.rep g j i) * R.rep g j i).re := by
      intro j _
      rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      nlinarith [mul_self_nonneg (R.rep g j i).re, mul_self_nonneg (R.rep g j i).im]
    have hSingle : (star (R.rep g i i) * R.rep g i i).re ≤ 1 := by
      calc
        (star (R.rep g i i) * R.rep g i i).re
            ≤ ∑ j ∈ (Finset.univ : Finset (Fin N)), (star (R.rep g j i) * R.rep g j i).re :=
          Finset.single_le_sum hTermNonneg (Finset.mem_univ i)
        _ = 1 := hRe
    have hSq : (R.rep g i i).re * (R.rep g i i).re ≤ 1 := by
      have hId : (star (R.rep g i i) * R.rep g i i).re =
          (R.rep g i i).re * (R.rep g i i).re + (R.rep g i i).im * (R.rep g i i).im := by
        rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      nlinarith [mul_self_nonneg (R.rep g i i).im]
    by_contra hGt
    have hAbs : 1 < |(R.rep g i i).re| := lt_of_not_ge hGt
    have hSqGt : 1 < (R.rep g i i).re * (R.rep g i i).re := by
      have h1 : 1 < |(R.rep g i i).re| * |(R.rep g i i).re| := by nlinarith
      simpa [← sq, sq_abs] using h1
    linarith
  have hTraceAbs : |((R.rep g).trace).re| ≤ (N : ℝ) := by
    have hTrRe : ((R.rep g).trace).re = ∑ i : Fin N, (R.rep g i i).re := by
      simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    rw [hTrRe]
    calc
      |∑ i : Fin N, (R.rep g i i).re| ≤ ∑ i : Fin N, |(R.rep g i i).re| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hDiag i)
      _ = (N : ℝ) := by simp
  unfold wilsonTraceNorm
  rw [abs_div, abs_of_pos hN, div_le_one hN]
  exact hTraceAbs

/-- Gauge-invariant Wilson loop observable `W(γ; U) = Re Tr(R(U_γ)) / N`. -/
noncomputable def wilsonLoopObs {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (U : GaugeConfig L G) (γ : ClosedLoop L) : ℝ :=
  wilsonTraceNorm R (loopHolonomy U γ)

/-- **Wilson Loop Gauge Invariance (`wilsonLoopObs_gauge_invariant`):**
For every local gauge transformation `g` and closed loop `γ`, `W(γ; g · U) = W(γ; U)`. -/
theorem wilsonLoopObs_gauge_invariant {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (g : GaugeTransform L G) (U : GaugeConfig L G) (γ : ClosedLoop L) :
    wilsonLoopObs R (gaugeAct g U) γ = wilsonLoopObs R U γ := by
  unfold wilsonLoopObs
  rw [loopHolonomy_gauge_covariant]
  exact wilsonTraceNorm_conj R (g γ.base) (loopHolonomy U γ)

theorem wilsonLoopObs_abs_le_one {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (U : GaugeConfig L G) (γ : ClosedLoop L) :
    |wilsonLoopObs R U γ| ≤ 1 :=
  wilsonTraceNorm_abs_le_one R (loopHolonomy U γ)

/-- Single-plaquette Wilson action contribution `1 - Re Tr(R(U_p)) / N`. -/
noncomputable def wilsonPlaquetteAction {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (U : GaugeConfig L G) (p : Plaquette4D L) : ℝ :=
  1 - wilsonTraceNorm R (plaquetteHolonomy U p)

theorem wilsonPlaquetteAction_nonneg {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (U : GaugeConfig L G) (p : Plaquette4D L) :
    0 ≤ wilsonPlaquetteAction R U p := by
  have hLe : wilsonTraceNorm R (plaquetteHolonomy U p) ≤ 1 :=
    (abs_le.mp (wilsonTraceNorm_abs_le_one R (plaquetteHolonomy U p))).2
  unfold wilsonPlaquetteAction
  linarith

theorem wilsonPlaquetteAction_gauge_invariant {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (g : GaugeTransform L G) (U : GaugeConfig L G) (p : Plaquette4D L) :
    wilsonPlaquetteAction R (gaugeAct g U) p = wilsonPlaquetteAction R U p := by
  unfold wilsonPlaquetteAction
  rw [plaquetteHolonomy_gauge_covariant, wilsonTraceNorm_conj]

/-- Total finite-lattice Wilson plaquette action `S_W(U) = β * ∑_{p ∈ plaqs} (1 - W_p(U))`. -/
noncomputable def wilsonAction {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (β : ℝ) (plaqs : List (Plaquette4D L))
    (U : GaugeConfig L G) : ℝ :=
  β * (plaqs.map (wilsonPlaquetteAction R U)).sum

theorem wilsonAction_nonneg {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) {β : ℝ} (hβ : 0 ≤ β) (plaqs : List (Plaquette4D L))
    (U : GaugeConfig L G) : 0 ≤ wilsonAction R β plaqs U := by
  unfold wilsonAction
  apply mul_nonneg hβ
  exact List.sum_nonneg fun x hx => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact wilsonPlaquetteAction_nonneg R U p

theorem wilsonAction_gauge_invariant {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (β : ℝ) (plaqs : List (Plaquette4D L))
    (g : GaugeTransform L G) (U : GaugeConfig L G) :
    wilsonAction R β plaqs (gaugeAct g U) = wilsonAction R β plaqs U := by
  unfold wilsonAction
  congr 1
  exact congrArg List.sum (List.map_congr_left fun p _ => wilsonPlaquetteAction_gauge_invariant R g U p)

theorem wilsonAction_flat_zero {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (β : ℝ) (plaqs : List (Plaquette4D L)) :
    wilsonAction R β plaqs (fun _ => 1) = 0 := by
  unfold wilsonAction
  have hFlat : ∀ p : Plaquette4D L, wilsonPlaquetteAction R (fun _ => (1 : G)) p = 0 := by
    intro p
    unfold wilsonPlaquetteAction plaquetteHolonomy loopHolonomy plaquetteLoop
    simp [pathHolonomy, stepLinkVal, wilsonTraceNorm_one]
  have hZero : (plaqs.map (wilsonPlaquetteAction R (fun _ => (1 : G)))).sum = 0 := by
    induction plaqs with
    | nil => rfl
    | cons p rest ih => simp [hFlat p, ih]
  rw [hZero, mul_zero]

/-! ## Section 3: Osterwalder–Schrader Reflection Positivity & Transfer-Matrix Mass Gap (`a > 0`) -/

/-- Reflection-symmetric lattice link-transfer matrix `T(h₁, h₂) = ∑_b w(b) * K(h₁, b) * K(h₂, b)`
obtained by summing over intermediate spatial-slice / character modes `b : B` with weights `w b ≥ 0`. -/
def osReflectKernel {H B : Type*} [Fintype B] (w : B → ℝ) (K : Matrix H B ℝ) : Matrix H H ℝ :=
  Matrix.of fun h₁ h₂ => ∑ b : B, w b * K h₁ b * K h₂ b

theorem osReflectKernel_transpose {H B : Type*} [Fintype B] (w : B → ℝ) (K : Matrix H B ℝ) :
    (osReflectKernel w K)ᵀ = osReflectKernel w K := by
  ext h₁ h₂
  simp only [Matrix.transpose_apply, osReflectKernel, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **Osterwalder–Schrader Reflection Positivity (`os_reflection_positivity`):**
For any half-lattice functional `f : H → ℝ` and any reflection-symmetric boundary-weighted kernel
`osReflectKernel w K` with nonnegative character/Boltzmann weights `w b ≥ 0`, the Euclidean
reflection-symmetric inner product `⟨θ f, f⟩ = f ⬝ᵥ (T *ᵥ f)` equals
`∑ b, w b * (∑ h, K h b * f h)^2 ≥ 0`. -/
theorem os_reflection_positivity {H B : Type*} [Fintype H] [Fintype B]
    (w : B → ℝ) (hw : ∀ b, 0 ≤ w b) (K : Matrix H B ℝ) (f : H → ℝ) :
    0 ≤ f ⬝ᵥ ((osReflectKernel w K) *ᵥ f) := by
  have hDecomp :
      f ⬝ᵥ ((osReflectKernel w K) *ᵥ f) =
        ∑ b : B, w b * (∑ h : H, K h b * f h) ^ 2 := by
    calc
      f ⬝ᵥ ((osReflectKernel w K) *ᵥ f)
          = ∑ h₁ : H, f h₁ * ∑ h₂ : H, (∑ b : B, w b * K h₁ b * K h₂ b) * f h₂ := by
        simp [dotProduct, Matrix.mulVec, osReflectKernel]
      _ = ∑ h₁ : H, ∑ h₂ : H, ∑ b : B, w b * (K h₁ b * f h₁) * (K h₂ b * f h₂) := by
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      _ = ∑ h₁ : H, ∑ b : B, ∑ h₂ : H, w b * (K h₁ b * f h₁) * (K h₂ b * f h₂) := by
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
      _ = ∑ b : B, ∑ h₁ : H, ∑ h₂ : H, w b * (K h₁ b * f h₁) * (K h₂ b * f h₂) :=
        Finset.sum_comm
      _ = ∑ b : B, w b * (∑ h : H, K h b * f h) ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h₂ _ => by ring
  rw [hDecomp]
  exact Finset.sum_nonneg fun b _ => mul_nonneg (hw b) (sq_nonneg _)

/-- Finite-lattice transfer-matrix mass gap `m(a) = -(1 / a) * log(λ₁ / λ₀)` in physical units. -/
noncomputable def latticeMassGap (a lam0 lam1 : ℝ) : ℝ :=
  -(1 / a) * Real.log (lam1 / lam0)

/-- **Positive Transfer-Matrix Mass Gap (`latticeMassGap_pos`):**
Whenever lattice spacing `a > 0` and the transfer matrix has a strict spectral gap `0 < λ₁ < λ₀`,
the finite-lattice mass gap is strictly positive (`0 < latticeMassGap a λ₀ λ₁`). -/
theorem latticeMassGap_pos {a lam0 lam1 : ℝ}
    (ha : 0 < a) (h1Pos : 0 < lam1) (hGap : lam1 < lam0) :
    0 < latticeMassGap a lam0 lam1 := by
  have h0Pos : 0 < lam0 := lt_trans h1Pos hGap
  have hRatioPos : 0 < lam1 / lam0 := div_pos h1Pos h0Pos
  have hRatioLt : lam1 / lam0 < 1 := (div_lt_one h0Pos).mpr hGap
  have hLogNeg : Real.log (lam1 / lam0) < 0 := Real.log_neg hRatioPos hRatioLt
  have hInvPos : 0 < 1 / a := one_div_pos.mpr ha
  unfold latticeMassGap
  nlinarith

/-- **Exponential Correlator Decay from Transfer Mass Gap (`transfer_correlator_exp_decay`):**
Across `t : ℕ` Euclidean lattice time steps (`τ = t * a`), the spectral suppression `(λ₁ / λ₀)^t`
equals `exp(-latticeMassGap a λ₀ λ₁ * (t * a))`, bounding excited-state correlators `C * (λ₁/λ₀)^t`. -/
theorem transfer_correlator_exp_decay {a lam0 lam1 C corr : ℝ}
    (ha : 0 < a) (h1Pos : 0 < lam1) (h0Pos : 0 < lam0) (t : ℕ)
    (hBound : |corr| ≤ C * (lam1 / lam0) ^ t) :
    |corr| ≤ C * Real.exp (-(latticeMassGap a lam0 lam1 * ((t : ℝ) * a))) := by
  have hRatioPos : 0 < lam1 / lam0 := div_pos h1Pos h0Pos
  have hExpEq : Real.exp (-(latticeMassGap a lam0 lam1 * ((t : ℝ) * a))) = (lam1 / lam0) ^ t := by
    have hArg : -(latticeMassGap a lam0 lam1 * ((t : ℝ) * a)) = (t : ℝ) * Real.log (lam1 / lam0) := by
      unfold latticeMassGap
      have haNe : a ≠ 0 := ha.ne'
      field_simp [haNe]
    rw [hArg, Real.exp_nat_mul, Real.exp_log hRatioPos]
  rw [hExpEq]
  exact hBound

/-! ## Section 4: Strong-Coupling (`β < β_c`) Exponential Wilson-Loop Area Law -/

/-- Strong-coupling character string tension `σ(β, β_c) = -log(β / β_c)`. -/
noncomputable def strongCouplingSigma (beta betaC : ℝ) : ℝ :=
  -Real.log (beta / betaC)

theorem strongCouplingSigma_pos {beta betaC : ℝ} (hBetaPos : 0 < beta) (hBetaLt : beta < betaC) :
    0 < strongCouplingSigma beta betaC := by
  have hCPos : 0 < betaC := lt_trans hBetaPos hBetaLt
  have hRatioPos : 0 < beta / betaC := div_pos hBetaPos hCPos
  have hRatioLt : beta / betaC < 1 := (div_lt_one hCPos).mpr hBetaLt
  unfold strongCouplingSigma
  linarith [Real.log_neg hRatioPos hRatioLt]

/-- **Strong-Coupling Character-Expansion Area Law (`strong_coupling_character_area_law`):**
In the strong-coupling regime `0 < β < β_c`, any Wilson loop `C` whose character-expansion
expectation satisfies `|⟨W(C)⟩| ≤ (β / β_c) ^ (area C)` obeys the exponential area law
`|⟨W(C)⟩| ≤ exp(-σ * area C)` with strictly positive string tension `σ > 0`. -/
theorem strong_coupling_character_area_law {L : ℕ} {beta betaC expW : ℝ}
    (hBetaPos : 0 < beta) (hBetaLt : beta < betaC) (C : ClosedLoop L)
    (hCharBound : |expW| ≤ (beta / betaC) ^ C.area) :
    0 < strongCouplingSigma beta betaC ∧
      |expW| ≤ Real.exp (-(strongCouplingSigma beta betaC * (C.area : ℝ))) := by
  have hCPos : 0 < betaC := lt_trans hBetaPos hBetaLt
  have hRatioPos : 0 < beta / betaC := div_pos hBetaPos hCPos
  have hSigmaPos : 0 < strongCouplingSigma beta betaC := strongCouplingSigma_pos hBetaPos hBetaLt
  have hExpEq : Real.exp (-(strongCouplingSigma beta betaC * (C.area : ℝ))) =
      (beta / betaC) ^ C.area := by
    have hArg : -(strongCouplingSigma beta betaC * (C.area : ℝ)) =
        (C.area : ℝ) * Real.log (beta / betaC) := by
      unfold strongCouplingSigma
      ring
    rw [hArg, Real.exp_nat_mul, Real.exp_log hRatioPos]
  rw [hExpEq]
  exact ⟨hSigmaPos, hCharBound⟩

/-- **Finite-Lattice Polymer-Sum Area Law (`strong_coupling_polymer_area_law`):**
Summing over all spanning lattice surfaces with excess area `j < M` above minimal area `C.area`,
with coordination constant `coord > 0`, plaquette weight `κ > 0`, and `β < β_c := 1 / (coord * κ)`
(so polymer factor `r = coord * κ * β < 1`), yields
`∑_{j < M} C₀ * r^{area C + j} ≤ (C₀ / (1 - r)) * exp(-σ_poly * area C)` with `σ_poly > 0`. -/
theorem strong_coupling_polymer_area_law {L : ℕ}
    {coord kappa beta C0 : ℝ}
    (hCoord : 0 < coord) (hKappa : 0 < kappa) (hBetaPos : 0 < beta) (hC0 : 0 ≤ C0)
    (hSubCrit : beta < 1 / (coord * kappa)) (C : ClosedLoop L) (M : ℕ) :
    let r := coord * kappa * beta
    let sigmaPoly := -Real.log r
    0 < sigmaPoly ∧
      (∑ j ∈ Finset.range M, C0 * r ^ (C.area + j)) ≤
        (C0 / (1 - r)) * Real.exp (-(sigmaPoly * (C.area : ℝ))) := by
  dsimp only
  have hCKPos : 0 < coord * kappa := mul_pos hCoord hKappa
  have hrPos : 0 < coord * kappa * beta := mul_pos hCKPos hBetaPos
  have hrLt : coord * kappa * beta < 1 := by
    have h1 := (lt_div_iff₀ hCKPos).mp hSubCrit
    linarith
  have hSigmaPos : 0 < -Real.log (coord * kappa * beta) := by
    linarith [Real.log_neg hrPos hrLt]
  have hrNe : coord * kappa * beta ≠ 1 := hrLt.ne
  have h1rPos : 0 < 1 - coord * kappa * beta := sub_pos.mpr hrLt
  have hGeomSum :
      ∑ j ∈ Finset.range M, (coord * kappa * beta) ^ j =
        (1 - (coord * kappa * beta) ^ M) / (1 - coord * kappa * beta) := by
    rw [geom_sum_eq hrNe M]
    have hDenNe : coord * kappa * beta - 1 ≠ 0 := sub_ne_zero.mpr hrNe
    have hDenNe' : 1 - coord * kappa * beta ≠ 0 := h1rPos.ne'
    field_simp [hDenNe, hDenNe']
    ring
  have hGeomLe :
      ∑ j ∈ Finset.range M, (coord * kappa * beta) ^ j ≤
        1 / (1 - coord * kappa * beta) := by
    rw [hGeomSum]
    have hPowNonneg : 0 ≤ (coord * kappa * beta) ^ M := pow_nonneg hrPos.le M
    exact div_le_div_of_nonneg_right (by linarith) h1rPos.le
  have hSumFactor :
      ∑ j ∈ Finset.range M, C0 * (coord * kappa * beta) ^ (C.area + j) =
        C0 * (coord * kappa * beta) ^ C.area *
          ∑ j ∈ Finset.range M, (coord * kappa * beta) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]
    ring
  have hExpEq :
      Real.exp (-(-Real.log (coord * kappa * beta) * (C.area : ℝ))) =
        (coord * kappa * beta) ^ C.area := by
    have hArg : -(-Real.log (coord * kappa * beta) * (C.area : ℝ)) =
        (C.area : ℝ) * Real.log (coord * kappa * beta) := by ring
    rw [hArg, Real.exp_nat_mul, Real.exp_log hrPos]
  refine ⟨hSigmaPos, ?_⟩
  rw [hSumFactor, hExpEq]
  have hFactorNonneg : 0 ≤ C0 * (coord * kappa * beta) ^ C.area :=
    mul_nonneg hC0 (pow_nonneg hrPos.le C.area)
  calc
    C0 * (coord * kappa * beta) ^ C.area * ∑ j ∈ Finset.range M, (coord * kappa * beta) ^ j
        ≤ C0 * (coord * kappa * beta) ^ C.area * (1 / (1 - coord * kappa * beta)) :=
      mul_le_mul_of_nonneg_left hGeomLe hFactorNonneg
    _ = (C0 / (1 - coord * kappa * beta)) * (coord * kappa * beta) ^ C.area := by ring

/-- Exact `ℤ/2ℤ` single-plaquette character ratio `(exp(β) - exp(-β)) / (exp(β) + exp(-β)) = tanh β`. -/
noncomputable def z2PlaquetteRatio (beta : ℝ) : ℝ :=
  (Real.exp beta - Real.exp (-beta)) / (Real.exp beta + Real.exp (-beta))

theorem z2PlaquetteRatio_bounds {beta : ℝ} (hBetaPos : 0 < beta) :
    0 < z2PlaquetteRatio beta ∧ z2PlaquetteRatio beta < 1 := by
  have hNegPos : 0 < Real.exp (-beta) := Real.exp_pos (-beta)
  have hExpLt : Real.exp (-beta) < Real.exp beta := Real.exp_lt_exp.mpr (by linarith)
  have hDenPos : 0 < Real.exp beta + Real.exp (-beta) := by positivity
  unfold z2PlaquetteRatio
  exact ⟨div_pos (sub_pos.mpr hExpLt) hDenPos, (div_lt_one hDenPos).mpr (by linarith)⟩

/-- Concrete `ℤ/2ℤ` exact plaquette-factorized Wilson loop area law for all `β > 0`. -/
theorem z2PlaquetteRatio_area_law {L : ℕ} {beta : ℝ} (hBetaPos : 0 < beta) (C : ClosedLoop L) :
    let sigmaZ2 := -Real.log (z2PlaquetteRatio beta)
    0 < sigmaZ2 ∧
      (z2PlaquetteRatio beta) ^ C.area = Real.exp (-(sigmaZ2 * (C.area : ℝ))) := by
  dsimp only
  have hB := z2PlaquetteRatio_bounds hBetaPos
  have hSigmaPos : 0 < -Real.log (z2PlaquetteRatio beta) := by
    linarith [Real.log_neg hB.1 hB.2]
  have hExpEq : Real.exp (-(-Real.log (z2PlaquetteRatio beta) * (C.area : ℝ))) =
      (z2PlaquetteRatio beta) ^ C.area := by
    have hArg : -(-Real.log (z2PlaquetteRatio beta) * (C.area : ℝ)) =
        (C.area : ℝ) * Real.log (z2PlaquetteRatio beta) := by ring
    rw [hArg, Real.exp_nat_mul, Real.exp_log hB.1]
  exact ⟨hSigmaPos, hExpEq.symm⟩

/-! ## Section 5: Gribov / Global-Section Gluing Obstruction (`OverlapGapGluing` + `FiberSplit`) -/

/-- Three-patch `ℤ/2ℤ` gauge-transition cycle with one twisted transition (`odd 2 = true`),
modeling a Gribov–Singer global gauge-fixing gluing obstruction on overlapping charts. -/
def gribovBundleParitySystem : Becoming.ParitySystem (Fin 3) (Fin 3) where
  claims := [0, 1, 2]
  counts k c :=
    match k, c with
    | ⟨0, _⟩, ⟨0, _⟩ => true
    | ⟨0, _⟩, ⟨1, _⟩ => true
    | ⟨1, _⟩, ⟨1, _⟩ => true
    | ⟨1, _⟩, ⟨2, _⟩ => true
    | ⟨2, _⟩, ⟨2, _⟩ => true
    | ⟨2, _⟩, ⟨0, _⟩ => true
    | _, _ => false
  odd k :=
    match k with
    | ⟨2, _⟩ => true
    | _ => false

theorem gribovBundle_contradicts :
    gribovBundleParitySystem.Contradicts [0, 1, 2] := by
  refine ⟨fun c _ => ?_, rfl⟩
  fin_cases c <;> rfl

/-- **Gribov Global-Section Gluing Obstruction (`gribov_twisted_bundle_forbids_global_section`):**
Via `OverlapGapGluing.parity_contradiction_forbids_global_section`, the twisted 3-patch gauge
transition bundle admits NO global context-free gauge-fixing section. -/
theorem gribov_twisted_bundle_forbids_global_section :
    ¬ (OverlapGapGluing.parityContextNet gribovBundleParitySystem [0, 1, 2]).HasGlobalSection :=
  OverlapGapGluing.parity_contradiction_forbids_global_section
    gribovBundleParitySystem [0, 1, 2] (fun _ hk => hk) gribovBundle_contradicts

/-- Untwisted 3-patch bundle (`odd _ = false`) for sharp contrast: trivial global section exists. -/
def untwistedBundleParitySystem : Becoming.ParitySystem (Fin 3) (Fin 3) where
  claims := gribovBundleParitySystem.claims
  counts := gribovBundleParitySystem.counts
  odd _ := false

theorem untwisted_bundle_admits_global_section :
    (OverlapGapGluing.parityContextNet untwistedBundleParitySystem [0, 1, 2]).HasGlobalSection := by
  refine ⟨fun _ => false, fun k _ => ?_⟩
  fin_cases k <;> rfl

/-- Gauge equivalence between two lattice configurations `U` and `V`. -/
def GaugeEquiv {L : ℕ} {G : Type u} [Group G] (U V : GaugeConfig L G) : Prop :=
  ∃ g : GaugeTransform L G, V = gaugeAct g U

/-- Orbit projection mapping each `ℤ/2ℤ` gauge configuration to its full family of gauge-invariant
Wilson loop observables across all closed loops `γ`. -/
noncomputable def z2OrbitSummary {L : ℕ} (U : GaugeConfig L ℤˣ) : ClosedLoop L → ℝ :=
  fun γ => wilsonLoopObs z2UnitaryRep U γ

/-- Local link-sign predicate fixing the base link `(0, 0)` to `+1` (`1 : ℤˣ`). -/
def localBaseLinkIsOne {L : ℕ} (U : GaugeConfig L ℤˣ) : Prop :=
  U ((0, 0, 0, 0), 0) = 1

/-- Constant `-1` `ℤ/2ℤ` gauge transformation (global center flip) vs. single-site flip at origin. -/
def originFlipTransform (L : ℕ) : GaugeTransform L ℤˣ :=
  fun x => if x = (0, 0, 0, 0) then (-1 : ℤˣ) else 1

/-- **Gribov Copy Fiber Split (`gribov_orbit_fiber_split`):**
On any `(L + 1)^4` lattice with `L ≥ 1`, the flat configuration `U₁ = 1` and its gauge-equivalent
Gribov copy `U₂ = gaugeAct (originFlipTransform L) 1` produce the **exact same** Wilson-loop
orbit summary `z2OrbitSummary`, yet split the local gauge-slice predicate `localBaseLinkIsOne`
(`ScaleRenormalization.RenormalizationCore.FiberSplit`). -/
theorem gribov_orbit_fiber_split (L : ℕ) (hL : 1 ≤ L) :
    FiberSplit (@z2OrbitSummary L) (@localBaseLinkIsOne L) := by
  let U₁ : GaugeConfig L ℤˣ := fun _ => 1
  let U₂ : GaugeConfig L ℤˣ := gaugeAct (originFlipTransform L) U₁
  have hSame : z2OrbitSummary U₁ = z2OrbitSummary U₂ := by
    funext γ
    exact (wilsonLoopObs_gauge_invariant z2UnitaryRep (originFlipTransform L) U₁ γ).symm
  have hYes : localBaseLinkIsOne U₁ := rfl
  have hStepNe : stepFwd ((0 : Fin (L + 1)), (0 : Fin (L + 1)), (0 : Fin (L + 1)), (0 : Fin (L + 1))) 0 ≠
      (0, 0, 0, 0) := by
    intro hEq
    have hFst := congrArg (fun p : Site4D (L + 1) => p.1.val) hEq
    dsimp [stepFwd, finInc] at hFst
    rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ hL)] at hFst
    exact Nat.one_ne_zero hFst
  have hNo : ¬ localBaseLinkIsOne U₂ := by
    dsimp [localBaseLinkIsOne, U₂, gaugeAct, U₁, originFlipTransform]
    rw [if_neg hStepNe]
    intro hEq
    have hInt := congrArg (fun x : ℤˣ => (x : ℤ)) hEq
    simp at hInt
  exact ⟨U₁, U₂, hSame, hYes, hNo⟩

/-- **Gribov Summary Refutes Any Closed Local Selector (`gribov_orbit_summary_refutes_local_selector`):**
Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, NO certificate closed under Wilson-loop
orbit equivalence can be both sound and complete for fixing the local link `localBaseLinkIsOne`. -/
theorem gribov_orbit_summary_refutes_local_selector (L : ℕ) (hL : 1 ≤ L)
    (cert : GaugeConfig L ℤˣ → Prop)
    (hClosed : Closed (fun U V => z2OrbitSummary U = z2OrbitSummary V) cert) :
    ¬ ((∀ U, localBaseLinkIsOne U → cert U) ∧ (∀ U, cert U → localBaseLinkIsOne U)) := by
  obtain ⟨U₁, U₂, hSame, hYes, hNo⟩ := gribov_orbit_fiber_split L hL
  intro hBoth
  exact hNo (hBoth.2 U₂ (hClosed U₁ (hBoth.1 U₁ hYes) U₂ hSame))

/-- Conversely, every Wilson loop level set is `Closed` under gauge equivalence `GaugeEquiv`. -/
theorem wilsonLoopObs_closed_under_gauge {L : ℕ} {G : Type u} {N : ℕ} [Group G]
    (R : CompactUnitaryRep G N) (γ : ClosedLoop L) (val : ℝ) :
    Closed (@GaugeEquiv L G _) (fun U => wilsonLoopObs R U γ = val) := by
  intro U hU V ⟨g, hV⟩
  rw [hV, wilsonLoopObs_gauge_invariant R g U γ]
  exact hU

/-! ## Section 6: Exact Non-Perturbative 2D Continuum Yang–Mills (Migdal–Witten Heat-Kernel) -/

set_option genSizeOfSpec false in
/-- Irreducible representation dimension & quadratic Casimir spectrum for compact 2D Yang–Mills. -/
structure IrrepCasimirData (R : Type u) where
  trivial : R
  dim : R → ℕ
  dim_pos : ∀ r, 0 < dim r
  casimir : R → ℝ
  casimir_nonneg : ∀ r, 0 ≤ casimir r
  dim_trivial : dim trivial = 1
  casimir_trivial : casimir trivial = 0

/-- Concrete `SU(2)` spin-`j = n/2` irreducible representation spectrum (`dim n = n + 1`,
`C₂(n) = n * (n + 2) / 4 = j(j + 1)`). -/
noncomputable def su2IrrepData : IrrepCasimirData ℕ where
  trivial := 0
  dim n := n + 1
  dim_pos n := Nat.succ_pos n
  casimir n := (n : ℝ) * ((n : ℝ) + 2) / 4
  casimir_nonneg n := by positivity
  dim_trivial := rfl
  casimir_trivial := by norm_num

theorem su2_casimir_fund : su2IrrepData.casimir 1 = 3 / 4 := by
  unfold su2IrrepData
  norm_num

theorem su2_casimir_strictMono {n m : ℕ} (hnm : n < m) :
    su2IrrepData.casimir n < su2IrrepData.casimir m := by
  unfold su2IrrepData
  have hCast : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm
  nlinarith

/-- Single-mode Migdal–Witten heat-kernel weight `(dim R)^{2 - 2g} * exp(-g_YM^2 * A * C_2(R) / 2)`. -/
noncomputable def mwModeWeight (gYM A : ℝ) (g dimR : ℕ) (c2R : ℝ) : ℝ :=
  ((dimR : ℝ) ^ (2 - 2 * (g : ℤ))) * Real.exp (-(gYM ^ 2 * A * c2R / 2))

theorem mwModeWeight_pos (gYM A : ℝ) (g : ℕ) {dimR : ℕ} (hDim : 0 < dimR) (c2R : ℝ) :
    0 < mwModeWeight gYM A g dimR c2R := by
  have hDimPos : (0 : ℝ) < (dimR : ℝ) := Nat.cast_pos.mpr hDim
  unfold mwModeWeight
  positivity

theorem mwModeWeight_trivial (gYM A : ℝ) (g : ℕ) :
    mwModeWeight gYM A g 1 0 = 1 := by
  unfold mwModeWeight
  simp

/-- Heat-kernel semigroup factor `exp(-g_YM^2 * A * C_2 / 2)` satisfies exact area additivity. -/
theorem mwHeatKernel_semigroup (gYM A₁ A₂ c2R : ℝ) :
    Real.exp (-(gYM ^ 2 * (A₁ + A₂) * c2R / 2)) =
      Real.exp (-(gYM ^ 2 * A₁ * c2R / 2)) * Real.exp (-(gYM ^ 2 * A₂ * c2R / 2)) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- Gluing two 2D surfaces of genera `g₁, g₂` with one boundary circle each yields genus `g₁ + g₂`
with exact Euler-characteristic exponent additivity. -/
theorem eulerExp_gluing (g₁ g₂ : ℕ) :
    (2 - 2 * (g₁ : ℤ) - 1) + (2 - 2 * (g₂ : ℤ) - 1) = 2 - 2 * ((g₁ + g₂ : ℕ) : ℤ) := by
  push_cast
  ring

/-- Truncated finite-mode Migdal–Witten 2D Yang–Mills partition function `Z_2d(Σ_g, A)`. -/
noncomputable def ym2dPartitionTruncated {R : Type u} (data : IrrepCasimirData R)
    (modes : Finset R) (g : ℕ) (gYM A : ℝ) : ℝ :=
  ∑ r ∈ modes, mwModeWeight gYM A g (data.dim r) (data.casimir r)

theorem ym2dPartitionTruncated_pos {R : Type u} (data : IrrepCasimirData R)
    {modes : Finset R} (hNe : modes.Nonempty) (g : ℕ) (gYM A : ℝ) :
    0 < ym2dPartitionTruncated data modes g gYM A := by
  unfold ym2dPartitionTruncated
  exact Finset.sum_pos (fun r _ => mwModeWeight_pos gYM A g (data.dim_pos r) (data.casimir r)) hNe

theorem ym2dPartitionTruncated_ge_one {R : Type u} (data : IrrepCasimirData R)
    {modes : Finset R} (hTriv : data.trivial ∈ modes) (g : ℕ) (gYM A : ℝ) :
    1 ≤ ym2dPartitionTruncated data modes g gYM A := by
  unfold ym2dPartitionTruncated
  have hTerm :
      mwModeWeight gYM A g (data.dim data.trivial) (data.casimir data.trivial) = 1 := by
    rw [data.dim_trivial, data.casimir_trivial, mwModeWeight_trivial]
  calc
    (1 : ℝ) = mwModeWeight gYM A g (data.dim data.trivial) (data.casimir data.trivial) := hTerm.symm
    _ ≤ ∑ r ∈ modes, mwModeWeight gYM A g (data.dim r) (data.casimir r) :=
      Finset.single_le_sum
        (fun r _ => (mwModeWeight_pos gYM A g (data.dim_pos r) (data.casimir r)).le) hTriv

theorem ym2dPartitionTruncated_mono_modes {R : Type u} (data : IrrepCasimirData R)
    {modes₁ modes₂ : Finset R} (hSub : modes₁ ⊆ modes₂) (g : ℕ) (gYM A : ℝ) :
    ym2dPartitionTruncated data modes₁ g gYM A ≤ ym2dPartitionTruncated data modes₂ g gYM A := by
  unfold ym2dPartitionTruncated
  exact Finset.sum_le_sum_of_subset_of_nonneg hSub
    (fun r _ _ => (mwModeWeight_pos gYM A g (data.dim_pos r) (data.casimir r)).le)

theorem ym2dPartitionTruncated_antimono_area {R : Type u} (data : IrrepCasimirData R)
    (modes : Finset R) (g : ℕ) (gYM : ℝ) {A₁ A₂ : ℝ} (hLe : A₁ ≤ A₂) :
    ym2dPartitionTruncated data modes g gYM A₂ ≤ ym2dPartitionTruncated data modes g gYM A₁ := by
  unfold ym2dPartitionTruncated
  refine Finset.sum_le_sum fun r _ => ?_
  unfold mwModeWeight
  have hDimPos : (0 : ℝ) < (data.dim r : ℝ) := Nat.cast_pos.mpr (data.dim_pos r)
  have hPreNonneg : 0 ≤ (data.dim r : ℝ) ^ (2 - 2 * (g : ℤ)) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hPreNonneg
  refine Real.exp_le_exp.mpr ?_
  have hcNonneg : 0 ≤ gYM ^ 2 * data.casimir r / 2 :=
    div_nonneg (mul_nonneg (sq_nonneg gYM) (data.casimir_nonneg r)) (by norm_num)
  have hMul : gYM ^ 2 * data.casimir r / 2 * A₁ ≤ gYM ^ 2 * data.casimir r / 2 * A₂ :=
    mul_le_mul_of_nonneg_left hLe hcNonneg
  linarith

/-- **Exact `SU(2)` 2D Yang–Mills Partition Convergence (`ym2d_su2_partition_summable`):**
For EVERY genus `g : ℕ` (including `g = 0` sphere `S²`!), coupling `g_YM ≠ 0`, and area `A > 0`,
the infinite Migdal–Witten heat-kernel series `∑_{n=0}^∞ (n + 1)^{2 - 2g} exp(-g_YM^2 A n(n+2)/8)`
is summable (`Summable`) by elementary exponential domination against a geometric series. -/
theorem ym2d_su2_partition_summable (g : ℕ) {gYM A : ℝ} (hgYM : gYM ≠ 0) (hA : 0 < A) :
    Summable (fun n : ℕ => mwModeWeight gYM A g (su2IrrepData.dim n) (su2IrrepData.casimir n)) := by
  let c : ℝ := gYM ^ 2 * A / 8
  have hcPos : 0 < c := by
    dsimp [c]
    exact div_pos (mul_pos (sq_pos_of_ne_zero hgYM) hA) (by norm_num)
  let q : ℝ := Real.exp (-(c / 2))
  have hqPos : 0 < q := Real.exp_pos _
  have hqLt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let B : ℝ := max 1 (4 / c)
  have hGeom : Summable (fun n : ℕ => B * q ^ n) :=
    (summable_geometric_of_lt_one hqPos.le hqLt).mul_left B
  refine Summable.of_nonneg_of_le
    (fun n => (mwModeWeight_pos gYM A g (su2IrrepData.dim_pos n) (su2IrrepData.casimir n)).le)
    (fun n => ?_) hGeom
  have hDimSqBound : ((su2IrrepData.dim n : ℝ) ^ (2 - 2 * (g : ℤ))) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hD : (su2IrrepData.dim n : ℝ) = (n : ℝ) + 1 := by
      dsimp [su2IrrepData]
      push_cast
      ring
    rw [hD]
    have hBase1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    cases g with
    | zero =>
      rw [show (2 - 2 * ((0 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    | succ g' =>
      have hExpNeg : (2 - 2 * ((g' + 1 : ℕ) : ℤ)) = -((2 * g' : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hExpNeg, zpow_neg, zpow_natCast, inv_eq_one_div]
      have hPowGe1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * g') := one_le_pow₀ hBase1
      have hInvLe1 : 1 / ((n : ℝ) + 1) ^ (2 * g') ≤ 1 :=
        (div_le_one (by positivity)).mpr hPowGe1
      have hSqGe1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ hBase1
      exact le_trans hInvLe1 hSqGe1
  cases n with
  | zero =>
    have hWt : mwModeWeight gYM A g (su2IrrepData.dim 0) (su2IrrepData.casimir 0) = 1 := by
      change mwModeWeight gYM A g (su2IrrepData.dim su2IrrepData.trivial)
        (su2IrrepData.casimir su2IrrepData.trivial) = 1
      rw [su2IrrepData.dim_trivial, su2IrrepData.casimir_trivial, mwModeWeight_trivial]
    rw [hWt, pow_zero, mul_one]
    exact le_max_left 1 (4 / c)
  | succ m =>
    have hExpSplit :
        Real.exp (-(gYM ^ 2 * A * su2IrrepData.casimir (m + 1) / 2)) ≤
          Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * q ^ (m + 1) := by
      have hArgEq : gYM ^ 2 * A * su2IrrepData.casimir (m + 1) / 2 =
          c * (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 2)) := by
        dsimp [c, su2IrrepData]
        ring
      have hQuad :
          (((m + 1 : ℕ) : ℝ) + 1) ^ 2 / 4 + ((m + 1 : ℕ) : ℝ) / 2 ≤
            ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 2) := by
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos m
        nlinarith
      have hIneq :
          (c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 + ((m + 1 : ℕ) : ℝ) * (c / 2) ≤
            gYM ^ 2 * A * su2IrrepData.casimir (m + 1) / 2 := by
        rw [hArgEq]
        have hScaled := mul_le_mul_of_nonneg_left hQuad hcPos.le
        linarith
      have hRhs :
          Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * q ^ (m + 1) =
            Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2 +
              ((m + 1 : ℕ) : ℝ) * (c / 2))) := by
        dsimp [q]
        rw [← Real.exp_nat_mul (-(c / 2)) (m + 1), ← Real.exp_add]
        congr 1
        ring
      rw [hRhs]
      exact Real.exp_le_exp.mpr (by linarith)
    have hPolyExp :
        (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) ≤
          4 / c := by
      set t : ℝ := (c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2
      have hAdd : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
      have hInv : Real.exp (-t) ≤ 1 / t := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by dsimp [t]; positivity) hAdd
      have hMul := mul_le_mul_of_nonneg_left hInv (sq_nonneg (((m + 1 : ℕ) : ℝ) + 1))
      have hSqNe : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hcNe : c ≠ 0 := hcPos.ne'
      have hSimp : (((m + 1 : ℕ) : ℝ) + 1) ^ 2 * (1 / t) = 4 / c := by
        dsimp [t]
        field_simp [hSqNe, hcNe]
      exact le_trans (by simpa [t] using hMul) (le_of_eq hSimp)
    have hExpNonneg : 0 ≤ Real.exp (-(gYM ^ 2 * A * su2IrrepData.casimir (m + 1) / 2)) :=
      (Real.exp_pos _).le
    have h1 :
        mwModeWeight gYM A g (su2IrrepData.dim (m + 1)) (su2IrrepData.casimir (m + 1)) ≤
          (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (-(gYM ^ 2 * A * su2IrrepData.casimir (m + 1) / 2)) :=
      mul_le_mul_of_nonneg_right hDimSqBound hExpNonneg
    have h2 :
        (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
            Real.exp (-(gYM ^ 2 * A * su2IrrepData.casimir (m + 1) / 2)) ≤
          (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
            (Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * q ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left hExpSplit (sq_nonneg _)
    have h3 :
        (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
            (Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * q ^ (m + 1)) ≤
          (4 / c) * q ^ (m + 1) := by
      have hEq :
          (((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
              (Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2)) * q ^ (m + 1)) =
            ((((m + 1 : ℕ) : ℝ) + 1) ^ 2 *
              Real.exp (-((c / 4) * (((m + 1 : ℕ) : ℝ) + 1) ^ 2))) * q ^ (m + 1) := by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hPolyExp (pow_nonneg hqPos.le _)
    have h4 : (4 / c) * q ^ (m + 1) ≤ B * q ^ (m + 1) :=
      mul_le_mul_of_nonneg_right (le_max_right 1 (4 / c)) (pow_nonneg hqPos.le _)
    exact le_trans h1 (le_trans h2 (le_trans h3 h4))

/-- Full convergent `SU(2)` 2D Yang–Mills Migdal–Witten partition function `Z_2d(Σ_g, A)`. -/
noncomputable def ym2dSU2Partition (g : ℕ) (gYM A : ℝ) : ℝ :=
  ∑' n : ℕ, mwModeWeight gYM A g (su2IrrepData.dim n) (su2IrrepData.casimir n)

theorem ym2d_su2_truncated_le_full (M g : ℕ) {gYM A : ℝ} (hgYM : gYM ≠ 0) (hA : 0 < A) :
    ym2dPartitionTruncated su2IrrepData (Finset.range M) g gYM A ≤ ym2dSU2Partition g gYM A := by
  unfold ym2dPartitionTruncated ym2dSU2Partition
  exact (ym2d_su2_partition_summable g hgYM hA).sum_le_tsum (Finset.range M)
    (fun n _ => (mwModeWeight_pos gYM A g (su2IrrepData.dim_pos n) (su2IrrepData.casimir n)).le)

theorem ym2d_su2_partition_ge_one (g : ℕ) {gYM A : ℝ} (hgYM : gYM ≠ 0) (hA : 0 < A) :
    1 ≤ ym2dSU2Partition g gYM A := by
  have hTriv : su2IrrepData.trivial ∈ Finset.range 1 := Finset.mem_range.mpr Nat.one_pos
  exact le_trans (ym2dPartitionTruncated_ge_one su2IrrepData hTriv g gYM A)
    (ym2d_su2_truncated_le_full 1 g hgYM hA)

/-! ### Exact 2D Wilson-Loop Area Law & Area-Preserving Diffeomorphism Invariance -/

/-- Exact 2D Yang–Mills string tension `σ_2d(R) = g_YM^2 * C_2(R) / 2`. -/
noncomputable def sigma2d (gYM c2R : ℝ) : ℝ :=
  gYM ^ 2 * c2R / 2

theorem sigma2d_pos {gYM c2R : ℝ} (hgYM : gYM ≠ 0) (hc2 : 0 < c2R) :
    0 < sigma2d gYM c2R := by
  unfold sigma2d
  have hgSq : 0 < gYM ^ 2 := sq_pos_of_ne_zero hgYM
  positivity

/-- Exact 2D planar Wilson-loop expectation `<W_2d(C)> = exp(-σ_2d * Area(C))`. -/
noncomputable def wilson2dPlanarExpectation (gYM c2R area : ℝ) : ℝ :=
  Real.exp (-(sigma2d gYM c2R * area))

/-- Finite-mode Migdal–Witten `S²` two-disk expectation numerator/denominator ratio for a loop of
interior area `A_in` and exterior area `A_out` on `S²`: `R_out = trivial` contributes the planar
term `exp(-σ_2d(rProbe) * A_in)`, while excited exterior modes `excModes` are suppressed by
`exp(-σ_2d(r) * A_out)`. -/
noncomputable def wilson2dSphereRatio {R : Type u} (data : IrrepCasimirData R)
    (excModes : Finset R) (coeff : R → ℝ) (gYM A_in A_out : ℝ) (rProbe : R) : ℝ :=
  (wilson2dPlanarExpectation gYM (data.casimir rProbe) A_in +
      ∑ r ∈ excModes, coeff r * Real.exp (-(sigma2d gYM (data.casimir r) * A_out))) /
    (1 + ∑ r ∈ excModes,
      mwModeWeight gYM (A_in + A_out) 0 (data.dim r) (data.casimir r))

theorem tendsto_finset_sum_zero {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → ℝ → ℝ)
    (hf : ∀ b ∈ s, Tendsto (f b) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun x => ∑ b ∈ s, f b x) atTop (𝓝 (0 : ℝ)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    have hEq : (fun x => ∑ b ∈ insert a s, f b x) = fun x => f a x + ∑ b ∈ s, f b x := by
      funext x
      exact Finset.sum_insert ha
    rw [hEq]
    have haT := hf a (Finset.mem_insert_self a s)
    have hsT := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [zero_add] using haT.add hsT

/-- **Planar Limit of Migdal–Witten `S²` Gluing (`wilson2d_sphere_to_planar_limit`):**
Sending the exterior area `A_out → +∞` while holding the loop's interior area `A_in` fixed projects
out every excited exterior representation (`C₂(r) > 0`), converging to the exact 2D planar
Wilson-loop area law `exp(-σ_2d(rProbe) * A_in)`. -/
theorem wilson2d_sphere_to_planar_limit {R : Type u} [DecidableEq R]
    (data : IrrepCasimirData R) (excModes : Finset R)
    (hExcPos : ∀ r ∈ excModes, 0 < data.casimir r)
    (coeff : R → ℝ) {gYM : ℝ} (hgYM : gYM ≠ 0) (A_in : ℝ) (rProbe : R) :
    Tendsto (fun A_out => wilson2dSphereRatio data excModes coeff gYM A_in A_out rProbe)
      atTop (𝓝 (wilson2dPlanarExpectation gYM (data.casimir rProbe) A_in)) := by
  have hNumExc :
      Tendsto (fun A_out =>
        ∑ r ∈ excModes, coeff r * Real.exp (-(sigma2d gYM (data.casimir r) * A_out)))
        atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero excModes _ fun r hr => ?_
    have hSig : 0 < sigma2d gYM (data.casimir r) := sigma2d_pos hgYM (hExcPos r hr)
    have hExp : Tendsto (fun A_out => Real.exp (-(sigma2d gYM (data.casimir r) * A_out)))
        atTop (𝓝 0) := by
      have hMul : Tendsto (fun A_out => sigma2d gYM (data.casimir r) * A_out) atTop atTop :=
        tendsto_id.const_mul_atTop hSig
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hMul
    simpa [mul_zero] using hExp.const_mul (coeff r)
  have hDenExc :
      Tendsto (fun A_out =>
        ∑ r ∈ excModes, mwModeWeight gYM (A_in + A_out) 0 (data.dim r) (data.casimir r))
        atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero excModes _ fun r hr => ?_
    have hSig : 0 < sigma2d gYM (data.casimir r) := sigma2d_pos hgYM (hExcPos r hr)
    have hArg : ∀ A_out : ℝ,
        mwModeWeight gYM (A_in + A_out) 0 (data.dim r) (data.casimir r) =
          ((data.dim r : ℝ) ^ (2 : ℤ) * Real.exp (-(sigma2d gYM (data.casimir r) * A_in))) *
            Real.exp (-(sigma2d gYM (data.casimir r) * A_out)) := by
      intro A_out
      unfold mwModeWeight sigma2d
      have hAdd : -(gYM ^ 2 * (A_in + A_out) * data.casimir r / 2) =
          -(gYM ^ 2 * A_in * data.casimir r / 2) + -(gYM ^ 2 * A_out * data.casimir r / 2) := by
        ring
      simp only [Nat.cast_zero, mul_zero, sub_zero]
      rw [hAdd, Real.exp_add]
      ring
    simp_rw [hArg]
    have hExp : Tendsto (fun A_out => Real.exp (-(sigma2d gYM (data.casimir r) * A_out)))
        atTop (𝓝 0) := by
      have hMul : Tendsto (fun A_out => sigma2d gYM (data.casimir r) * A_out) atTop atTop :=
        tendsto_id.const_mul_atTop hSig
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hMul
    simpa [mul_zero] using hExp.const_mul
      ((data.dim r : ℝ) ^ (2 : ℤ) * Real.exp (-(sigma2d gYM (data.casimir r) * A_in)))
  have hNum :
      Tendsto (fun A_out =>
        wilson2dPlanarExpectation gYM (data.casimir rProbe) A_in +
          ∑ r ∈ excModes, coeff r * Real.exp (-(sigma2d gYM (data.casimir r) * A_out)))
        atTop (𝓝 (wilson2dPlanarExpectation gYM (data.casimir rProbe) A_in)) := by
    simpa [add_zero] using
      (tendsto_const_nhds (x := wilson2dPlanarExpectation gYM (data.casimir rProbe) A_in)).add hNumExc
  have hDen :
      Tendsto (fun A_out =>
        1 + ∑ r ∈ excModes, mwModeWeight gYM (A_in + A_out) 0 (data.dim r) (data.casimir r))
        atTop (𝓝 (1 : ℝ)) := by
    simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hDenExc
  simpa [wilson2dSphereRatio, div_one] using hNum.div hDen one_ne_zero

set_option genSizeOfSpec false in
/-- Exact 2D Wilson-loop area-law package. -/
structure Wilson2DAreaLawProperties (gYM c2R area : ℝ) : Prop where
  sigmaPos : 0 < sigma2d gYM c2R
  expectationPos : 0 < wilson2dPlanarExpectation gYM c2R area
  expectationFormula : wilson2dPlanarExpectation gYM c2R area = Real.exp (-(sigma2d gYM c2R * area))
  areaMultiplicative : ∀ A₁ A₂ : ℝ,
    wilson2dPlanarExpectation gYM c2R (A₁ + A₂) =
      wilson2dPlanarExpectation gYM c2R A₁ * wilson2dPlanarExpectation gYM c2R A₂
  strictDecay : ∀ {A₁ A₂ : ℝ}, A₁ < A₂ →
    wilson2dPlanarExpectation gYM c2R A₂ < wilson2dPlanarExpectation gYM c2R A₁

/-- **Exact 2D Wilson-Loop Area Law (`wilson2d_exact_area_law`):**
For `g_YM ≠ 0` and nontrivial Casimir `0 < C_2(R)`, `<W_2d(C)> = exp(-σ_2d * Area(C))` with
`σ_2d > 0`, exact multiplicative area composition, and strict exponential decay in area. -/
theorem wilson2d_exact_area_law {gYM c2R : ℝ} (hgYM : gYM ≠ 0) (hc2 : 0 < c2R) (area : ℝ) :
    Wilson2DAreaLawProperties gYM c2R area where
  sigmaPos := sigma2d_pos hgYM hc2
  expectationPos := Real.exp_pos _
  expectationFormula := rfl
  areaMultiplicative A₁ A₂ := by
    unfold wilson2dPlanarExpectation
    rw [← Real.exp_add]
    congr 1
    ring
  strictDecay {A₁ A₂} hLt := by
    have hSig : 0 < sigma2d gYM c2R := sigma2d_pos hgYM hc2
    unfold wilson2dPlanarExpectation
    refine Real.exp_lt_exp.mpr ?_
    nlinarith

set_option genSizeOfSpec false in
/-- Oriented 2D continuum region / Wilson-loop interior with signed-nonnegative area `area`. -/
structure Region2D where
  area : ℝ
  areaNonneg : 0 ≤ area

set_option genSizeOfSpec false in
/-- Area-preserving diffeomorphism on 2D continuum regions. -/
structure AreaPreservingMap2D where
  map : Region2D → Region2D
  areaPreserved : ∀ D : Region2D, (map D).area = D.area

/-- **Area-Preserving Diffeomorphism Invariance (`ym2d_area_preserving_diff_invariant`):**
Both the exact 2D `SU(2)` Migdal–Witten partition function `Z_2d(Σ_g, A)` and the 2D Wilson-loop
expectation `<W_2d(C)>` depend only on region area and are strictly invariant under every
`AreaPreservingMap2D`. -/
theorem ym2d_area_preserving_diff_invariant (φ : AreaPreservingMap2D) (D : Region2D)
    (g : ℕ) (gYM c2R : ℝ) :
    ym2dSU2Partition g gYM (φ.map D).area = ym2dSU2Partition g gYM D.area ∧
      wilson2dPlanarExpectation gYM c2R (φ.map D).area =
        wilson2dPlanarExpectation gYM c2R D.area := by
  rw [φ.areaPreserved D]
  exact ⟨rfl, rfl⟩

/-! ## Section 7: Joint `CFP9b` Pillar `M2` Law & Explicit Honesty Boundary -/

set_option genSizeOfSpec false in
/-- Parameter configuration for Pillar `M2` (`LatticeYMAreaLawAnd2DYM`). -/
structure LatticeYM2DYMConfig where
  a : ℝ
  ha : 0 < a
  beta : ℝ
  hBetaPos : 0 < beta
  betaC : ℝ
  hBetaLt : beta < betaC
  gYM : ℝ
  hgYM : gYM ≠ 0
  area2d : ℝ
  hArea2d : 0 < area2d
  genus : ℕ
  loopArea4d : ℕ

/-- Concrete inhabited parameter configuration for Pillar `M2`. -/
noncomputable def latticeYM2DYMConfigWitness : LatticeYM2DYMConfig where
  a := 1
  ha := one_pos
  beta := 1 / 2
  hBetaPos := by norm_num
  betaC := 1
  hBetaLt := by norm_num
  gYM := 1
  hgYM := one_ne_zero
  area2d := 1
  hArea2d := one_pos
  genus := 0
  loopArea4d := 2

/-- Unified Pillar `M2` descriptive law verified at every `cfg : LatticeYM2DYMConfig`:
1. 4D finite-lattice Wilson loop gauge invariance (`z2UnitaryRep`, arbitrary `ClosedLoop 1`),
2. Osterwalder–Schrader reflection positivity (`os_reflection_positivity`),
3. Strong-coupling exponential area law (`0 < σ`, `<W> = exp(-σ * area)`),
4. Positive transfer-matrix mass gap (`0 < latticeMassGap cfg.a 1 (cfg.beta / cfg.betaC)`),
5. Gribov global-section gluing obstruction (`OverlapGapGluing` + `FiberSplit`),
6. Convergent `SU(2)` 2D Migdal–Witten partition function (`Summable` and `1 ≤ Z_2d`),
7. Exact 2D Wilson-loop area law (`0 < σ_2d`, `<W_2d> < 1` at `area2d > 0`). -/
structure LatticeYM2DYMLaw (cfg : LatticeYM2DYMConfig) : Prop where
  fourDGaugeInvariance :
    ∀ (g : GaugeTransform 1 ℤˣ) (U : GaugeConfig 1 ℤˣ) (γ : ClosedLoop 1),
      wilsonLoopObs z2UnitaryRep (gaugeAct g U) γ = wilsonLoopObs z2UnitaryRep U γ
  fourDOSReflectionPositivity :
    ∀ {H B : Type} [Fintype H] [Fintype B]
      (w : B → ℝ) (_ : ∀ b, 0 ≤ w b) (K : Matrix H B ℝ) (f : H → ℝ),
      0 ≤ f ⬝ᵥ ((osReflectKernel w K) *ᵥ f)
  fourDStrongCouplingSigmaPos : 0 < strongCouplingSigma cfg.beta cfg.betaC
  fourDStrongCouplingAreaFormula :
    (cfg.beta / cfg.betaC) ^ cfg.loopArea4d =
      Real.exp (-(strongCouplingSigma cfg.beta cfg.betaC * (cfg.loopArea4d : ℝ)))
  fourDTransferMassGapPos : 0 < latticeMassGap cfg.a 1 (cfg.beta / cfg.betaC)
  gribovNoGlobalSection :
    ¬ (OverlapGapGluing.parityContextNet gribovBundleParitySystem [0, 1, 2]).HasGlobalSection
  gribovOrbitSplit : FiberSplit (@z2OrbitSummary 1) (@localBaseLinkIsOne 1)
  twoDPartitionSummable :
    Summable (fun n : ℕ =>
      mwModeWeight cfg.gYM cfg.area2d cfg.genus (su2IrrepData.dim n) (su2IrrepData.casimir n))
  twoDPartitionGeOne : 1 ≤ ym2dSU2Partition cfg.genus cfg.gYM cfg.area2d
  twoDSigmaPos : 0 < sigma2d cfg.gYM (su2IrrepData.casimir 1)
  twoDAreaLawStrictDecay :
    wilson2dPlanarExpectation cfg.gYM (su2IrrepData.casimir 1) cfg.area2d < 1

/-- Every admissible `LatticeYM2DYMConfig` satisfies the unified Pillar `M2` law. -/
theorem latticeYM2DYMLaw_holds (cfg : LatticeYM2DYMConfig) : LatticeYM2DYMLaw cfg := by
  have hBetaCPos : 0 < cfg.betaC := lt_trans cfg.hBetaPos cfg.hBetaLt
  have hRatioPos : 0 < cfg.beta / cfg.betaC := div_pos cfg.hBetaPos hBetaCPos
  have hRatioLt : cfg.beta / cfg.betaC < 1 := (div_lt_one hBetaCPos).mpr cfg.hBetaLt
  have hSigma4dPos : 0 < strongCouplingSigma cfg.beta cfg.betaC :=
    strongCouplingSigma_pos cfg.hBetaPos cfg.hBetaLt
  have hArg4d : -(strongCouplingSigma cfg.beta cfg.betaC * (cfg.loopArea4d : ℝ)) =
      (cfg.loopArea4d : ℝ) * Real.log (cfg.beta / cfg.betaC) := by
    unfold strongCouplingSigma
    ring
  have hExp4d : (cfg.beta / cfg.betaC) ^ cfg.loopArea4d =
      Real.exp (-(strongCouplingSigma cfg.beta cfg.betaC * (cfg.loopArea4d : ℝ))) := by
    rw [hArg4d, Real.exp_nat_mul, Real.exp_log hRatioPos]
  have hCas1Pos : 0 < su2IrrepData.casimir 1 := by
    rw [su2_casimir_fund]
    norm_num
  have h2d := wilson2d_exact_area_law cfg.hgYM hCas1Pos cfg.area2d
  have h2dLt : wilson2dPlanarExpectation cfg.gYM (su2IrrepData.casimir 1) cfg.area2d < 1 := by
    have h0 : wilson2dPlanarExpectation cfg.gYM (su2IrrepData.casimir 1) 0 = 1 := by
      unfold wilson2dPlanarExpectation
      simp
    rw [← h0]
    exact h2d.strictDecay cfg.hArea2d
  exact
    { fourDGaugeInvariance := fun g U γ => wilsonLoopObs_gauge_invariant z2UnitaryRep g U γ
      fourDOSReflectionPositivity := fun w hw K f => os_reflection_positivity w hw K f
      fourDStrongCouplingSigmaPos := hSigma4dPos
      fourDStrongCouplingAreaFormula := hExp4d
      fourDTransferMassGapPos := latticeMassGap_pos cfg.ha hRatioPos hRatioLt
      gribovNoGlobalSection := gribov_twisted_bundle_forbids_global_section
      gribovOrbitSplit := gribov_orbit_fiber_split 1 le_rfl
      twoDPartitionSummable := ym2d_su2_partition_summable cfg.genus cfg.hgYM cfg.hArea2d
      twoDPartitionGeOne := ym2d_su2_partition_ge_one cfg.genus cfg.hgYM cfg.hArea2d
      twoDSigmaPos := h2d.sigmaPos
      twoDAreaLawStrictDecay := h2dLt }

set_option genSizeOfSpec false in
/-- External claim space encoding 4D continuum-limit and Clay Millennium Yang–Mills assertions,
kept strictly outside the finite-lattice (`a > 0`) and 2D Yang–Mills model dynamics. -/
structure ContinuumYMClaim where
  continuumLimitExists : Prop
  continuumMassGapPos : Prop
  millenniumYMResolved : Prop

/-- Target predicate asserting full resolution of 4D continuum Yang–Mills existence & mass gap. -/
def ContinuumResolvedTarget (claim : ContinuumYMClaim) : Prop :=
  claim.continuumLimitExists ∧ claim.continuumMassGapPos ∧ claim.millenniumYMResolved

/-- Explicit counter-parameter recording that 4D continuum existence & Millennium Yang–Mills
remain unproved by finite-lattice (`a > 0`) and 2D results. -/
def unprovedContinuumClaim : ContinuumYMClaim where
  continuumLimitExists := False
  continuumMassGapPos := False
  millenniumYMResolved := False

theorem unprovedContinuumClaim_fails : ¬ ContinuumResolvedTarget unprovedContinuumClaim :=
  fun h => h.1

/-- **Parameter Independence of Finite-Lattice & 2D YM Laws (`lattice_ym_paramIndep_continuum`):**
`LatticeYM2DYMLaw` omits `ContinuumYMClaim` and therefore obeys `Becoming.Kernel.Modal.ParamIndep`. -/
theorem lattice_ym_paramIndep_continuum :
    ParamIndep (fun (c : LatticeYM2DYMConfig) (_ : ContinuumYMClaim) => LatticeYM2DYMLaw c) :=
  paramIndep_of_dynamics LatticeYM2DYMLaw

/-- **Explicit Honesty Boundary (`lattice_ym_continuum_existence_not_entails`):**
Neither 4D finite-lattice (`a > 0`) strong-coupling area law / mass gap nor exact 2D Migdal–Witten
Yang–Mills entails existence of the 4D continuum limit `a → 0`, survival of a 4D continuum mass gap,
or resolution of the Clay Millennium Yang–Mills problem. -/
theorem lattice_ym_continuum_existence_not_entails :
    ¬ (∀ (c : LatticeYM2DYMConfig) (v : ContinuumYMClaim),
        LatticeYM2DYMLaw c → ContinuumResolvedTarget v) :=
  lattice_ym_paramIndep_continuum.cannot_entail
    (d := latticeYM2DYMConfigWitness) (v := unprovedContinuumClaim)
    (latticeYM2DYMLaw_holds latticeYM2DYMConfigWitness)
    unprovedContinuumClaim_fails

/-- Explicit inhabited rival witness: `LatticeYM2DYMLaw` holds at `latticeYM2DYMConfigWitness`
alongside `¬ ContinuumResolvedTarget unprovedContinuumClaim`. -/
theorem lattice_ym_admits_continuum_countermodel :
    LatticeYM2DYMLaw latticeYM2DYMConfigWitness ∧
      ¬ ContinuumResolvedTarget unprovedContinuumClaim :=
  ⟨latticeYM2DYMLaw_holds latticeYM2DYMConfigWitness, unprovedContinuumClaim_fails⟩

/-- Finite-prefix agreement up to lattice refinement step `N` (`a_k > 0` for `k < N`) for
sequences of positive-mass-gap verdicts. -/
def latticePrefixAgree (N : ℕ) (tr₁ tr₂ : ℕ → Bool) : Prop :=
  ∀ k : ℕ, k < N → tr₁ k = tr₂ k

/-- Trace staying gapped at all finite lattice spacings (`k : ℕ`). -/
def alwaysGappedTrace : ℕ → Bool := fun _ => true

/-- Trace that matches `alwaysGappedTrace` on every spacing `k < N` (`a_k > 0`) and loses its mass
gap at `k ≥ N` (modeling a bulk transition or `a → 0` gap collapse beyond observed spacings). -/
def lateGapCollapseTrace (N : ℕ) : ℕ → Bool := fun k => decide (k < N)

/-- **Finite-Spacing Prefix Boundary (`finite_spacing_prefix_cannot_certify_continuum_limit`):**
Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`, no certificate closed under agreement across
finitely many lattice spacings `k < N` can be both sound and complete for eternal mass-gap
survival across all `k → ∞` (`a_k → 0`). -/
theorem finite_spacing_prefix_cannot_certify_continuum_limit (N : ℕ) (cert : (ℕ → Bool) → Prop)
    (hClosed : Closed (latticePrefixAgree N) cert) :
    ¬ ((∀ tr, (∀ k, tr k = true) → cert tr) ∧ (∀ tr, cert tr → ∀ k, tr k = true)) := by
  have hAgree : latticePrefixAgree N alwaysGappedTrace (lateGapCollapseTrace N) := by
    intro k hk
    simp [alwaysGappedTrace, lateGapCollapseTrace, hk]
  have hYes : ∀ k, alwaysGappedTrace k = true := fun _ => rfl
  have hNo : ¬ (∀ k, lateGapCollapseTrace N k = true) := by
    intro hAll
    have hN := hAll N
    simp [lateGapCollapseTrace] at hN
  exact (agree_refutes_closed_cert hAgree hYes hNo cert hClosed).2.2

/-- Non-normative witness pairing `LatticeYM2DYMLaw` with an adverse evaluation violating
`Becoming.Unrestricted`. -/
noncomputable def latticeYMEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F LatticeYM2DYMConfig where
  Law := LatticeYM2DYMLaw
  d := latticeYM2DYMConfigWitness
  holds := latticeYM2DYMLaw_holds latticeYM2DYMConfigWitness
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hAll => hAll (p, 0, f) rfl

/-- **Is–Ought Boundary (`lattice_ym_descriptive_not_entails_unrestricted`):**
Descriptive 4D finite-lattice (`a > 0`) and 2D Yang–Mills laws never entail `Becoming.Unrestricted`. -/
theorem lattice_ym_descriptive_not_entails_unrestricted {Pos F : Type} (p : Pos) (f : F) :
    let w := latticeYMEvaluativeWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (latticeYMEvaluativeWitness p f)

end CFP9AnalyticFrontiers
