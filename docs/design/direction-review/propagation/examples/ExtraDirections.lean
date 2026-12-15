import RoundCap
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Worlds

/-! Two extra spacelike directions in a genuine Lorentz metric
of the same type as the existing propagation experiments. Split
is an isometry for the Lorentz form, not for a chart norm. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)

structure Split (g : Metric V) (h : Metric Z) where
  read : (ℝ × Z) ≃L[ℝ] ((ℝ × V) × Plane)
  time : ∀ v, (read v).1.1 = v.1
  metric : ∀ u v, h.tensor u v =
    g.tensor (read u).1 (read v).1 - dot (read u).2 (read v).2

namespace Split
variable (P : Split g h)

def base (u : L) : W := (P.read u).1
def side (u : L) : Plane := (P.read u).2
def both (u : W) (s : Plane) := P.read.symm (u,s)
def keep (u : W) := P.both u 0

theorem units (u v : L) : h.tensor u v =
    g.tensor (P.base u) (P.base v) - dot (P.side u) (P.side v) := P.metric u v

@[simp] theorem base_both (u : W) (s : Plane) : P.base (P.both u s) = u := by
  simp [base,both]

@[simp] theorem side_both (u : W) (s : Plane) : P.side (P.both u s) = s := by
  simp [side,both]

@[simp] theorem both_parts (u : L) : P.both (P.base u) (P.side u) = u := by
  simp [base,side,both]

theorem visible (u v : W) : h.tensor (P.keep u) (P.keep v) = g.tensor u v := by
  simp [P.units,keep,dot]

include P in
theorem size [FiniteDimensional ℝ V] :
    Module.finrank ℝ (L) = Module.finrank ℝ (W) + 2 := by
  rw [P.read.toLinearEquiv.finrank_eq,Module.finrank_prod]
  simp [Plane,Module.finrank_prod]

def block (A : Op) (B : Plane →ₗ[ℝ] Plane) : OpL :=
  P.read.symm.toLinearEquiv.conj (A.prodMap B)

theorem block_apply (A : Op) (B : Plane →ₗ[ℝ] Plane) (u : L) :
    P.block A B u = P.both (A (P.base u)) (B (P.side u)) := rfl

theorem trace_block [FiniteDimensional ℝ V] (A : Op) (B : Plane →ₗ[ℝ] Plane) :
    trace ℝ (L) (P.block A B) = trace ℝ (W) A + trace ℝ Plane B := by
  rw [block,trace_conj',trace_prodMap']

theorem square_block (A : Op) (B : Plane →ₗ[ℝ] Plane) :
    (P.block A B).comp (P.block A B) = P.block (A.comp A) (B.comp B) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.comp_apply,P.block_apply,P.base_both,P.side_both]

end Split

open Relay.Lattice

abbrev Enlarged (R : Type*) := WithLp 2 (R × WithLp 2 Plane)

section
variable (R : Type*) [NormedAddCommGroup R] [InnerProductSpace ℝ R]

def spaceMetric : Metric R where
  dot := innerₗ R
  sym x y := real_inner_comm y x
  square := real_inner_self_eq_norm_sq

def undo : Enlarged R ≃ₗ[ℝ] (R × Plane) :=
  (WithLp.linearEquiv 2 ℝ (R × WithLp 2 Plane)).trans
    ((LinearEquiv.refl ℝ R).prodCongr (WithLp.linearEquiv 2 ℝ Plane))

variable [FiniteDimensional ℝ R]

def unpair : (ℝ × Enlarged R) ≃L[ℝ] ((ℝ × R) × Plane) :=
  (((LinearEquiv.refl ℝ ℝ).prodCongr (undo R)).trans
    (LinearEquiv.prodAssoc ℝ ℝ R Plane).symm).toContinuousLinearEquiv

def extraPair : Split (spaceMetric R) (spaceMetric (Enlarged R)) where
  read := unpair R
  time _ := rfl
  metric u v := by
    let a := WithLp.ofLp u.2
    let b := WithLp.ofLp v.2
    let c := WithLp.ofLp a.2
    let d := WithLp.ofLp b.2
    change u.1*v.1 - (inner ℝ a.1 b.1 + (inner ℝ c.1 d.1 + inner ℝ c.2 d.2)) =
      (u.1*v.1 - inner ℝ a.1 b.1) - dot c d
    simp only [RCLike.inner_apply,conj_trivial,dot]
    ring

end

abbrev Space5 := Enlarged (E 3)
abbrev five := spaceMetric Space5
abbrev six : Split (euclidean 3) five := extraPair (E 3)

theorem six_axes : Module.finrank ℝ (ℝ × Space5) = 6 := by
  rw [six.size]
  simp [E,Module.finrank_prod]

end
end Radar.Optics.Extra
