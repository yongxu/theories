import SheetNoDarkAssumption
import LocalBalance

/-! The projected test determines the entire dark set and makes
one unit-observer comparison decisive. A shared nonzero
cosmological constant can itself fix the scale. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} {S m}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {q : (ℝ × V) → ℝ} {j Λ κ : ℝ} {r s t : V} (h : g.Basis3 r s t)
  {H : LocalFrame Z (ℝ × V)} {C : Overlap (S.frame m) H}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}


variable {T : Field Z V} {w : (ℝ × V) → ℝ} {L : ℝ}
  (p : g.Basis3 e a b) (cones : C.SameCones g)
  (law : (H.patch h).Einstein r s t (H.ricci h) T κ L)
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
include cones law align

namespace Solution
variable (d : S.Solution m q j Λ)
include d p

theorem shared_constant (i : x ∈ S.zone) (lit : q x ≠ 0) (l : L = Λ) (nz : Λ ≠ 0) :
    C.Calibrated g := by
  obtain ⟨a,_,m,t⟩ := d.constrained (p := p) (h := h) cones law align i lit
  rw [l] at m
  have c : a = 1 := mul_right_cancel₀ nz (by rwa [one_mul])
  exact ⟨cones,fun y z => (t y z).1.trans c⟩

variable (K : Horizon.Constants)
  (smooth : (H.patch h).Smooth T)
  (sym : ∀ y ∈ H.region, ∀ u v, T y u v = T y v u)
  (gaps : H.Chosen h T K)
  (spot : ∀ y ∈ S.zone, q y = 0 → w y ≠ 0 →
    ∃ z : (ℝ × V), Future z ∧ g.tensor z z = 1 ∧ (H.patch h).div r s t T (C.atPoint y) z = 0)
include smooth sym gaps spot
omit law in
theorem dark_iff (i : x ∈ S.zone) (lit : q x ≠ 0) (y) (u : y ∈ S.zone) :
    w y = 0 ↔ q y = 0 := by
  obtain ⟨_,_,z⟩ := d.projected (p := p) (h := h) cones align K smooth sym gaps spot i lit
  have t := (z y u).2.1
  have e := (mul_pos zero_lt_two d.positive).ne'
  rw [← mul_eq_zero_iff_left K.positive.ne',t,mul_eq_zero_iff_left e,sq_eq_zero_iff]

omit law in
theorem one_conserved (i : x ∈ S.zone) (lit : q x ≠ 0)
    (v z : W) (future : Future v) (unit : g.tensor v v = 1) (unit' : g.tensor z z = 1)
    (line : ∃ c : ℝ, 0 < c ∧ z = c • C.matrix x v) :
    Future z ∧ 0 < S.matter q x v v ∧
    (C.Calibrated g ↔ K.coupling * T (C.atPoint x) z z = 2*j * S.matter q x v v) := by
  obtain ⟨c,r,w⟩ := d.projected (p := p) (h := h) cones align K smooth sym gaps spot i lit
  obtain ⟨f,_,a⟩ := d.one_energy (p := p) (κ := K.coupling) cones align
    ⟨c,r,fun y j => ⟨(w y j).1,(w y j).2.1⟩⟩ i lit v future unit
  rw [cones.only_unit p i unit unit' line]
  exact ⟨f,a⟩

end Solution
end Sheet
end
end Radar.Optics
