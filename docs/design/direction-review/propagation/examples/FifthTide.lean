import FourTides

/-! Each of four readings can agree exactly with the calibrated
opposite explanation. The fifth is then fixed for every positively
rescaled flat metric. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Control
variable {n a b z : ℝ × V}

variable {e i j : V} (p : g.Basis3 e i j)

def fitsFour (A : Ruler (ℝ × V)) (x v n a b : W) (r : Sheet.Sample) :=
  let R := A.frame.riem p x
  tide R g v a = r.main ∧ tide R g (Sheet.boost v n) a = r.ahead ∧
  tide R g (Sheet.boost v b) a = r.aside ∧ tide R g v n = r.axial

theorem imitate (t : Frame g v n a b) (r : Sheet.Sample) :
    ∃ A : Ruler (ℝ × V), (0 : W) ∈ A.region ∧ A.rate 0 = 1 ∧
      fderiv ℝ A.rate 0 = 0 ∧ fitsFour p A 0 v n a b r := by
  haveI := p.finite
  let D := shape g v n b r
  let A := model g D
  have h : (0 : W) ∈ A.region := mem_univ 0
  have d : A.Gradient g (normal g D) := normal_gradient (symmetric_shape g v n b r)
  obtain ⟨r₀,u⟩ := at_zero g D
  have k (y : W) : A.frame.D y (normal g D) 0 = D y := normal_rate g D y
  obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := diagonal r t
  refine ⟨A,h,r₀,?_,?_⟩
  · apply ContinuousLinearMap.ext
    intro y
    rw [d.2 _ h,u,map_zero,LinearMap.zero_apply,ContinuousLinearMap.zero_apply]
  dsimp only [fitsFour]
  simp only [arm p d h t.main,arm p d h t.axial,arm p d h t.ahead,arm p d h t.aside,
    k,u,map_zero,D,d₁,d₂,d₃,d₄,d₅,sub_zero,sub_sub_cancel,and_self]

theorem fifth (t : Frame g v n a b) (r : Sheet.Sample) {A : Ruler (ℝ × V)}
    (h : x ∈ A.region) (f : fitsFour p A x v n a b r) :
    tide (A.frame.riem p x) g (Sheet.boost v b) n = r.aside + r.axial - r.main := by
  have q := flat_test p A h t.main t.axial t.aside t.control
  rw [compare,f.1,f.2.2.1,f.2.2.2] at q
  linarith

theorem true_fifth {S : Sheet g} [FiniteDimensional ℝ V] (s : S.Rider v)
    (d : S.Second b) (m : Potential) (M : Mass) (Λ : ℝ) (q : W → ℝ)
    (h : x ∈ S.zone)
    (e : ∀ u r : ℝ, 0 < r → m.value (u,r) = (M.make Λ).value (u,r)) :
    let r := S.read m q x v b
    S.tide m x (Sheet.boost v b) (S.turn v) - (r.aside + r.axial - r.main) =
      27/8 * M.value (S.α x) / S.β x^3 := by
  rw [← expands s d m M Λ h e]
  dsimp only [compare,tide,Sheet.tide,Sheet.read]
  ring

end Control
end
end Radar.Optics
