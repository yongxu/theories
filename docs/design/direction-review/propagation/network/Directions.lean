import Faces
import OneProbe

/-! The conclusion uses the round-trip measurement only. Two
independent spatial directions are enough, with no synchronization
even at infinity. -/
namespace Relay
noncomputable section
open Set Radar
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (a : G →+ V) (g : Radar.Metric V)

theorem detected (full : Submodule.span ℝ (range a) = ⊤) (f : V →ₗ[ℝ] ℝ)
    (v : V) (h : f v ≠ 0) : ∃ z, f (a z) ≠ 0 := by
  by_contra! p
  have hv : v ∈ Submodule.span ℝ (range a) := by rw [full]; trivial
  have sub : Submodule.span ℝ (range a) ≤ LinearMap.ker f :=
    Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact p x)
  exact h (sub hv)

include g in
theorem strict_chord (X Y : V →ₗ[ℝ] ℝ) {z w : V}
    (diff : X z * Y w - Y z * X w ≠ 0) : ‖z+w‖ < ‖z‖ + ‖w‖ := by
  apply lt_of_le_of_ne (norm_add_le _ _)
  intro eq
  have nz : z ≠ 0 := by intro q; simp [q] at diff
  have dot : g.dot z w = ‖z‖*‖w‖ := by
    have t := g.polar z w
    rw [eq] at t
    linarith
  have vanish : g.dot (‖w‖ • z - ‖z‖ • w) (‖w‖ • z - ‖z‖ • w) = 0 := by
    simp only [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,g.sym w z,g.square,dot]
    ring
  rw [g.square,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at vanish
  have x := congrArg X vanish
  have y := congrArg Y vanish
  simp only [map_smul,smul_eq_mul] at x y
  apply diff
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr nz)
  linarith [congrArg (fun t => Y z * t) x,congrArg (fun t => X z * t) y]

theorem infinitely_many (full : Submodule.span ℝ (range a) = ⊤)
    {u v : V} (uu : g.dot u u = 1) (vv : g.dot v v = 1) (uv : g.dot u v = 0) :
    ∃ f : ℕ → G, ∀ i j, i ≠ j → ‖a (f i+f j)‖ < ‖a (f i)‖ + ‖a (f j)‖ := by
  let X := g.dot u
  let Y := g.dot v
  obtain ⟨x,n⟩ := detected a full X u (by simp [X,uu])
  let test := X (a x) • Y - Y (a x) • X
  have nz : test v ≠ 0 := by
    change X (a x)*Y v - Y (a x)*X v ≠ 0
    simpa only [show X v = 0 from uv,show Y v = 1 from vv,mul_one,mul_zero,sub_zero] using n
  obtain ⟨y,d⟩ := detected a full test v nz
  refine ⟨fun i => x+i • y,fun i j ne => ?_⟩
  rw [map_add]
  apply strict_chord g X Y
  have t : (j:ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne.symm)
  have r := mul_ne_zero t d
  intro eq
  apply r
  simp only [test,map_add,map_nsmul,nsmul_eq_mul,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul] at eq ⊢
  linarith

namespace Medium
variable (M : Medium L P) (E : Finset (Service G T))

theorem slower (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = M.clock.gauge.radar.time x)
    {x y : V} (xx : g.dot x x = 1) (yy : g.dot y y = 1) (xy : g.dot x y = 0) :
    ∃ z : G, ∃ ε : ℝ, 0 < ε ∧ ∀ n k : ℕ, 0 < n →
      M.Chain E (n • z) M.ref k → n*(M.clock.rate z+ε) < k := by
  by_contra! bad
  obtain ⟨f,strict⟩ := infinitely_many a g full xx yy xy
  simp only [size] at strict
  exact M.no_strict_family E f strict bad

end Medium
end
end Relay
