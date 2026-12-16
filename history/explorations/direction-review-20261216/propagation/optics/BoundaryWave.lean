import PencilLaunch

/-! Equality at one half really occurs in a source-free field on
an open region with four spatial dimensions. The differential
of the light direction sees only a single bending direction. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

open Metric
variable {l : ℝ × V} {e u : V}

theorem Pencil.nearby (p : Pencil g k l a) (v : g.tensor k O = 1)
    (w : g.tensor a O = 0) (q : g.tensor l O = 1/2) (rank : Module.finrank ℝ (W) = 5) :
    ∀ᶠ x in 𝓝 (0 : W), Lit g (depth g l) (fan g k l a) x (aim g k l a x) := by
  have c : Continuous (depth g l) :=
    continuous_const.add (g.tensor l).toContinuousLinearMap.continuous
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds
    (show 0 < depth g l 0 by simp [depth]))] with y h
  have f := p.field h rank
  have i := p.pure v w y q
  exact ⟨f,i.1,i.2.1,(actual_flux f.1 f.2.1 i.1 i.2.1).mpr i⟩

def opposite (e : V) : W := ((1:ℝ)/2,(-1/2:ℝ) • e)

omit [FiniteDimensional ℝ V] in
theorem parallel_axes (ee : g.dot e e = 1) (eu : g.dot e u = 0) (uu : g.dot u u = 1) :
    Pencil g (1,e) (opposite e) (0,u) := by
  refine ⟨beam_axes ee eu uu,?_,?_,?_⟩ <;>
    simp [opposite,Metric.tensor_apply,ee,g.sym u e,eu] <;> ring

omit [FiniteDimensional ℝ V] in
theorem two_speeds (ee : g.dot e e = 1) (u v : V) :
    g.dot v (expansion g (opposite e) (1,e) (bend g (0,u)) v) =
      (g.dot u v)^2 + g.dot v v := by
  simp [expansion_apply,opposite,Metric.tensor_apply,ee,bend,g.sym v u]
  ring

def AtBoundary (g : Metric V) (e u : V) :=
  ∃ (r : (ℝ × V) → ℝ) (b : W) (F : (ℝ × V) → (Op)) (K : (ℝ × V) → ℝ × V) (L : (Op)),
    (∀ᶠ y in 𝓝 (0 : W), Lit g r F y (K y)) ∧ F 0 ≠ 0 ∧
    Gradient g r 0 b ∧ (∀ v, HasDerivAt (fun t : ℝ => K (0+t • v)) (L v) 0) ∧
    K 0 = (1,e) ∧ raised r F 0 O = (0,u) ∧
    g.dot u (expansion g b (K 0) L u) = 2 ∧
    ∀ v, g.dot u v = 0 → g.dot v v = 1 → g.dot v (expansion g b (K 0) L v) = 1

theorem boundary (ee : g.dot e e = 1) (eu : g.dot e u = 0)
    (uu : g.dot u u = 1) (rank : Module.finrank ℝ (W) = 5) : AtBoundary g e u := by
  let l := opposite e
  have p := parallel_axes ee eu uu
  have q := paired g e
  have w : g.tensor (0,u) O = 0 := by simp [Metric.tensor_apply]
  have i : g.tensor l O = 1/2 := by simp [l,opposite,Metric.tensor_apply]
  have m : depth g l 0 = 1 := by simp [depth]
  have a : aim g (1,e) l (0,u) 0 = (1,e) := by
    simp [aim,(origin_sheet g (1,e) l (0,u)).1,q]
  refine ⟨depth g l,l,fan g (1,e) l (0,u),aim g (1,e) l (0,u),bend g (0,u),
    p.nearby q w i rank,p.present q w,?_,aim_rate q w l,a,?_,?_,?_⟩
  · simpa [m] using depth_gradient (show 0 < depth g l 0 by rw [m]; norm_num)
  · rw [raised,m,one_pow,inv_one,one_smul,Pencil.start q w]
  · unfold l
    rw [a,two_speeds ee,uu]; norm_num
  · intro v h j
    unfold l
    rw [a,two_speeds ee,h,j]; norm_num

end
end Radar.Maxwell
