import BeamMap

/-! In a new description the position changes affinely. The
rate and its phase derivative have weights one and two. Their
normalized state satisfies exactly the same equation. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

def lower (r : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (r⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod (r⁻¹^2 • (ContinuousLinearMap.snd ℝ ℝ ℝ))

theorem lower_apply (r : ℝ) (u : ℝ × ℝ) :
    lower r u = (r⁻¹*u.1,r⁻¹^2*u.2) := rfl

namespace BeamMap
variable {r : ℝ} (L : BeamMap g k l v w (r⁻¹^2))

def point (L : BeamMap g k l v w (r⁻¹^2)) (x y u : W) :=
  y + (r • L.L) (u-x)

theorem at_origin : L.point x y x = y := by simp [point]

theorem deriv (z : W) : HasFDerivAt (L.point x y) (r • L.L) z := by
  have d := (r • L.L).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
  unfold point
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using d.const_add y

theorem lower_flow (pos : 0 < r) (j : ℝ) (u : W) (m : ℝ × ℝ) :
    lower r (flow g k j ((r • L.L) u) m) = flow g k j u (lower r m) := by
  have n := pos.ne'
  apply Prod.ext <;> simp [flow,lower_apply,L.phase] <;> field_simp

theorem carried {S : Set (ℝ × V)} {f : (ℝ × V) → ℝ × ℝ}
    (pos : 0 < r) (m : Evolves H.region (flow g k j) f)
    (maps : MapsTo (L.point x y) S H.region) :
    Evolves S (flow g k j) (lower r ∘ f ∘ L.point x y) := by
  intro z h
  have t := m _ (maps h)
  have d := (lower r).hasFDerivAt.comp z (t.1.hasFDerivAt.comp z (L.deriv z))
  refine ⟨d.differentiableAt,fun u => ?_⟩
  rw [d.fderiv]
  simp only [ContinuousLinearMap.comp_apply,t.2,Function.comp_apply,L.lower_flow pos]

end BeamMap

theorem paired_state (h : x ∈ A.region) (i : y ∈ H.region)
    (same : mark A e a b x = mark H e a b y) :
    state A (A.grad e a b) x =
      lower (multiplier A H x y) (state H (H.grad e a b) y) := by
  have f := (A.positive _ h).ne'
  have d := (H.positive _ i).ne'
  rw [mark,mark] at same
  rw [state,state,lower_apply,Prod.mk.injEq,multiplier]
  constructor
  · field_simp
  field_simp at same ⊢
  linarith

end
end Radar.Radiation
