import MatchedTracks
import Retiming
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! An acceleration in the velocity direction can be absorbed by
a clock change. We give the actual second affinely parametrized
curve, using the local inverse of the new reading. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)
open Filter Topology

variable {p q C} {u : ℝ × V}

private theorem rescale {w : ℝ → ℝ} {y : ℝ → W} {s c : ℝ} {A : W}
    (t : HasDerivAt w c s) (j : w s ≠ 0)
    (a : HasDerivAt y ((c / w s) • y s - A) s) :
    HasDerivAt (fun v => (w v)⁻¹ • y v) (-((w s)⁻¹ • A)) s := by
  have eq : -(w s)⁻¹ • A =
      (w s)⁻¹ • ((c / w s) • y s - A) + (-c / w s ^ 2) • y s := by
    have b : -c / w s ^ 2 = -((w s)⁻¹ * (c / w s)) := by
      field_simp
    rw [smul_sub,smul_smul,b,neg_smul,neg_smul]
    abel
  rw [← neg_smul,eq]
  exact (t.inv j).smul a

theorem reparametrize (r : F.FreeFall p x u) (h : x ∈ F.region)
    {w b : ℝ → ℝ} (pos : 0 < w 0)
    (dw : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt w (b s) s)
    (change : ∀ᶠ s in 𝓝 (0:ℝ), C.difference p q (r.pos s) (r.vel s) (r.vel s) =
      (b s / w s) • C.imageVelocity r s) :
    C.SamePath p q x u := by
  obtain ⟨t,a,t0,a0,dt,left,da⟩ := retime pos dw
  have near : Tendsto a (𝓝 0) (𝓝 0) := by
    simpa only [a0] using da.self_of_nhds.continuousAt.tendsto
  let P := C.atPoint ∘ r.pos
  let v := fun s => (w s)⁻¹ • C.imageVelocity r s
  have eq : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt v
      (-((w s)⁻¹ • H.omega q (P s) (C.imageVelocity r s) (C.imageVelocity r s))) s := by
    filter_upwards [C.acceleration q r h,dw,change,
      dw.self_of_nhds.continuousAt.eventually (eventually_gt_nhds pos)] with s m d c j
    rw [c] at m
    exact rescale d j.ne' m
  have move : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (P ∘ a) (H.vec (P (a s)) (v (a s))) s := by
    filter_upwards [da,near.eventually (C.motion r h)] with s d m
    simp only [v,map_smul]
    exact m.scomp s d
  have fall : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt (v ∘ a)
      (-H.omega q (P (a s)) (v (a s)) (v (a s))) s := by
    filter_upwards [da,near.eventually eq] with s d m
    simpa only [v,map_smul,ContinuousLinearMap.smul_apply,smul_neg]
      using m.scomp s d
  let z : H.FreeFall q (C.atPoint x) (v 0) :=
    ⟨P ∘ a,v ∘ a,by simp [P,a0,r.start],by simp [a0],move,fall⟩
  refine ⟨r,v 0,z,t,w,b 0,t0,pos,dt,dw.self_of_nhds,?_⟩
  filter_upwards [left] with s hs
  change P s = P (a (t s))
  rw [hs]

end
end Radar.Overlap
