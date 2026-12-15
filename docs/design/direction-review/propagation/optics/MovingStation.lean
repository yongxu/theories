import DoubleFlash
import Flash

/-! Two ordinary flat-space trajectories. One receiver stays at
unit radius. The other coasts outward at coordinate speed one half.
Its changing radius and its clock are both used in the proof. -/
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

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

variable {s : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

def cruise (s : ℝ) := 2+s
def atRest (w : ℝ → ℝ) (s : ℝ) := |w s|
def aboard (w : ℝ → ℝ) (s : ℝ) := |w s|/(2+max s 0)

theorem away (i : s ∈ Ioo (0:ℝ) 1) : 0 < cruise s := by unfold cruise; linarith [i.1]

theorem smooth_rest (h : Continuous M) : Continuous (atRest M) := h.abs

theorem smooth_aboard (h : Continuous M) : Continuous (aboard M) :=
  h.abs.div (by fun_prop) (fun s => (add_pos_of_pos_of_nonneg zero_lt_two (le_max_right s 0)).ne')

theorem coast (ee : g.dot e e = 1) (s : ℝ) :
    ∃ v : W, 0 < v.1 ∧ g.tensor v v = 1 ∧
      HasDerivAt (position e cruise) (Real.sqrt 3 • v) s := by
  let w : W := ((1,e):W) + O
  have a : 0 < Real.sqrt 3 := by positivity
  have i : g.tensor w w = 3 := by norm_num [w,Metric.tensor_apply,ee]
  refine ⟨(Real.sqrt 3)⁻¹ • w,?_,?_,?_⟩
  · change 0 < (Real.sqrt 3)⁻¹ * (1+1)
    positivity
  · rw [map_smul g.tensor,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,i,
      ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by norm_num),inv_mul_cancel₀ (by norm_num)]
  rw [smul_inv_smul₀ a.ne']
  have z := hasDerivAt_id' s
  simpa only [one_smul,position,event,cruise,w] using
    (((z.const_add 2).smul_const ((1,e):W)).add (z.smul_const O))

variable [FiniteDimensional ℝ V]
variable (d : Plane g e p) (rank : Module.finrank ℝ (ℝ × V) = 4) (u : Differentiable ℝ M)
include d rank u

theorem actual {c : ℝ} (m : 0 < c)
    (a : ∀ s ∈ Ioo (0:ℝ) 1, 0 < R s)
    (z : ∀ s, ∃ v : W, 0 < v.1 ∧ g.tensor v v = 1 ∧ HasDerivAt (position e R) (c • v) s)
    (r : Continuous N) (h : ∀ s ∈ Ioo (0:ℝ) 1, N s = |M s| / R s) :
    Passage g (fun _ => 1) (train g e p M) e R (fun s => c*s) (totalTo N) := by
  refine ⟨a,by fun_prop,(total_cont r).continuousOn,fun s i => ?_⟩
  obtain ⟨v,b,j,k⟩ := z s
  have w := (train_open d (static g rank) u s (a s i)).1
  rw [← div_one c] at k
  refine ⟨c,v,m,b,j,k,?_,?_⟩
  · simpa using (hasDerivAt_id' s).const_mul c
  have f := front_rate (r := fun _ => 1) g (plane_unit d.pp) i a k
  unfold position
  rw [converted w m f,envelope d M s (a s i),div_one,← h _ i]
  exact total_deriv r s

theorem resting :
    Passage g (fun _ => 1) (train g e p M) e (fun _ => 1) (fun s => 1*s)
      (totalTo (atRest M)) := by
  refine actual d rank u zero_lt_one (fun _ _ => zero_lt_one) (fun s => ?_)
    (smooth_rest u.continuous) (by simp [atRest])
  refine ⟨O,zero_lt_one,by simp [Metric.tensor_apply],?_⟩
  simpa only using (((hasDerivAt_id' s).smul_const O).const_add ((1:ℝ) • ((1,e):W)))

theorem moving :
    Passage g (fun _ => 1) (train g e p M) e cruise (fun s => Real.sqrt 3*s)
      (totalTo (aboard M)) := by
  refine actual d rank u (by positivity) (fun _ i => away i) (coast d.pp)
    (smooth_aboard u.continuous) ?_
  intro s i
  rw [aboard,max_eq_left i.1.le,cruise]

end Cone
end
end Radar.Maxwell
