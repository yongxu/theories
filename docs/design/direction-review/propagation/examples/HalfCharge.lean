import SlabWindow

/-! Changing the reflector can reverse the verdict in one
and the same spacetime. A finite causal deadline alone cannot
separate unknown probe dynamics from a change of scale. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V]
include p
theorem half_out :
    (model g K (one_pow 2 : (1:ℝ)^2 = 1)).frame.Reaches g
      (point e a 1 0 (31/100)) (point e a 1 (1/2) (37/100)) := by
  apply (path_iff p _ (inside p 1 0 (by norm_num [slab]))
    (inside p 1 (1/2) (by norm_num [slab]))).mpr
  have eq : point e a 1 (1/2) (37/100) - point e a 1 0 (31/100) =
      (37/100-31/100:ℝ) • O +
      (shift 1 (1/2) (37/100)-shift 1 0 (31/100)) • K +
      ((1/2)*(37/100)^2/2:ℝ) • A := by unfold point;module
  rw [eq,form p]
  norm_num [shift,elapsed]

theorem half_back :
    (model g K (one_pow 2 : (1:ℝ)^2 = 1)).frame.Reaches g
      (point e a 1 (1/2) (37/100)) (point e a 1 0 (44/100)) := by
  apply (path_iff p _ (inside p 1 (1/2) (by norm_num [slab]))
    (inside p 1 0 (by norm_num [slab]))).mpr
  have eq : point e a 1 0 (44/100) - point e a 1 (1/2) (37/100) =
      (44/100-37/100:ℝ) • O +
      (shift 1 0 (44/100)-shift 1 (1/2) (37/100)) • K +
      (-((1/2)*(37/100)^2/2):ℝ) • A := by unfold point;module
  rw [eq,form p]
  norm_num [shift,elapsed]

theorem half_charge (h : Window t w) :
    viaProbe g (flight p (one_pow 2 : (1:ℝ)^2 = 1) (1/2))
      (flight p (one_pow 2 : (1:ℝ)^2 = 1) 0) t w := by
  let d : (1:ℝ)^2 = 1 := one_pow 2
  obtain ⟨a₀,b₀,j,k⟩ := running d h
  obtain ⟨_,l,u,_⟩ := limits h
  have e := earlier p d (Q := flight p d 0) (l := 31/100) a₀ j j
    (by norm_num [slab]) (by norm_num [elapsed];linarith)
  have f := later p d (Q := flight p d 0) (h := 44/100) b₀ k k
    (by norm_num [slab]) (by norm_num [elapsed];linarith)
  have i : elapsed 1 (37/100) ∈ duration 1 ∩ Ici 0 := by norm_num [duration,elapsed]
  exact ⟨j,k,_,⟨_,i,located p d (1/2) (37/100)⟩,
    e.join (half_out p),(half_back p).join f⟩

end
end Radar.Radiation.Signal
