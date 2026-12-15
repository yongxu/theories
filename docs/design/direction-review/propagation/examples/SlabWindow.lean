import SlabCut

/-! One finite yes/no question on one neutral proper clock.
Each endpoint may move independently by 1/256 in these units.
The numbers below are rational bounds on phases, not samples
from a numerically integrated trajectory. -/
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

def Window (t w : ℝ) := |t - 7/32| ≤ 1/256 ∧ |w - 9/32| ≤ 1/256

theorem scheduled : Window (7/32) (9/32) := by norm_num [Window]

theorem limits (h : Window t w) :
    55/256 ≤ t ∧ t ≤ 57/256 ∧ 71/256 ≤ w ∧ w ≤ 73/256 := by
  obtain ⟨x,y⟩ := abs_le.mp h.1
  obtain ⟨z,j⟩ := abs_le.mp h.2
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

include d in
theorem running (h : Window t w) :
    0 ≤ t ∧ 0 ≤ w ∧ t ∈ duration s ∧ w ∈ duration s := by
  obtain ⟨i,j,k,m⟩ := limits h
  refine ⟨by linarith,by linarith,?_⟩
  rcases sq_eq_one_iff.mp d with rfl|rfl <;>
    norm_num [duration,elapsed] <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

variable [FiniteDimensional ℝ V]

theorem miss (P : (scene p (one_pow 2 : (1:ℝ)^2 = 1)).Probe 0 O 1)
    (Q : (scene p (one_pow 2 : (1:ℝ)^2 = 1)).Probe 0 O 0) (h : Window t w) :
    ¬viaProbe g P Q t w := by
  obtain ⟨j,k,l,m⟩ := running (one_pow 2 : (1:ℝ)^2 = 1) h
  obtain ⟨x,_,_,y⟩ := limits h
  apply excluded p _ (r := 3/8) (l := 29/100) (h := 1/2) j k l m
  all_goals norm_num [slab,square,elapsed]
  all_goals linarith

theorem hit (P : (scene p (by norm_num : (-1:ℝ)^2 = 1)).Probe 0 O 1)
    (Q : (scene p (by norm_num : (-1:ℝ)^2 = 1)).Probe 0 O 0) (h : Window t w)
    (i : t ∈ Q.domain) (j : w ∈ Q.domain) (k : 1/4 ∈ P.domain) :
    viaProbe g P Q t w := by
  obtain ⟨n,y,l,m⟩ := running (by norm_num : (-1:ℝ)^2 = 1) h
  obtain ⟨_,x,f,_⟩ := limits h
  have r : elapsed (-1) (204/1000) ∈ P.domain := by
    apply (isPreconnected_iff_ordConnected.mp P.connected).out P.now k
    norm_num [elapsed]
  apply possible p _ (r := 204/1000) (l := 187/1000) (h := 223/1000) i j n y l m r
  all_goals norm_num [slab,delay,square,elapsed]
  all_goals linarith

theorem verdict (h : Window t w) :
    viaProbe g (flight p d 1) (flight p d 0) t w ↔ s = -1 := by
  rcases sq_eq_one_iff.mp d with v|v
  · subst s
    exact iff_of_false (miss p _ _ h) (by norm_num)
  subst s
  obtain ⟨_,_,i,j⟩ := running (by norm_num : (-1:ℝ)^2 = 1) h
  exact iff_of_true (hit p _ _ h i j (show (1/4:ℝ) ∈ duration (-1) by norm_num [duration,elapsed])) rfl

end
end Radar.Radiation.Signal
