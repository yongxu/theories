import TwinRecords

/-! Every small lab has a fixed positive deadline that
can be passed before the device separates the two signs.
The two traces use the same boost, start and last deadline. -/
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

variable [FiniteDimensional ℝ V] {c : ℝ} (hc : 1 < c) {x y : ℝ × V}
local notation "send" => (signalOrder g e d)
local notation "Pth" => (flight p d 1)
local notation "Qth" => (flight p d 0)
local notation "Lab" => (marked p d 0)
local notation "Red" => (marked p d 1)
local notation "Blue" => (guide e c s '' Ioo 0 1)

namespace Memory
open Counting
variable {N L b₀ T : ℕ} {k : ℕ → ℕ} {Z : Type*}
local notation "Rise" => (one_pow 2 : (1:ℝ)^2 = 1)
local notation "Fall" => (by norm_num : (-1:ℝ)^2 = 1)

theorem choose_base {δ : ℝ} (i : 0 < δ) (h : 1 < c) (T L : ℕ) :
    ∃ b₀ : ℕ, T+L ≤ b₀ ∧ (b₀:ℝ)⁻¹ < δ ∧
      Window p Rise c (b₀:ℝ)⁻¹ ∧ Window p Fall c (b₀:ℝ)⁻¹ := by
  obtain ⟨u,j,w⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((light_window p Rise h).and (light_window p Fall h))
  have k := lt_min i j
  obtain ⟨n,o⟩ := exists_nat_gt (max (min δ u)⁻¹ ((T+L:ℕ):ℝ))
  obtain ⟨a,b⟩ := max_lt_iff.mp o
  have e := (inv_pos.mpr k).trans a
  have v := (inv_lt_comm₀ e k).mpr a
  have l : T+L < n := by exact_mod_cast b
  exact ⟨n,l.le,(lt_min_iff.mp v).1,w ⟨inv_pos.mpr e,(lt_min_iff.mp v).2⟩⟩

theorem ambiguity [Finite Z] (a : Device Z) :
    ∃ c > (1:ℝ), ∀ δ : ℝ, 0 < δ →
      ∃ w₀ ∈ Ioo 0 δ, ∀ ε : ℝ, 0 < ε →
      ∃ t ∈ Ioo 0 ε, ∃ w ∈ Ioo w₀ δ, Joined p c a t w := by
  obtain ⟨T,L,l,h⟩ := periodic a.red
  have u := scale l
  have m := Real.sq_sqrt (Real.exp_pos (L:ℝ)).le
  have o : 1 < Real.sqrt (Real.exp (L:ℝ)) := by nlinarith [Real.sqrt_nonneg (Real.exp (L:ℝ))]
  refine ⟨_,o,fun δ i => ?_⟩
  obtain ⟨b₀,g,v,r,f⟩ := choose_base p i o T L
  have b : 0 < (b₀:ℝ) := by exact_mod_cast (show 0 < b₀ by omega)
  refine ⟨((b₀:ℝ)+1)⁻¹,⟨by positivity,lt_trans ?_ v⟩,fun ε k => ?_⟩
  · exact inv_lt_inv₀ (by positivity) b |>.mpr (by linarith)
  obtain ⟨t,y,w,j,n⟩ := fixed_terminal p a h r f l m g k
  exact ⟨t,y,w,⟨j.1,j.2.trans_lt v⟩,n⟩

end Memory
end
end Radar.Radiation.Signal
