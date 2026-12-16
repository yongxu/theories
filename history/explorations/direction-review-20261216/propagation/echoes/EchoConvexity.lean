import MixSignal

/-! Three echoes on one clock. If both clocks are inertial in a
flat coordinate patch, the graph of reception versus emission lies
below its chords. Nothing about the remote clock is read. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {A : Ruler (ℝ × V)} {C R : Clock A.flat.frame p}
  {s u w j k l : ℝ} (free : C.Free) (turn : R.Free)
  (pulse₁ : Echo C R s j) (pulse₂ : Echo C R u k) (pulse₃ : Echo C R w l) (jk : j < k) (kl : k < l)

include free turn pulse₁ pulse₂ pulse₃ jk kl

theorem Echo.weights :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α+β = 1 ∧ α*s+β*w ≤ u ∧ k ≤ α*j+β*l := by
  obtain ⟨start,r,ar,back⟩ := pulse₁
  obtain ⟨i,t,br,middle⟩ := pulse₂
  obtain ⟨stop,v,cr,last⟩ := pulse₃
  have m := back.ordered middle ar.1 br.1 jk
  have n := middle.ordered last br.1 cr.1 kl
  obtain ⟨α,β,x,y,z,eq⟩ := between_weights m n
  obtain ⟨r₀,_,outward⟩ := mix_signal x y z free turn start stop ar cr
  obtain ⟨_,r₁,inward⟩ := mix_signal x y z turn free ar.1 cr.1 back last
  rw [eq] at outward inward
  exact ⟨α,β,x,y,z,br.latest i ar.1 m r₀ outward,middle.earliest r₁ inward⟩

theorem Echo.convex (sw : s < w) :
    (w-s)*(k-j) ≤ (u-s)*(l-j) := by
  obtain ⟨α,β,_,_,z,x,y⟩ := Echo.weights free turn pulse₁ pulse₂ pulse₃ jk kl
  rw [show α = 1-β by linarith] at x y
  have m := mul_le_mul_of_nonneg_right x (sub_nonneg.mpr (jk.trans kl).le)
  have n := mul_le_mul_of_nonneg_right y (sub_nonneg.mpr sw.le)
  linarith only [m,n]

theorem Echo.no_peak : k-u ≤ max (j-s) (l-w) := by
  obtain ⟨α,β,h,i,z,x,y⟩ := Echo.weights free turn pulse₁ pulse₂ pulse₃ jk kl
  have m := mul_le_mul_of_nonneg_left (le_max_left (j-s) (l-w)) h
  have n := mul_le_mul_of_nonneg_left (le_max_right (j-s) (l-w)) i
  have t := congrArg (fun r => r * max (j-s) (l-w)) z
  dsimp at t
  linarith only [m,n,t,x,y]

end
end Radar.Gradiometer
