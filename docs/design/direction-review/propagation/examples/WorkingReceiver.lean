import LocalAnswer
import CountRun

/-! Run the recorder to its first answer at a real reception.
The initial speed, the sign, the launch and all the times belong
to the proof. The same machine is used for all of them. -/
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

include hc

theorem actual (j : ℕ) (i : 0 < j) (l : 0 < z) :
    ∀ᶠ t in 𝓝[>] 0, ∃ w ∈ Ioo 0 z, w ∈ openRun s ∧ ∃ k tie,
      Seen send (Direct p d) Lab Red Blue ((Qth).path t) ((Qth).path w) j k tie := by
  have u := Expansion.forward (pow_pos (pow_pos (one_pos.trans hc) 2) j)
  have o : ∀ᶠ v : ℝ in 𝓝[>] 0, v < z := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)
  filter_upwards [paired_history p d hc j,u.eventually o] with t a w
  obtain ⟨m,_,b,f,t,k,r,_⟩ := a
  obtain ⟨a,v⟩ := truncate (R := send) (fun {_ _ _} g h => g.join h) b f t k
  exact ⟨_,⟨r.2,w⟩,r,heard (R := send) (fun {_ _ _} g h => g.join h) i a f v⟩

theorem delivers : Responds p d c recorder (decide (s = 1)) := by
  intro z i
  obtain ⟨N,g⟩ := survey p d hc
  have h := (eventually_all_finite (Set.finite_Icc 1 N)).mpr
    (fun j l => actual p d hc (3*j) (Nat.mul_pos (by decide) l.1) i)
  filter_upwards [g,h] with t a o
  obtain ⟨j,l,m,n,f⟩ := a.ends
  have v := (a.answer (R := send) (fun {_ _ _} x y => x.join y)).2 _ _ _ _ f
  refine ⟨3*j,Nat.mul_pos (by decide) f.1.1,o _ ⟨f.1.1,a.before f⟩,?_⟩
  intro y r k tie b
  exact b.prefix (R := send) (fun {_ _ _} u w => u.join w) f v

theorem works : Responds p Rise c recorder true ∧ Responds p Fall c recorder false := by
  constructor
  · simpa using delivers p Rise hc
  simpa [show (-1:ℝ) ≠ 1 by norm_num] using delivers p Fall hc

end Memory
end
end Radar.Radiation.Signal
