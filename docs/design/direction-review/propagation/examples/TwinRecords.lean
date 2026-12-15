import EndlessBlocks

/-! One boost for the device, then fixed. Two untied
physical traces with common launch and last reception times
drive the passive receiver to the same state. -/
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

def History (c t w : ℝ) (N : ℕ) (k : ℕ → ℕ) :=
  t ∈ openRun s ∧ w ∈ openRun s ∧
    Trace send (Direct p d) Lab Red (guide e c s '' Ioo 0 1)
      ((Qth).path t) ((Qth).path w) N k

def Joined (c : ℝ) (a : Device Z) (t w : ℝ) :=
  ∃ (N : ℕ) (k l : ℕ → ℕ),
    History p Rise c t w N k ∧ History p Fall c t w N l ∧
    readThrough a k N = readThrough a l N

variable {p d} in
theorem Window.actual (u : Window p d c (b₀:ℝ)⁻¹)
    (v : 0 < b₀) (n : 0 < N) (l : 32 ≤ L) (m : c^2 = Real.exp L)
    (h : Prescribed s (Real.exp L) b₀ N L k) :
    let M := Real.exp L
    let t := start M b₀ N
    History p d c t (BlueTimes M t N) N k := by
  have i := launch_bound (scale l) v N (Nat.zero_le N)
  rw [pow_zero,one_mul] at i
  have j := launch_bound (scale l) v N le_rfl
  exact ⟨(u.2.2 _ i).1,(u.2.2 _ j).1,u.grid_history v n l m h⟩

theorem fixed_terminal (a : Device Z) (h : PeriodicAfter a.red T L)
    (r : Window p Rise c (b₀:ℝ)⁻¹) (f : Window p Fall c (b₀:ℝ)⁻¹)
    (l : 32 ≤ L) (m : c^2 = Real.exp L) (k : T+L ≤ b₀) (i : 0 < z) :
    ∃ t ∈ Ioo 0 z, ∃ w ∈ Ioc ((b₀:ℝ)+1)⁻¹ (b₀:ℝ)⁻¹, Joined p c a t w := by
  have g := scale l
  have v : 0 < b₀ := by omega
  obtain ⟨N,n,j,u⟩ := first_until g v i
  obtain ⟨o,x,y⟩ := two_lists (N := N) g k
  exact ⟨_,⟨j,u⟩,_,⟨last_above g b₀ n,(launch_bound g v N le_rfl).2⟩,
    N,_,_,r.actual v n l m x,f.actual v n l m y,blind a h _ o⟩

end Memory
end
end Radar.Radiation.Signal
