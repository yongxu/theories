import LightWindow

/-! Turn the scalar prescription into one physical
finite trace. Its length can be arbitrarily large for one and
the same window and boost. -/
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
variable {N b₀ L : ℕ} {k : ℕ → ℕ} {p d}

theorem Window.run (w : Window p d c z) (m : 1 < c^2)
    (a : 0 < t) (n : 0 < N) (b : BlueTimes (c^2) t N ≤ z)
    (v : ListFits (arrival p d) (c^2) t N k) :
    Trace send (Direct p d) Lab Red Blue ((Qth).path t) ((Qth).path (BlueTimes (c^2) t N)) N k := by
  have i := (w.2.2 t ⟨a,(le_mul_of_one_le_left a.le (one_le_pow₀ m.le)).trans b⟩).1
  have r : ReadyRed p d (BlueTimes (c^2) t N) :=
    fun _ g => w.2.1 _ ⟨g.1,g.2.trans b⟩
  have g := charged_train p d i r (w.1.2.1.shrink b) (v N ⟨n,le_rfl⟩).1
  refine ⟨n,_,_,g,w.neutral m a b,rfl,fun j l => ?_⟩
  have y := blue_inside m a b l.2
  have o := (w.2.2 _ y).1
  obtain ⟨h,q⟩ := v j l
  obtain ⟨u,f⟩ := w.charged y.2 h
  exact ⟨⟨(linearly p d u o).mpr q.le,fun k => q.not_ge ((linearly p d o u).mp k)⟩,
    ⟨(linearly p d o f).mpr h.after.le,fun k => h.after.not_ge ((linearly p d f o).mp k)⟩⟩

theorem Window.grid_history (w : Window p d c (b₀:ℝ)⁻¹)
    (a : 0 < b₀) (n : 0 < N) (l : 32 ≤ L) (m : c^2 = Real.exp L)
    (h : Prescribed s (Real.exp L) b₀ N L k) :
    let M := Real.exp L
    let t := start M b₀ N
    Trace send (Direct p d) Lab Red Blue ((Qth).path t) ((Qth).path (BlueTimes M t N)) N k := by
  have u := scale l
  have i : 1 < c^2 := by rw [m]; linarith
  have j := fitted d a l w.1 h
  have b := (launch_bound u a N le_rfl).2
  have v := w.run i (start_pos (Real.exp L) b₀ N) n (k := k)
  rw [m] at v
  exact v b j

end Memory
end
end Radar.Radiation.Signal
