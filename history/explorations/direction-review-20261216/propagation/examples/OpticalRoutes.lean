import BlueArrival
import FourthRead
import PulseCross

/-! Assemble direct, immediate reflections. Inserting a
delay or passing through more than one intermediary between
prescribed reflections cannot turn a loss into a win. -/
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

def ReturnAt (L : List (Set W)) (t w : ℝ) :=
  w ∈ openRun s ∧ ∀ {J : List (Set W)} {x},
    First send (Direct p d) Lab J ((Qth).path w) x →
      First send (Direct p d) Lab (L++J) ((Qth).path t) x

variable {p d} {L U : List (Set (ℝ × V))}

theorem ReturnAt.next (a : ReturnAt p d L t r) (b : ReturnAt p d U r w) :
    ReturnAt p d (L++U) t w := by
  refine ⟨b.1,fun {_ _} h => ?_⟩
  rw [List.append_assoc]
  exact a.2 (b.2 h)

theorem ReturnAt.first (a : ReturnAt p d L t w) :
    First send (Direct p d) Lab L ((Qth).path t) ((Qth).path w) := by
  simpa only [List.append_nil] using a.2 (still p d a.1)

theorem ReturnAt.beats (a : ReturnAt p d L t r) (b : ReturnAt p d U z w)
    (i : r < w) : Earlier send Lab L ((Qth).path t) U ((Qth).path z) :=
  starts_first a.first b.first (fun h => i.not_ge ((linearly p d b.1 a.1).mp h))

variable (p d)

theorem red_soon : ∀ᶠ t in 𝓝[>] 0, ReturnAt p d [Red] t (arrival p d t) := by
  filter_upwards [charged_direct p d] with t h
  obtain ⟨r,m⟩ := h
  exact ⟨(mounted p d m).2,fun {_ _} j => red_first p d m j⟩

theorem red_small : Tendsto (arrival p d) (𝓝[>] 0) (𝓝[>] 0) := by
  have i : Expansion.step (arrival p d) 1 0 = arrival p d := by
    funext t
    simp [Expansion.step]
  simpa only [i] using Expansion.step_limit (quartic_limit p d) 0 one_pos

include d in
theorem small_run : ∀ᶠ t in 𝓝[>] 0, t ∈ openRun s := by
  filter_upwards [soon d] with t i
  exact ⟨i.2,i.1⟩

include hc

theorem blue_soon : ∀ᶠ t in 𝓝[>] 0, ReturnAt p d [Blue] t (c^2*t) := by
  have j := Expansion.forward (pow_pos (one_pos.trans hc) 2)
  filter_upwards [small_run d,j.eventually (small_run d)] with t a b
  exact ⟨b,fun {_ _} h => blue_first p d hc a b h⟩

def FourPaths (t w : ℝ) :=
  ReturnAt p d [Blue,Red] t (arrival p d (c^2*t)) ∧
    ReturnAt p d [Blue] w (c^2*w) ∧
    ReturnAt p d [Red,Blue] w (c^2*arrival p d w) ∧
    ReturnAt p d [Red,Blue,Red] t (arrival p d (c^2*arrival p d t))

theorem all_four {δ : ℝ} (o : Expansion.Room s (c^2) δ) : ∀ᶠ t in 𝓝[>] 0,
    let y := Expansion.step (arrival p d) (c^2) δ t
    t ∈ openRun s ∧ y ∈ openRun s ∧ t < y ∧ FourPaths p d (c := c) t y ∧
      0 < s*(c^2*y-arrival p d (c^2*t)) ∧
      0 < s*(arrival p d (c^2*arrival p d t)-c^2*arrival p d y) := by
  have k : 1 < c^2 := one_lt_pow₀ hc (by decide)
  have h := quartic_limit p d
  have m := Expansion.forward (one_pos.trans k)
  have l := Expansion.step_limit h δ (one_pos.trans k)
  have g := red_small p d
  have z := red_soon p d
  have q := blue_soon p d hc
  filter_upwards [small_run d,l.eventually (small_run d),Expansion.later h δ k,
    Expansion.both_orders h k o,q,z,m.eventually z,g.eventually q,
    (m.comp g).eventually z,l.eventually q,l.eventually z,(g.comp l).eventually q]
    with t i j b a u v w x y r f n
  exact ⟨i,j,b,⟨u.next w,r,f.next n,v.next (x.next y)⟩,a⟩

end
end Radar.Radiation.Signal
