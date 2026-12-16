import OneSend
import SpeedRange

/-! The dilation is allowed to change with the start
across trials. Within a shrinking interval the two direct routes
still exchange first place. The formula also predicts strict
misidentification just outside the interval. -/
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

open Menu

include hc in
theorem lone_blue (i : t ∈ openRun s) (j : c^2*t ∈ openRun s) :
    ReturnAt p d [Blue] t (c^2*t) :=
  ⟨j,fun {_ _} h => blue_first p d hc i j h⟩

def timedRoutes (t c : ℝ) :=
  let F := arrival p d
  let B := guide e c s '' Ioo 0 1
  ReturnAt p d [Red,Red,B] t (c^2*F (F t)) ∧
    ReturnAt p d [B,Red] t (F (c^2*t))

theorem precision (k : ℝ) :
    ∀ᶠ t in 𝓝[>] 0, ∀ c > (1:ℝ), |c^2-2| ≤ 3*t →
      timedRoutes p d t c ∧ decides (arrival p d) s k t (c^2) := by
  let F := arrival p d
  have f := red_small p d
  have v := moving tendsto_id
  have b := on_both_sides d (quartic_limit p d) k
  have q := red_soon p d
  have r := small_run d
  have m : ∀ᶠ x in samples, x.1 ∈ openRun s ∧
      ReturnAt p d [Red] x.1 (F x.1) ∧ ReturnAt p d [Red] (F x.1) (F (F x.1)) ∧
      x.2 * x.1 ∈ openRun s ∧ ReturnAt p d [Red] (x.2*x.1) (F (x.2*x.1)) ∧
      x.2*F (F x.1) ∈ openRun s ∧ decides F s k x.1 x.2 := by
    filter_upwards [early_times.eventually r,early_times.eventually q,
      (f.comp early_times).eventually q,v.eventually r,v.eventually q,
      (moving (f.comp f)).eventually r,b] with x i j z e y l n
    exact ⟨i,j,z,e,y,l,n⟩
  filter_upwards [around m] with t a
  intro c hc i
  obtain ⟨r,w,z,v,j,g,l⟩ := a (c^2) i
  exact ⟨⟨w.next (z.next (lone_blue p d hc z.1 g)),(lone_blue p d hc r v).next j⟩,l⟩

def PPBfirst (t c : ℝ) :=
  let B := guide e c s '' Ioo 0 1
  Earlier send Lab [Red,Red,B] ((Qth).path t) [B,Red] ((Qth).path t)

def BPfirst (t c : ℝ) :=
  let B := guide e c s '' Ioo 0 1
  Earlier send Lab [B,Red] ((Qth).path t) [Red,Red,B] ((Qth).path t)

theorem reliable :
    ∀ᶠ t in 𝓝[>] 0, ∀ c > (1:ℝ), |c^2-2| ≤ 2*t →
      timedRoutes p d t c ∧ (PPBfirst p d t c ↔ s = 1) ∧ (BPfirst p d t c ↔ s = -1) := by
  have z : 0 < level s := by
    rcases sq_eq_one_iff.mp d with rfl|rfl <;> norm_num [level]
  filter_upwards [precision p d 0,self_mem_nhdsWithin] with t k i
  have a : 0 < t := i
  intro c p₀ b
  obtain ⟨h,f⟩ := k c p₀ (b.trans (by linarith))
  have j : 0 ≤ Menu.gap (c^2) s t + 0*t^2 := by
    obtain ⟨l,m⟩ := abs_le.mp b
    unfold Menu.gap
    rcases sq_eq_one_iff.mp d with u|u <;> rw [u] <;> linarith
  have u := f.1 z j
  refine ⟨h,?_⟩
  rw [PPBfirst,BPfirst,observed_iff p d h.1 h.2,observed_iff p d h.2 h.1]
  rcases sq_eq_one_iff.mp d with rfl|rfl <;>
    constructor <;> constructor <;> intro <;> linarith

end
end Radar.Radiation.Signal
