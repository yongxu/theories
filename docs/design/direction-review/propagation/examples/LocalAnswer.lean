import FirstDecision
import FiniteReceiver

/-! Require a completed decision before each positive deadline.
Both the existence of the decision event and the stability
of the answer for every admissible trace are essential. -/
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

def Responds (c : ℝ) (a : Device Z) (out : Bool) :=
  ∀ z : ℝ, 0 < z → ∀ᶠ t in 𝓝[>] 0, ∃ j : ℕ, 0 < j ∧
    (∃ w ∈ Ioo 0 z, w ∈ openRun s ∧ ∃ k tie, Seen send (Direct p d) Lab Red
      (guide e c s '' Ioo 0 1) ((Qth).path t) ((Qth).path w) j k tie) ∧
    ∀ y n k tie, Seen send (Direct p d) Lab Red (guide e c s '' Ioo 0 1)
      ((Qth).path t) y n k tie →
      ∀ w, w <+: events k tie n →
        a.result (w.foldl (react a) a.init) = if j ≤ blues w then some out else none

variable {p d} in
theorem Responds.settles {a : Device Z} {out : Bool} (h : Responds p d c a out) :
    Settles p d c a out := by
  refine ⟨1,one_pos,fun z i => ?_⟩
  filter_upwards [h z i.1] with t e
  obtain ⟨j,_,⟨u,l,b,_,_,r⟩,v⟩ := e
  rintro w m n k ⟨_,g,x⟩
  have o := Seen.untied (R := send) (fun {_ _ _} u v => u.join v) x
  have y : j ≤ n := by
    by_contra! q
    have f := before_more (R := send) (fun {_ _ _} h k => h.join k) o.last r.last (rep_le _ q.le)
    exact (l.2.trans m.1).not_ge ((linearly p d g b).mp f)
  have t' := v _ _ _ _ o _ (List.prefix_refl _)
  rw [at_blue,if_pos y] at t'
  rw [← no_ties]
  exact t'

theorem no_finite [Finite Z] (a : Device Z) :
    ∃ c > (1:ℝ), ¬ (Responds p Rise c a true ∧ Responds p Fall c a false) := by
  obtain ⟨c,i,h⟩ := no_receiver p a
  exact ⟨c,i,fun v => h ⟨v.1.settles,v.2.settles⟩⟩

end Memory
end
end Radar.Radiation.Signal
