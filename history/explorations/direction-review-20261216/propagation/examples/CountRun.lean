import CountChoice
import CountOptics

/-! For any fixed nonzero neutral boost on the
specified axis, the one-start counting protocol finishes and
returns the correct sign at all sufficiently early launches. -/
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

open Counting
include hc

theorem survey_stage (j : ℕ) (u : 0 < j) :
    ∀ᶠ t in 𝓝[>] 0, ∃ l m n, Record send Lab Red Blue ((Qth).path t) j l m n ∧
      (128 < (c^2)^j → 64*m < l) ∧ (64*m < l → Good s l m n) := by
  have o := one_lt_pow₀ (one_lt_pow₀ hc (by decide : 2 ≠ 0)) u.ne'
  filter_upwards [Counting.ready d (Menu.short (quartic_limit p d)) o,
    counted_three p d hc j] with t v h
  obtain ⟨l,m,n,b⟩ := v.1
  exact ⟨l,m,n,h _ _ _ b,v.2 _ _ _ b⟩

theorem survey :
    ∃ N, ∀ᶠ t in 𝓝[>] 0, Survey send Lab Red Blue ((Qth).path t) s N := by
  obtain ⟨N,l⟩ := pow_unbounded_of_one_lt 128 (one_lt_pow₀ hc (by decide : 2 ≠ 0))
  have u : 0 < N := by
    by_contra! b
    have i : N = 0 := by omega
    norm_num [i] at l
  have g := (eventually_all_finite (Set.finite_Icc 1 N)).mpr
    (fun j k => survey_stage p d hc j k.1)
  refine ⟨N,?_⟩
  filter_upwards [g] with t h
  refine ⟨u,fun j i => ?_⟩
  obtain ⟨a,b,r,k,x,y⟩ := h j i
  exact ⟨a,b,r,k,fun e => x (e.symm ▸ l),y⟩

theorem automatic :
    ∃ z ∈ Lab, ∀ x ∈ Lab, send x z → Answer send Lab Red Blue x s := by
  rw [every_early p d]
  obtain ⟨N,b⟩ := survey p d hc
  filter_upwards [b] with t g
  exact g.answer (R := send) (fun {_ _ _} h k => h.join k)

end
end Radar.Radiation.Signal
