import LaunchTrains

/-! Forget the optical realization, retaining the
local count test for transfers along order-preserving maps. -/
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

def ByCount {X : Type*} (R : X → X → Prop) (Q P B : Set X) (s : ℝ) :=
  ∃ z ∈ Q, ∀ x ∈ Q, R x z → Answer R Q P B x s

theorem ByTrains.counts {X : Type*} {R D : X → X → Prop} {Q P B : Set X}
    (h : ByTrains R D Q P B s) (chain : ∀ {u v w : X}, R u v → R v w → R u w) :
    ByCount R Q P B s := by
  obtain ⟨z,i,t⟩ := h
  refine ⟨z,i,fun x j l => ?_⟩
  obtain ⟨n,p,q,r,f,g,_⟩ := t x j l
  refine ⟨⟨_,_,_,_,f⟩,fun k a b c v => ?_⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := f.only (R := R) chain v
  exact g

include hc

theorem count_launch (Q : (scene p d).Probe 0 O 0) (P : (scene p d).Probe 0 O 1)
    (B : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ Q.domain ∧
      let C := pastOf send (Q.path t)
      ByCount send (C (since p d Q)) (C (since p d P)) (C (since p d B)) s := by
  filter_upwards [launch_trains p d hc Q P B] with t i
  exact ⟨i.1,i.2.counts (fun {_ _ _} h k => h.join k)⟩

end
end Radar.Radiation.Signal
