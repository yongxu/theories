import TrainPair
import CountCommit
import CountRun

/-! The selected block length and decision are
realized in one pair of pulse histories. No fixed list of
charged return counts is assumed in advance. -/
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

def TwoPulses {X : Type*} (R D : X → X → Prop) (Q P B : Set X) (x : X) (s : ℝ) :=
  ∃ j l m n, Finish R Q P B x j l m n ∧ Good s l m n ∧
    Pair R D Q P B x (3*j) (l+m+n) ∧
    (∀ z, EarliestAt R Q (List.replicate (2*j) B) x z →
      let C := pastOf R z
      Accept R (C Q) (C P) (C B) x j ∧ ∀ i < j, ¬Accept R (C Q) (C P) (C B) x i) ∧
    ∀ z, EarliestAt R Q (List.replicate (3*j) B) x z →
      let C := pastOf R z
      Finish R (C Q) (C P) (C B) x j l m n ∧ Answer R (C Q) (C P) (C B) x s

theorem realization {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x : X} {N : ℕ}
    (chain : ∀ {u v w : X}, R u v → R v w → R u w)
    (g : Survey R Q P B x s N)
    (k : ∀ j ∈ Iic N, ∃ m, Pair R D Q P B x (3*j) m) :
    TwoPulses R D Q P B x s := by
  obtain ⟨j,l,m,n,f⟩ := g.ends
  have u := (g.answer (R := R) chain).2 _ _ _ _ f
  obtain ⟨r,b⟩ := k j (g.before f)
  have v := b.last.only (R := R) chain f.2.2.2.2
  rw [v] at b
  exact ⟨j,l,m,n,f,u,b,g.decides (R := R) chain f⟩

include hc

theorem two_pulses :
    ∃ z ∈ Lab, ∀ x ∈ Lab, send x z → TwoPulses send (Direct p d) Lab Red Blue x s := by
  rw [every_early p d]
  obtain ⟨N,h⟩ := survey p d hc
  have e := (eventually_all_finite (Set.finite_Iic N)).mpr (fun i _ => one_pair p d hc (3*i))
  filter_upwards [h,e] with t g k
  apply realization (R := send) (fun {_ _ _} v w => v.join w) g
  intro i l
  obtain ⟨m,_,r⟩ := k i l
  exact ⟨m,r⟩

end
end Radar.Radiation.Signal
