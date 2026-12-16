import SilentGap
import Itinerary

/-! Even a first arrival following a prescribed finite
list of visits, with no required return between successive mirrors,
cannot produce a second launch in the useful gap. -/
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

theorem Gap.avoids {X : Type*} {R D : X → X → Prop} {Q P B : Set X} {x y : X} {n : ℕ}
    (m : Gap R D Q P B x n) (chain : ∀ {u v w : X}, R u v → R v w → R u w)
    (q : ∀ z ∈ Q, R z z) (p : ∀ z ∈ P, R z z) (j : x ∈ Q)
    (u : Tilted R Q P B x y ∨ Reversed R Q P B x y) : ¬ItineraryAt R Q P B x y := by
  rintro ⟨L,h,i,b,w⟩
  by_cases a : B ∈ L
  · obtain ⟨_,_,_,_,_,k,r,_,o⟩ := m
    exact (o _ u).2 (chain r (k.2.2.2 _ i ⟨_,i,stops_at (R := R) chain a b,q y i⟩))
  have g : ∀ v ∈ L, v = Q ∨ v = P := by
    intro v l
    rcases h v l with z|z|rfl
    · exact .inl z
    · exact .inr z
    exact False.elim (a l)
  obtain ⟨k,t⟩ := binary (R := R) chain q p g
  apply m.misses chain u
  refine ⟨Menu.repeats k,?_⟩
  rw [red_plan]
  exact ⟨i,(t x j y i).mp b,fun z l f => w z l ((t x j z l).mpr f)⟩

include hc

theorem no_first_visit : ∃ z ∈ Lab, ∀ x ∈ Lab, send x z →
    ∀ y, Tilted send Lab Red Blue x y ∨ Reversed send Lab Red Blue x y →
      ¬ItineraryAt send Lab Red Blue x y := by
  have q : ∀ z ∈ Lab, send z z := by
    rintro _ ⟨t,j,rfl⟩
    exact (linearly p d j j).mpr le_rfl
  have r : ∀ z ∈ Red, send z z := by
    rintro _ ⟨t,j,rfl⟩
    exact stable p d Pth j.1 j.1 le_rfl
  obtain ⟨_,_,l,h⟩ := Menu.bracket (one_lt_pow₀ hc (by decide : 2 ≠ 0)) s
  rw [every_early p d]
  filter_upwards [between p d hc l h,small_run d] with t i a
  exact fun _ v => i.avoids (fun {_ _ _} a b => a.join b) q r (laboratory p d a) v

theorem untriggered_band : Bands send Lab (fun x y =>
    ((s = 1 ∧ Tilted send Lab Red Blue x y) ∨ (s = -1 ∧ Reversed send Lab Red Blue x y)) ∧
      ¬ItineraryAt send Lab Red Blue x y) := by
  obtain ⟨z,i,u⟩ := no_first_visit p d hc
  have a := bands p d hc (F := fun x y =>
    (s = 1 ∧ Tilted send Lab Red Blue x y) ∨ (s = -1 ∧ Reversed send Lab Red Blue x y))
    (fun _ _ b => (sq_eq_one_iff.mp d).imp (fun j => ⟨j,b.1 j⟩) (fun j => ⟨j,b.2 j⟩))
  obtain ⟨w,k,t⟩ := a
  have j : ∃ v ∈ Lab, send v z ∧ send v w := by
    rcases lab_total p d i k with f|f
    · exact ⟨z,i,by rcases lab_total p d i i with r|r <;> exact r,f⟩
    exact ⟨w,k,f,by rcases lab_total p d k k with r|r <;> exact r⟩
  obtain ⟨v,l,o,b⟩ := j
  refine ⟨v,l,fun x g m => ?_⟩
  obtain ⟨r,c,f,z',a,h,n,s',e⟩ := t x g (m.join b)
  refine ⟨r,c,f,z',a,h,n,s',fun y i p q => ?_⟩
  have j := e y i p q
  exact ⟨j,u x g (m.join o) y (j.imp And.right And.right)⟩

end
end Radar.Radiation.Signal
