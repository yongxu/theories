import TwoSends
import InducedOrder

/-! An interval of witnessing sends can be specified
entirely by the order. Every send between the two endpoints
works. The trigger for the second send still needs explanation. -/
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

def IntervalOf {X : Type*} (R : X → X → Prop) (Q : Set X)
    (F : X → X → Prop) (x : X) :=
  ∃ l ∈ Q, ∃ h ∈ Q, R x l ∧ ¬ R l x ∧ R l h ∧ ¬ R h l ∧
    ∀ y ∈ Q, R l y → R y h → F x y

def Bands {X : Type*} (R : X → X → Prop) (Q : Set X) (F : X → X → Prop) :=
  ∃ z ∈ Q, ∀ x ∈ Q, R x z → IntervalOf R Q F x

theorem Bands.some {X : Type*} {R : X → X → Prop} {Q : Set X}
    {F : X → X → Prop} (a : Bands R Q F) (r : ∀ v ∈ Q, R v v) : OftenFirst R Q F := by
  obtain ⟨z,i,b⟩ := a
  refine ⟨z,i,fun x j h => ?_⟩
  obtain ⟨l,u,_,_,_,_,f,_,k⟩ := b x j h
  exact ⟨l,u,k l u (r l u) f⟩

include hc

theorem bands {F : W → W → Prop}
    (f : ∀ t w, Results p d (c := c) t w → F ((Qth).path t) ((Qth).path w)) :
    Bands send Lab F := by
  have v : OftenFirst send Lab (fun x _ => IntervalOf send Lab F x) := by
    apply early p d
    filter_upwards [small_run d,band p d hc] with t i q
    obtain ⟨l,h,m,n,u⟩ := q
    have j := (u l (left_mem_Icc.mpr n.le)).1
    have k := (u h (right_mem_Icc.mpr n.le)).1
    refine ⟨_,laboratory p d i,_,laboratory p d j,_,laboratory p d k,
      (linearly p d i j).mpr m.le,fun a => m.not_ge ((linearly p d j i).mp a),
      (linearly p d j k).mpr n.le,fun a => n.not_ge ((linearly p d k j).mp a),?_⟩
    rintro _ ⟨z,o,rfl⟩ a b
    exact f t z (u z ⟨(linearly p d j o).mp a,(linearly p d o k).mp b⟩).2.2
  obtain ⟨w,i,h⟩ := v
  refine ⟨w,i,fun x j k => ?_⟩
  obtain ⟨_,_,m⟩ := h x j k
  exact m

end
end Radar.Radiation.Signal
