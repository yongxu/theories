import OrderBand

/-! The coefficient sign is identifiable from the
marked order even though the unmarked cone and reachability
relation agree. The neutral boost need not be known or shared. -/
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

include hc

theorem meterless :
    (OftenFirst send Lab (Tilted send Lab Red Blue) ↔ s = 1) ∧
    (OftenFirst send Lab (Reversed send Lab Red Blue) ↔ s = -1) := by
  have r : ∀ x ∈ Lab, send x x := by
    rintro _ ⟨t,i,rfl⟩
    exact (linearly p d i i).mpr le_rfl
  have a : s = 1 → OftenFirst send Lab (Tilted send Lab Red Blue) :=
    fun i => (bands p d hc (F := Tilted send Lab Red Blue) (fun _ _ v => v.1 i)).some r
  have b : s = -1 → OftenFirst send Lab (Reversed send Lab Red Blue) :=
    fun i => (bands p d hc (F := Reversed send Lab Red Blue) (fun _ _ v => v.2 i)).some r
  have u := unique_order (R := send) (Q := Lab) (P := Red) (B := Blue)
    (fun {_ _ _} h k => h.join k) (fun {_ _} => lab_total p d)
  exact ⟨⟨fun m => (sq_eq_one_iff.mp d).resolve_right (fun h => u m (b h)),a⟩,
    ⟨fun m => (sq_eq_one_iff.mp d).resolve_left (fun h => u (a h) m),b⟩⟩

theorem fixed_sign {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {g' : Metric V'} {e' a' b' : V'} (q : g'.Basis3 e' a' b')
    {c' s' : ℝ} (v : s'^2 = 1) (j : 1 < c')
    (f : W → ℝ × V') (h : ∀ x ∈ tracks Lab Red Blue, ∀ y ∈ tracks Lab Red Blue,
      send x y ↔ signalOrder g' e' v (f x) (f y))
    (o : f '' Lab = marked q v 0) (l : f '' Red = marked q v 1)
    (b : f '' Blue = guide e' c' s' '' Ioo 0 1) : s = s' := by
  have k := marked_change (Q := Lab) (P := Red) (B := Blue) (f := f)
    (D := signalOrder g' e' v) h
  rw [o,l,b,(meterless p d hc).1,(meterless q v j).1] at k
  rcases sq_eq_one_iff.mp d with g|g
  · exact g.trans (k.mp g).symm
  exact g.trans ((sq_eq_one_iff.mp v).resolve_left (mt k.mpr (by linarith))).symm

end
end Radar.Radiation.Signal
