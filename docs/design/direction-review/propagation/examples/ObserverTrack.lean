import OrderRoutes
import FourthVerdict
import SlabProtocol

/-! Forget the time labels on the three bodies. They will
be used only to prove which signals arrive first. -/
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
abbrev signalOrder (g : Metric V) (e : V) (d : s^2 = 1) :=
  (model g (1,e) d).frame.Reaches g

local notation "send" => (signalOrder g e d)
local notation "Pth" => (flight p d 1)
local notation "Qth" => (flight p d 0)

def openRun (s : ℝ) := duration s ∩ Ioi 0

def marked (z : ℝ) := (flight p d z).path '' openRun s

local notation "Lab" => (marked p d 0)
local notation "Red" => (marked p d 1)

theorem laboratory (i : t ∈ openRun s) : (Qth).path t ∈ Lab := ⟨t,i,rfl⟩

theorem linearly {u v : ℝ} (i : u ∈ openRun s) (j : v ∈ openRun s) :
    send ((Qth).path u) ((Qth).path v) ↔ u ≤ v := by
  refine ⟨fun h => ?_,stable p d Qth i.1 j.1⟩
  have w := (grows d).monotone (phase_order p d h)
  rwa [(all_positions p d Qth (le_of_lt i.2) i.1).2,
    (all_positions p d Qth (le_of_lt j.2) j.1).2] at w

theorem lab_total (i : x ∈ Lab) (j : y ∈ Lab) : send x y ∨ send y x := by
  obtain ⟨u,h,rfl⟩ := i
  obtain ⟨v,k,rfl⟩ := j
  rw [linearly p d h k,linearly p d k h]
  exact le_total _ _

theorem still (i : t ∈ openRun s) :
    First send (Direct p d) Lab [] ((Qth).path t) ((Qth).path t) :=
  ⟨laboratory p d i,rfl,(linearly p d i i).mpr le_rfl,fun _ _ j => j⟩

theorem mounted {r w : ℝ} (m : Receipt p d Pth Qth t r w) :
    r ∈ openRun s ∧ w ∈ openRun s := by
  have h := after_send p d Pth m.send m.positive m.bounce m.out.reaches
  have i := (grows d).monotone (phase_order p d m.back.reaches)
  rw [(all_positions p d Pth m.launched m.bounce).2,
    (all_positions p d Qth m.returned m.receive).2] at i
  exact ⟨⟨m.bounce,m.positive.trans_le h⟩,m.receive,m.positive.trans_le (h.trans i)⟩

theorem red_first {L : List (Set (ℝ × V))} {r w : ℝ} (m : Receipt p d Pth Qth t r w)
    (a : First send (Direct p d) Lab L ((Qth).path w) x) :
    First send (Direct p d) Lab (Red::L) ((Qth).path t) x := by
  obtain ⟨i,j⟩ := mounted p d m
  have u : (Pth).path r ∈ Red := ⟨r,i,rfl⟩
  refine stack (R := send) (fun {_ _ _} h k => h.join k) (laboratory p d j)
    ⟨_,u,m.out.reaches,m.back.reaches⟩ ⟨_,u,m.out,m.back⟩ ?_ a
  rintro _ ⟨z,b,rfl⟩ ⟨_,⟨l,o,rfl⟩,y,f⟩
  apply (linearly p d j b).mpr
  apply (m.ceil (le_of_lt b.2) b.1).mp
  exact ⟨m.send,b.1,_,⟨l,⟨o.1,(show 0 < l from o.2).le⟩,rfl⟩,y,f⟩

theorem early {F : (ℝ × V) → (ℝ × V) → Prop} (m : ∀ᶠ t in 𝓝[>] 0, ∃ y ∈ Lab, F ((Qth).path t) y) :
    OftenFirst send Lab F := by
  obtain ⟨w,h,n⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp m
  obtain ⟨u,⟨o,i⟩,a⟩ := ((soon d).and (show ∀ᶠ u : ℝ in 𝓝[>] 0, u < w from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h))).exists
  refine ⟨_,laboratory p d (show u ∈ openRun s from ⟨i,o⟩),?_⟩
  rintro _ ⟨t,j,rfl⟩ k
  exact n ⟨j.2,lt_of_le_of_lt ((linearly p d j ⟨i,o⟩).mp k) a⟩

end
end Radar.Radiation.Signal
