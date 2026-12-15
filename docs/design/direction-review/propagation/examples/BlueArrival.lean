import MirrorFlight
import ObserverTrack

/-! A neutral reflection multiplies elapsed time by c²,
whatever the unknown longitudinal boost c > 1. The comparisons
in the test do not use the value of c. -/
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

omit [FiniteDimensional ℝ V] in
theorem blue_time (e a : V) (s c r z : ℝ) :
    (guide e c s r-point e a s 0 z).1 = (r-z+(elapsed s r/c^2 - elapsed s z))/2 := by
  simp [guide,point,shift]
  ring

include p

omit [FiniteDimensional ℝ V] in
theorem blue_gap (s c r z : ℝ) :
    g.tensor (guide e c s r-point e a s 0 z) (guide e c s r-point e a s 0 z) =
      (r-z)*(elapsed s r/c^2-elapsed s z) := by
  have h : guide e c s r-point e a s 0 z =
      (r-z) • O + (elapsed s r/(2*c^2)-r/2-shift s 0 z) • K +
        (0:ℝ) • ((0,a) : W) := by
    unfold guide point
    simp only [zero_mul,zero_div,zero_smul,add_zero]
    module
  rw [h,form p]
  unfold shift
  ring

theorem front (j : t ∈ openRun s) (n : send ((Qth).path t) (guide e c s r))
    (i : r ∈ slab) : t ≤ elapsed s r/c^2 := by
  have a := (all_positions p d Qth (le_of_lt j.2) j.1).1
  rw [a] at n
  have l := phase_order p d n
  rw [phase p,along p] at l
  obtain ⟨b,u⟩ := (path_iff p d (inside p s 0 (runs d j.1).1) (valid p c s i)).mp n
  rw [blue_time,(runs d j.1).2] at b
  rw [blue_gap p,(runs d j.1).2] at u
  rcases l.eq_or_lt with e|v
  · linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right u (sub_pos.mpr v))

include hc

theorem blue_bound (j : t ∈ openRun s) (k : w ∈ openRun s)
    (h : Via send Blue ((Qth).path t) ((Qth).path w)) : c^2*t ≤ w := by
  obtain ⟨_,⟨r,⟨b,i⟩,rfl⟩,y,z⟩ := h
  have q := front p d j y ⟨by linarith,i⟩
  have m := (grows d).monotone (phase_order p d z)
  rw [along p,(all_positions p d Qth (le_of_lt k.2) k.1).2] at m
  have a := (le_div_iff₀ (pow_pos (one_pos.trans hc) 2)).mp q
  rw [mul_comm]
  exact a.trans m

theorem blue_rays (j : t ∈ openRun s) (k : c^2*t ∈ openRun s) :
    Via (Direct p d) Blue ((Qth).path t) ((Qth).path (c^2*t)) := by
  have h := (runs d k.1).1
  have n := (runs d j.1).1
  let r := readAt s (c^2*t)
  have u : 0 < r := positive_phase d k.2 k.1
  have q : readAt s t < r := by
    apply (grows d).lt_iff_lt.mp
    rw [(runs d j.1).2,(runs d k.1).2]
    exact lt_mul_of_one_lt_left (show 0 < t from j.2) (one_lt_pow₀ hc (by decide))
  have i : guide e c s r ∈ Blue := ⟨r,⟨u,h.2⟩,rfl⟩
  have a : elapsed s r/c^2 = t := by
    rw [(runs d k.1).2]
    exact mul_div_cancel_left₀ _ (pow_pos (one_pos.trans hc) 2).ne'
  rw [(all_positions p d Qth (le_of_lt j.2) j.1).1,(all_positions p d Qth (le_of_lt k.2) k.1).1]
  refine ⟨_,i,ray p d (inside p s 0 n) (valid p c s h) ?_ ?_,
    ray p d (valid p c s h) (inside p s 0 h) ?_ ?_⟩
  · rw [blue_time,a,(runs d j.1).2]
    linarith
  · rw [blue_gap p,a,(runs d j.1).2,sub_self,mul_zero]
  · rw [← neg_sub (guide e c s r),Prod.fst_neg,blue_time,a]
    have b := grows d q
    rw [(runs d j.1).2] at b
    linarith
  rw [← neg_sub (guide e c s r),map_neg g.tensor,LinearMap.neg_apply,map_neg,
    neg_neg,blue_gap p,sub_self,zero_mul]

theorem blue_first {L : List (Set (ℝ × V))} (i : t ∈ openRun s) (j : c^2*t ∈ openRun s)
    (a : First send (Direct p d) Lab L ((Qth).path (c^2*t)) x) :
    First send (Direct p d) Lab (Blue::L) ((Qth).path t) x := by
  obtain ⟨y,k,m,n⟩ := blue_rays p d hc i j
  refine stack (R := send) (fun {_ _ _} h k => h.join k) (laboratory p d j)
    ⟨_,k,m.reaches,n.reaches⟩ ⟨_,k,m,n⟩ ?_ a
  rintro _ ⟨w,b,rfl⟩ u
  exact (linearly p d j b).mpr (blue_bound p d hc i b u)

end
end Radar.Radiation.Signal
