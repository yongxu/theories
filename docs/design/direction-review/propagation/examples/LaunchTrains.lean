import TrainPast
import ActualTest
import PairedTrains

/-! For any local continuations of the initial
motions, the same two continuous pulse histories can be used.
The cutoffs and the successful launch window need not be uniform. -/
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

def ByTrains {X : Type*} (R D : X → X → Prop) (Q P B : Set X) (s : ℝ) :=
  ∃ z ∈ Q, ∀ x ∈ Q, R x z → TwoPulses R D Q P B x s

include hc

theorem early_pair (i : z ∈ openRun s) (n : ℕ) :
    let C := pastOf send ((Qth).path z)
    ∀ᶠ t in 𝓝[>] 0, ∃ m,
      Pair send (Direct p d) (C Lab) (C Red) (C Blue) ((Qth).path t) n m := by
  have h := Expansion.forward (pow_pos (pow_pos (one_pos.trans hc) 2) n)
  have a : ∀ᶠ w : ℝ in 𝓝[>] 0, w < z/2 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos i.2))
  filter_upwards [paired_history p d hc n,h.eventually a] with t g k
  obtain ⟨m,_,u,v,l,o,b,r,y⟩ := g
  have e := (linearly p d r i).mpr (by linarith)
  have f := (linearly p d b i).mpr (k.trans (half_lt_self (show 0 < z from i.2))).le
  exact ⟨m,cut_pair (R := send) (D := Direct p d) (fun {_ _ _} h k => h.join k)
    (fun {_ _} m => m.reaches) u v l o e f⟩

theorem trains_here (i : z ∈ openRun s) :
    let C := pastOf send ((Qth).path z)
    ByTrains send (Direct p d) (C Lab) (C Red) (C Blue) s := by
  let C := pastOf send ((Qth).path z)
  obtain ⟨N,h⟩ := survey p d hc
  have u := Expansion.forward (pow_pos (pow_pos (one_pos.trans hc) 2) (3*N))
  have t : ∀ᶠ w : ℝ in 𝓝[>] 0, w < z := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds i.2)
  have e := (eventually_all_finite (Set.finite_Iic N)).mpr (fun j _ => early_pair p d hc i (3*j))
  have a : OftenFirst send (C Lab) (fun x _ =>
      TwoPulses send (Direct p d) (C Lab) (C Red) (C Blue) x s) := by
    apply under p d i
    filter_upwards [h,neutral_train p d hc (3*N),u.eventually t,u.eventually (small_run d),e] with t j b l r k
    have m := (linearly p d r i).mpr l.le
    have q := laboratory p d i
    have f := j.inside (R := send) (fun {_ _ _} h k => h.join k)
      (deadline (R := send) (fun {_ _ _} h k => h.join k) (b.2.2 _ le_rfl).2.2.1 m) q
    exact ⟨_,⟨q,(linearly p d i i).mpr le_rfl⟩,
      realization (R := send) (fun {_ _ _} v w => v.join w) f k⟩
  obtain ⟨w,j,v⟩ := a
  refine ⟨w,j,fun x l h => ?_⟩
  obtain ⟨_,_,m⟩ := v x l h
  exact m

theorem launch_trains (Q : (scene p d).Probe 0 O 0) (P : (scene p d).Probe 0 O 1)
    (B : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ Q.domain ∧
      let C := pastOf send (Q.path t)
      ByTrains send (Direct p d) (C (since p d Q)) (C (since p d P)) (C (since p d B)) s := by
  have n : ∀ᶠ t in 𝓝[>] 0, t ∈ Q.domain :=
    mem_nhdsWithin_of_mem_nhds (Q.opened.mem_nhds Q.now)
  filter_upwards [small_run d,n,initial_cut p d Q,initial_cut p d P,
    blue_cut p d hc B] with z i j l u v
  refine ⟨j,?_⟩
  dsimp only
  rw [Q.same_path Qth (ready p d) (le_of_lt i.2) j i.1,l,u,v]
  exact trains_here p d hc i

end
end Radar.Radiation.Signal
