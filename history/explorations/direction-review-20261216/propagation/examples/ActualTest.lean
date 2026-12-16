import ActualTracks

/-! Every permitted local continuation of the three
launches gives the same order test up to any sufficiently early
positive stop chosen on the observer. Nothing at later times is
required. -/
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

theorem launch_test (Q : (scene p d).Probe 0 O 0) (P : (scene p d).Probe 0 O 1)
    (B : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, t ∈ Q.domain ∧
      let C := pastOf send (Q.path t)
      let L := C (since p d Q)
      let U := C (since p d P)
      let T := C (since p d B)
      (OftenFirst send L (Tilted send L U T) ↔ s = 1) ∧
        (OftenFirst send L (Reversed send L U T) ↔ s = -1) := by
  have n : ∀ᶠ t in 𝓝[>] 0, t ∈ Q.domain :=
    mem_nhdsWithin_of_mem_nhds (Q.opened.mem_nhds Q.now)
  filter_upwards [small_run d,n,initial_cut p d Q,initial_cut p d P,
    blue_cut p d hc B] with z i j l u v
  refine ⟨j,?_⟩
  dsimp only
  rw [Q.same_path Qth (ready p d) (le_of_lt i.2) j i.1,l,u,v]
  have h := local_test p d hc i
  refine ⟨h,?_,?_⟩
  · intro g
    exact (sq_eq_one_iff.mp d).resolve_left (fun e =>
      unique_order (R := send) (Q := pastOf send ((Qth).path z) Lab)
        (fun {_ _ _} h k => h.join k) (fun {_ _} i j => lab_total p d i.1 j.1) (h.mpr e) g)
  intro a
  apply under p d i
  filter_upwards [stopped p d hc i] with t h
  obtain ⟨y,k,b⟩ := h
  exact ⟨_,k,b.2 a⟩

end
end Radar.Radiation.Signal
