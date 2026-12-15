import PastRoutes
import MarkedOrder

/-! All four arrivals fit in any positive initial
interval on the observer. This also puts every intermediate
event in the causal past of the cutoff. -/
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

theorem before_stopping {u r : ℝ} {L U : List (Set W)}
    (a : ReturnAt p d L t u) (b : ReturnAt p d U w r)
    (k : z ∈ openRun s) (i : u < r) (h : u < z) :
    let C := pastOf send ((Qth).path z)
    Earlier send (C Lab) (L.map C) ((Qth).path t) (U.map C) ((Qth).path w) :=
  first_inside (R := send) (fun {_ _ _} h k => h.join k) a.first b.first
    ((linearly p d a.1 k).mpr h.le) (fun j => i.not_ge ((linearly p d b.1 a.1).mp j))

theorem under {F : W → W → Prop} (k : z ∈ openRun s)
    (m : ∀ᶠ t in 𝓝[>] 0, ∃ y ∈ pastOf send ((Qth).path z) Lab, F ((Qth).path t) y) :
    OftenFirst send (pastOf send ((Qth).path z) Lab) F := by
  obtain ⟨w,h,n⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp m
  have i : ∀ᶠ u : ℝ in 𝓝[>] 0, u < min w z :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min h k.2))
  obtain ⟨u,j,o⟩ := ((small_run d).and i).exists
  obtain ⟨a,b⟩ := lt_min_iff.mp o
  refine ⟨_,⟨laboratory p d j,(linearly p d j k).mpr b.le⟩,?_⟩
  rintro _ ⟨⟨t,l,rfl⟩,_⟩ q
  exact n ⟨l.2,lt_of_le_of_lt ((linearly p d l j).mp q) a⟩

include hc

theorem stopped (k : z ∈ openRun s) :
    let C := pastOf send ((Qth).path z)
    ∀ᶠ t in 𝓝[>] 0, ∃ y ∈ C Lab,
      (s = 1 → Tilted send (C Lab) (C Red) (C Blue) ((Qth).path t) y) ∧
      (s = -1 → Reversed send (C Lab) (C Red) (C Blue) ((Qth).path t) y) := by
  have u : 1 < c^2 := one_lt_pow₀ hc (by decide)
  obtain ⟨a,_,_,i,_⟩ := Expansion.room d u
  have f := red_small p d
  have g := Expansion.forward (one_pos.trans u)
  have h := Expansion.step_limit (quartic_limit p d) a (one_pos.trans u)
  have l : ∀ᶠ t : ℝ in 𝓝[>] 0, t < z :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds k.2)
  filter_upwards [all_four p d hc i,h.eventually l,(f.comp g).eventually l,
    (g.comp h).eventually l,(g.comp (f.comp h)).eventually l,
    (f.comp (g.comp f)).eventually l] with t v m a₁ b₁ a₂ b₂
  obtain ⟨_,j,_,⟨r₁,r₂,r₃,r₄⟩,x,y⟩ := v
  refine ⟨_,⟨laboratory p d j,(linearly p d j k).mpr m.le⟩,?_,?_⟩
  · intro e
    subst s
    exact ⟨before_stopping p d r₁ r₂ k (by linarith) a₁,
      before_stopping p d r₃ r₄ k (by linarith) a₂⟩
  intro e
  subst s
  exact ⟨before_stopping p d r₂ r₁ k (by linarith) b₁,
    before_stopping p d r₄ r₃ k (by linarith) b₂⟩

theorem local_test (k : z ∈ openRun s) :
    let C := pastOf send ((Qth).path z)
    OftenFirst send (C Lab) (Tilted send (C Lab) (C Red) (C Blue)) ↔ s = 1 := by
  let C := pastOf send ((Qth).path z)
  have a := stopped p d hc k
  constructor
  · intro h
    refine (sq_eq_one_iff.mp d).resolve_right (fun b => ?_)
    refine unique_order (R := send) (Q := C Lab)
      (fun {_ _ _} h k => h.join k) (fun {_ _} i j => lab_total p d i.1 j.1) h ?_
    apply under p d k
    filter_upwards [a] with t v
    obtain ⟨y,j,l⟩ := v
    exact ⟨_,j,l.2 b⟩
  intro b
  apply under p d k
  filter_upwards [a] with t v
  obtain ⟨y,j,l⟩ := v
  exact ⟨_,j,l.1 b⟩

end
end Radar.Radiation.Signal
