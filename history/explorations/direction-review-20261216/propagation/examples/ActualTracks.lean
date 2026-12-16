import CausalCutoff

/-! The displayed solutions are not a prior restriction
on the motion of the bodies. Up to a sufficiently early causal
cutoff, any launches with the required initial data have exactly
the same visible tracks. -/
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

variable {u : ℝ × V} {q : ℝ}

def since (A : (scene p d).Probe 0 u q) := A.path '' (A.domain ∩ Ioi 0)

theorem lasts (A : (scene p d).Probe 0 u q) :
    ∀ᶠ t in 𝓝[>] 0, 2*t ∈ A.domain :=
  ((Expansion.forward two_pos).mono_right nhdsWithin_le_nhds).eventually
    (A.opened.mem_nhds A.now)

theorem contained (A D : (scene p d).Probe 0 u q)
    (k : g.tensor u u = 1) (n : 0 < u.1) (j : t ∈ A.domain) (i : t ∈ D.domain)
    (h : ¬ send (A.path t) x) :
    pastOf send x (since p d A) ⊆ pastOf send x (since p d D) := by
  rintro _ ⟨⟨w,⟨v,b⟩,rfl⟩,y⟩
  have e : w ≤ t := by
    by_contra! m
    exact h ((A.route (compatible p d) k n j v m.le).join y)
  have a : w ∈ D.domain :=
    (isPreconnected_iff_ordConnected.mp D.connected).out D.now i
      ⟨(show 0 < w from b).le,e⟩
  exact ⟨⟨w,⟨a,b⟩,(A.same_path D (ready p d) (le_of_lt b) v a).symm⟩,y⟩

theorem equal_visible (A D : (scene p d).Probe 0 u q)
    (k : g.tensor u u = 1) (n : 0 < u.1) (o : 0 ≤ t) (j : t ∈ A.domain)
    (i : t ∈ D.domain) (h : ¬ send (D.path t) x) :
    pastOf send x (since p d A) = pastOf send x (since p d D) :=
  Subset.antisymm (contained p d A D k n j i (by rwa [A.same_path D (ready p d) o j i]))
    (contained p d D A k n i j h)

theorem initial_cut (A : (scene p d).Probe 0 O q) :
    ∀ᶠ t in 𝓝[>] 0, pastOf send ((Qth).path t) (since p d A) =
      pastOf send ((Qth).path t) (marked p d q) := by
  filter_upwards [small_run d,lasts p d A,lasts p d (flight p d q)] with t i j l
  have k : 0 < t := i.2
  have n := (mul_pos two_pos k).le
  apply equal_visible p d A (flight p d q) g.clock_unit one_pos n j l
  intro h
  have a := (grows d).monotone (phase_order p d h)
  rw [(all_positions p d (flight p d q) n l).2,(all_positions p d Qth k.le i.1).2] at a
  linarith

include hc
local notation "Bth" => (shuttle p d hc)

theorem blue_visible : since p d Bth = Blue := by
  ext v
  constructor
  · rintro ⟨t,⟨i,j⟩,rfl⟩
    have m := (span_iff hc _ _).mp i
    exact ⟨stretch c s t,⟨positive_phase d (mul_pos (one_pos.trans hc) j) m,(runs d m).1.2⟩,rfl⟩
  rintro ⟨r,⟨i,j⟩,rfl⟩
  have o := one_pos.trans hc
  have h : 0 < elapsed s r := by simpa [elapsed] using grows d i
  refine ⟨_,⟨(span_iff hc _ _).mpr ?_,div_pos h o⟩,located_guide p d hc r⟩
  rw [show c*(elapsed s r/c) = elapsed s r by field_simp]
  exact clock_inside d ⟨by linarith,j⟩

theorem blue_cut (A : (scene p d).Probe 0 (launch e c) 0) :
    ∀ᶠ t in 𝓝[>] 0, pastOf send ((Qth).path t) (since p d A) =
      pastOf send ((Qth).path t) Blue := by
  have m : g.tensor (launch e c) (launch e c) = 1 := by
    rw [← rest (c := c) e s]
    exact proper p d hc (by simp [slab])
  have o : 0 < (launch e c).1 := by
    simp [launch]
    have j : 0 < c⁻¹*2⁻¹ := by have := one_pos.trans hc;positivity
    linarith
  rw [← blue_visible p d hc]
  filter_upwards [small_run d,lasts p d A,lasts p d Bth] with t i j l
  have k : 0 < t := i.2
  have h := mul_pos two_pos k
  apply equal_visible p d A Bth m o h.le j l
  intro v
  have a := (grows d).monotone (phase_order p d v)
  have b := (span_iff hc _ _).mp l
  have w := (runs d b).2
  rw [(all_positions p d Qth k.le i.1).2] at a
  change elapsed s (g.tensor K (guide e c s (readAt s (c*(2*t))))) ≤ t at a
  rw [along p,w] at a
  linarith [lt_mul_of_one_lt_left h hc]

end
end Radar.Radiation.Signal
