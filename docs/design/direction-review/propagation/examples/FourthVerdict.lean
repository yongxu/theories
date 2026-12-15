import FourthCut
import SlabVerdict

/-! Prove the response law for actual direct returns.
The choice outside the operating interval is never read.
Both inequalities allow arbitrary intermediate causal paths. -/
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
local notation "A" => ((0,a) : ℝ × V)

def trialTime (s h t : ℝ) := elapsed s (endAt s h (readAt s t))

include d

theorem soon : ∀ᶠ t in 𝓝[>] 0, 0 < t ∧ t ∈ duration s := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (isOpen_Ioo.mem_nhds (at_zero d).2)] with t i j
  exact ⟨i,j⟩

theorem positive_phase (j : 0 < t) (i : t ∈ duration s) : 0 < readAt s t := by
  apply (grows d).lt_iff_lt.mp
  rw [(runs d i).2]
  simpa [elapsed] using j

theorem initial : Tendsto (readAt s) (𝓝[>] 0) (𝓝[>] 0) := by
  have j := (read_d d (at_zero d).2).continuousAt.tendsto
  rw [(at_zero d).1] at j
  refine tendsto_nhdsWithin_iff.mpr ⟨j.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [soon d] with t i
  exact positive_phase d i.1 i.2

theorem clear_cut {h : ℝ} (n : h ≠ quartic s) :
    ∀ᶠ x in 𝓝[>] 0, 0 < x ∧ x < seam s h x ∧ seam s h x < endAt s h x ∧
      endAt s h x < 1 ∧
      (0 ≤ square s (seam s h x) x ↔ quartic s < h) ∧
      (0 ≤ square s (seam s h x) (endAt s h x) ↔ quartic s < h) := by
  have i : Continuous (outward s h) := by unfold outward tail;fun_prop
  have j : Continuous (inward s h) := by unfold inward tail;fun_prop
  have signs : ∀ᶠ x in 𝓝 (0:ℝ),
      (0 ≤ outward s h x ↔ quartic s < h) ∧ (0 ≤ inward s h x ↔ quartic s < h) := by
    obtain ⟨a,b⟩ := leading d h
    rcases lt_or_gt_of_ne n with f|f
    · filter_upwards [i.continuousAt.eventually (gt_mem_nhds (show outward s h 0 < 0 by linarith)),
        j.continuousAt.eventually (gt_mem_nhds (show inward s h 0 < 0 by linarith))] with x z w
      exact ⟨iff_of_false (not_le.mpr z) f.not_gt,iff_of_false (not_le.mpr w) f.not_gt⟩
    filter_upwards [i.continuousAt.eventually (lt_mem_nhds (show 0 < outward s h 0 by linarith)),
      j.continuousAt.eventually (lt_mem_nhds (show 0 < inward s h 0 by linarith))] with x z w
    exact ⟨iff_of_true (le_of_lt z) f,iff_of_true (le_of_lt w) f⟩
  filter_upwards [usable s h,signs.filter_mono nhdsWithin_le_nhds] with x a b
  refine ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,?_⟩
  have q := pow_pos a.1 6
  rw [(legs s h x).1,(legs s h x).2,mul_nonneg_iff_of_pos_left q,mul_nonneg_iff_of_pos_left q]
  exact b

variable [FiniteDimensional ℝ V]
local notation "mir" => (flight p d 1)
local notation "obs" => (flight p d 0)

def arrival (t : ℝ) := Classical.epsilon (fun w => ∃ r, Receipt p d mir obs t r w)

theorem earlier_than {h : ℝ} (i : quartic s < h) :
    ∀ᶠ t in 𝓝[>] 0, (∃ r, Receipt p d mir obs t r (arrival p d t)) ∧
      arrival p d t ≤ trialTime s h t := by
  filter_upwards [soon d,(initial d).eventually (clear_cut d i.ne')] with t j k
  obtain ⟨u,v,w,y,l,o⟩ := k
  have r := (runs d j.2).2
  obtain ⟨a,b,f,e⟩ := direct_by p d (P := mir) (Q := obs) j.2 j.1
    (clock_inside d ⟨by linarith,w.trans y⟩) (clock_inside d ⟨by linarith,y⟩)
    u v w y r.ge (l.mpr i) (o.mpr i)
  have g : ∃ r, Receipt p d mir obs t r (arrival p d t) :=
    Classical.epsilon_spec (show ∃ z r, Receipt p d mir obs t r z from ⟨b,a,f⟩)
  obtain ⟨b',m⟩ := g
  exact ⟨⟨b',m⟩,(m.unique f).2.le.trans e⟩

theorem charged_direct : ∀ᶠ t in 𝓝[>] 0, ∃ r, Receipt p d mir obs t r (arrival p d t) :=
  (earlier_than p d (lt_add_one _)).mono fun _ k => k.1

theorem later_than {h : ℝ} (i : h < quartic s) :
    ∀ᶠ t in 𝓝[>] 0, trialTime s h t < arrival p d t := by
  filter_upwards [soon d,charged_direct p d,(initial d).eventually (clear_cut d i.ne)] with t j f k
  obtain ⟨u,v,w,y,l,o⟩ := k
  obtain ⟨a,m⟩ := f
  have q := (runs d j.2).2
  have h₁ := (grows d) v
  have h₂ := (grows d) w
  have u₁ := (j.1.trans_le q.ge).trans h₁
  have u₂ := u₁.trans h₂
  have y' := clock_inside d (r := endAt s h (readAt s t)) ⟨by linarith,y⟩
  apply lt_of_not_ge
  intro z
  exact excluded p d j.1.le u₂.le j.2 y' u₁.le ⟨by linarith,w.trans y⟩
    (runs d j.2).1 ⟨by linarith,y⟩ q.le le_rfl
    (lt_of_not_ge (mt l.mp i.not_gt)) (lt_of_not_ge (mt o.mp i.not_gt))
    ((m.ceil u₂.le y').mpr z)

end
end Radar.Radiation.Signal
