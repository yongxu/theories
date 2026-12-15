import PauseReadings

/-! Two readings at different local times can identify a pause.
The record contains no wavefront parameter and no remote events. -/
namespace Radar.Optics
noncomputable section
open Maxwell.Cone Set

structure Log where
  start : ℝ
  stop : ℝ
  entries : Set (ℝ × ℝ)

def localLog (C M : ℝ → ℝ) : Log :=
  ⟨M 0,M 1,(fun t => (C t,M t)) '' Icc 0 1⟩

def Log.pauses (L : Log) (f : ℝ) :=
  ∃ t u z, t < u ∧ L.start < z ∧ z < L.stop ∧ z-L.start = f*(L.stop-L.start) ∧
    (t,z) ∈ L.entries ∧ (u,z) ∈ L.entries

def repeated (M : ℝ → ℝ) (f : ℝ) :=
  ∃ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, t < u ∧
    0 < Early M t ∧ Early M t < Early M 1 ∧ Early M t = f * Early M 1 ∧ Early M u = Early M t

variable {C H M N : ℝ → ℝ} {a : ℝ}

theorem local_pause (p : StrictMonoOn C (Icc 0 1)) (f : ℝ) :
    (localLog C M).pauses f ↔ repeated M f := by
  constructor
  · rintro ⟨r,s,z,l,h,k,e,⟨t,i,x⟩,u,j,y⟩
    change (C t,M t) = (r,z) at x
    change (C u,M u) = (s,z) at y
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj x
    obtain ⟨rfl,w⟩ := Prod.mk.inj y
    exact ⟨t,i,u,j,(p.lt_iff_lt i j).mp l,sub_pos.mpr h,sub_lt_sub_right k (M 0),e,
      congrArg (fun v => v-M 0) w⟩
  rintro ⟨t,i,u,j,l,h,k,e,r⟩
  refine ⟨C t,C u,M t,p i j l,sub_pos.mp h,?_,e,⟨t,i,rfl⟩,u,j,?_⟩
  · exact (sub_lt_sub_iff_right (M 0)).mp k
  exact Prod.ext rfl (sub_left_inj.mp r)

theorem local_units (p : 0 < a) (b : ℝ) (f : ℝ) :
    repeated (units a b M) f ↔ repeated M f := by
  have r (s : ℝ) : Early (units a b M) s = a * Early M s := by unfold Early units;ring
  simp only [repeated,r,mul_pos_iff_of_pos_left p,mul_lt_mul_iff_right₀ p,
    mul_left_comm f a,mul_right_inj' p.ne']

theorem common_pauses (h : ∀ t ∈ Icc (0:ℝ) 1, Early M t = Early N t)
    (f : ℝ) : repeated M f ↔ repeated N f := by
  unfold repeated
  apply exists_congr
  intro t
  apply and_congr_right
  intro i
  apply exists_congr
  intro u
  apply and_congr_right
  intro j
  rw [h t i,h u j,h 1 (right_mem_Icc.mpr zero_le_one)]

theorem trace_units (p : StrictMonoOn C (Icc 0 1)) (r : 0 < a) (b f : ℝ) :
    (localLog C (units a b M)).pauses f ↔ repeated M f :=
  (local_pause p f).trans (local_units r b f)

end
end Radar.Optics
