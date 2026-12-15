import FourthRead

/-! For the words PPB and BP the speed tolerance shrinks
with the launch time. Keep exact remainders at the scale where
the cubic comparison alone is inconclusive. -/
namespace Radar.Radiation.Signal.Menu
noncomputable section
open Filter Topology Set

open Expansion

def margin (M s t : ℝ) := 1 + t*(1+s)*(M+2)
def gap (M s t : ℝ) := s*(M-2) + 2*t

def edge (F : ℝ → ℝ) (s t M : ℝ) :=
  -2*(1+s)*(M+2) + s*(M^3*err (1+s) F (M*t) - mix (1+s) F 1 1 0 t)

def level (s : ℝ) := 2-s/6

theorem edge_id {t M s : ℝ} (d : s^2 = 1) (F : ℝ → ℝ) (i : 0 < t)
    (j : 0 < M) (l : 0 < F t) :
    s*(F (M*t) - M*F (F t)) =
      M*t^2*(gap M s t*margin M s t+t^2*edge F s t M) := by
  have e : ∀ u, step F 1 0 u = F u := by intro u;simp [step]
  have a := expand (1+s) F 0 one_pos one_pos i (by rw [e];exact l)
  rw [e,e] at a
  have b : F (M*t) = M*t+(M*t)^2+(1+s)*(M*t)^3+err (1+s) F (M*t)*(M*t)^4 := by
    unfold err
    field_simp
    ring
  rw [a,b]
  unfold gap margin edge
  linear_combination 2*M*t^3*d

def samples := ((𝓝[>] (0:ℝ)) ×ˢ (𝓝 (2:ℝ)))

theorem early_times : Tendsto Prod.fst samples (𝓝[>] (0:ℝ)) := tendsto_fst

theorem speeds : Tendsto Prod.snd samples (𝓝 (2:ℝ)) := tendsto_snd

theorem speed_positive : ∀ᶠ p in samples, 0 < p.2 := speeds.eventually (lt_mem_nhds two_pos)

theorem moving {g : ℝ → ℝ} (h : Tendsto g (𝓝[>] 0) (𝓝[>] 0)) :
    Tendsto (fun p : ℝ × ℝ => p.2*g p.1) samples (𝓝[>] 0) := by
  have l := h.comp early_times
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using speeds.mul (l.mono_right nhdsWithin_le_nhds)
  filter_upwards [speed_positive,l.eventually self_mem_nhdsWithin] with p i j
  exact mul_pos i j

theorem margin_at (s : ℝ) :
    Tendsto (fun p : ℝ × ℝ => margin p.2 s p.1) samples (𝓝 1) := by
  have t := early_times.mono_right nhdsWithin_le_nhds
  simpa only [zero_mul,add_zero] using (((t.mul_const (1+s)).mul (speeds.add_const 2)).const_add 1)

theorem edge_constant {s : ℝ} (d : s^2 = 1) :
    -2*(1+s)*(2+2)+s*(2^3*(quartic s+1/3) - finalTerm (1+s) (quartic s+1/3) 1 1 0)
      = level s := by
  unfold quartic finalTerm level
  linear_combination 10*d

theorem edge_at {s : ℝ} {F : ℝ → ℝ} (d : s^2 = 1)
    (h : Tendsto (err (1+s) F) (𝓝[>] 0) (𝓝 (quartic s+1/3))) :
    Tendsto (fun p : ℝ × ℝ => edge F s p.1 p.2) samples (𝓝 (level s)) := by
  have a := (speeds.pow 3).mul (h.comp (moving tendsto_id))
  have b := (mix_limit h 0 one_pos one_pos).comp early_times
  have q := ((speeds.add_const 2).const_mul (-2*(1+s))).add ((a.sub b).const_mul s)
  rw [edge_constant d] at q
  exact q

end
end Radar.Radiation.Signal.Menu
