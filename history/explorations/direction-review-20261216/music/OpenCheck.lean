import ProofAudit
import OpenLaunch
import OpenTime

open Music.Band Set

-- The growth and delay assertions concern the very same uninterrupted run.
example {e : ℝ} (he : e ∈ Ioc (0:ℝ) (1/8)) :
    ∃ x, Start x e ∧ Live x (4/e) ∧
      (∃ t ∈ Icc (0:ℝ) (4/e), x.b t < -1/4) ∧
      (∀ t ∈ Icc (0:ℝ) (4/e), 1/4 ≤ |x.b t| → 1/24 ≤ e*t) := by
  have hi : e ∈ Icc (0:ℝ) (1/8) := ⟨he.1.le,he.2⟩
  obtain ⟨x,i,p⟩ := existsLive hi (div_nonneg (by norm_num : (0:ℝ) ≤ 4) he.1.le)
  have h : 4 ≤ e*(4/e) := by rw [mul_div_cancel₀ _ he.1.ne']
  obtain ⟨t,ht,_,_,hb⟩ := p.growth i he h
  exact ⟨x,i,p,⟨t,ht,hb⟩,fun _ => p.waitForQuarter i hi⟩

run_cmd Audit.auditModules [`ResonantChain,`OpenBand,`OpenLaunch,`OpenRise,`OpenTime]
