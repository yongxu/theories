import LocalMixing

/-! A candidate return experiment. The accepted frequencies
are derived from a two-amplitude implementation below. This
file checks all lotteries using their local action alone. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

inductive Choice (V : Type*) [NormedAddCommGroup V] where
  | pass
  | replace
  | around (u : V) (once : ‖u‖ = 1)

def pole (g : Metric V) (u : V) : V →ₗ[ℝ] V :=
  (2:ℝ) • (g.dot u).smulRight u - LinearMap.id

theorem pole_apply (g : Metric V) (u x : V) : pole g u x = (2*g.dot u x) • u - x := by
  rw [pole,LinearMap.sub_apply,LinearMap.smul_apply,smulRight_apply,smul_smul,id_apply]

def channel (g : Metric V) : Choice V → (V →ₗ[ℝ] V)
  | .pass => LinearMap.id
  | .replace => 0
  | .around u _ => pole g u

def frequency : Choice V → ℝ
  | .pass => 1
  | .replace => 1/4
  | .around .. => 0

def pair (g : Metric V) : Test V (Choice V) where
  port := channel g
  accept := frequency
  prob p := by cases p <;> norm_num [frequency]
  keep := .pass
  reset := .replace
  through := rfl
  empty := rfl

theorem pair_settings (b : g.Three) : (pair g).Settings g := by
  constructor
  · rw [b.rank]
    intro h
    exact ((by decide : ¬ (Even 3 ∨ (3:ℕ) = 1)) h).elim
  intro _ u h
  have n : ‖u‖ = 1 := by rw [g.square] at h;nlinarith [norm_nonneg u]
  exact ⟨.around u n,pole_apply g u⟩

theorem pair_linear (b : g.Three) : (pair g).LinearResponse := by
  have m := b.rank
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [m];decide)
  refine ⟨(1/4:ℝ) • trace ℝ V,fun p => ?_⟩
  cases p <;> norm_num [pair,Test.base,frequency,channel,pole,trace_id,trace_smulRight,m,g.square, *]

theorem pair_contrast (g : Metric V) (ε : ℝ) :
    (pair g).Contrast ε ↔ ε < 1/8 := by
  change 8*(1/4+ε) < (3:ℝ)*1 ↔ _
  constructor <;> intro h <;> linarith

theorem possible [FiniteDimensional ℝ V] (g : Metric V) :
    (∃ T : Test V (Choice V), T.Settings g ∧ T.Stable 0 ∧ T.Contrast 0) ↔ g.Three := by
  constructor
  · rintro ⟨T,a,c,b⟩
    exact Metric.of_rank (Test.dimension a c b)
  intro b
  exact ⟨pair g,pair_settings b,(pair_linear b).stable,(pair_contrast _ _).mpr (by norm_num)⟩

end
end Radar.Carrier
