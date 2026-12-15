import DirectionDeck

/-! One sufficient condition for the erasure test. It is
enough that the receiver's extra probability is linear in the
reported channel. With no retained reference, even the desired
contrast is impossible. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

namespace Test
variable {T : Test V P}
local notation "D" => (Module.finrank ℝ V)

def LinearResponse (T : Test V P) :=
  ∃ F : (V →ₗ[ℝ] V) →ₗ[ℝ] ℝ, ∀ p, T.accept p = T.base + F (T.port p)

theorem Erases.map_zero {a : Fin n → P} (b : T.Erases k a) :
    (k:ℝ) • T.port T.keep + ∑ i, T.port (a i) = 0 := by
  apply LinearMap.ext
  intro x
  rw [T.through,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.zero_apply]
  exact b x

theorem LinearResponse.stable (h : T.LinearResponse) : T.Stable 0 := by
  obtain ⟨F,b⟩ := h
  refine ⟨le_rfl,fun n k a e => ?_⟩
  have p := congrArg F e.map_zero
  simp only [map_add,map_smul,map_sum,smul_eq_mul,map_zero] at p
  unfold direct
  simp only [b,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_zero,abs_nonpos_iff]
  linarith only [p]

/-- The same kind of local test is applied to the incoming
message and to a fresh unbiased replacement. -/
def Unassisted (T : Test V P) :=
  ∃ y : V, ‖y‖ ≤ 1 ∧ ∃ r : V → ℝ,
    (∀ x, ‖x‖ ≤ 1 → 0 ≤ r x ∧ r x + r (-x) = 2*r 0) ∧
    T.direct = r y ∧ T.base = r 0

theorem Unassisted.bound (b : T.Unassisted) : T.direct ≤ 2*T.base := by
  obtain ⟨y,h,r,s,p,q⟩ := b
  linarith only [(s y h).2,(s (-y) ((norm_neg y).le.trans h)).1,p,q]

theorem Contrast.needs_reference (c : T.Contrast ε) (p : 0 ≤ ε) : ¬ T.Unassisted := by
  intro b
  unfold Contrast at c
  linarith only [c,p,T.lower,b.bound]

end Test

end
end Radar.Carrier
