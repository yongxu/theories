import RadarSpace
import Dilation

/-! The cone in the real span is exactly the closed large-scale region
of finite transmissions. Every accuracy is achieved at arbitrarily
large integer scales, using actual group elements. -/
namespace Relay.Travel
noncomputable section
open Set
variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℝ V]
  (D : Travel G)

def Approachable (a : G →+ V) (t : ℝ) (v : V) := ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
  ∃ (n : ℕ) (x : G), N < n ∧ ‖a x - (n:ℝ) • v‖ < n*ε ∧
    ∀ y, (D.ticks x:ℝ) - (D.gauge.drift (y+x) - D.gauge.drift y) ≤ n*(t+ε)

theorem region (sync : D.gauge.Reciprocal) (a : G →+ V) (full : Submodule.span ℝ (range a) = ⊤)
    (size : ∀ x, ‖a x‖ = D.gauge.radar.time x) (t : ℝ) (v : V) :
    D.Approachable a t v ↔ ‖v‖ ≤ t := by
  have time (x : G) : D.rate x = ‖a x‖ + D.gauge.drift x := by
    rw [size]; exact D.gauge.split x
  have mulnorm (n : ℕ) (w : V) : ‖(n:ℝ) • w‖ = n*‖w‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  constructor
  · intro h
    by_contra! bad
    let ε := (‖v‖ - t)/3
    have pos : 0 < ε := by unfold ε; linarith
    obtain ⟨n,x,p,near,wait⟩ := h 0 ε pos
    specialize wait 0
    rw [D.gauge.reciprocal_iff.mp sync,add_sub_cancel_left] at wait
    have large : D.rate x ≤ D.ticks x := by simpa [bill] using D.no_larger x (n := 1) (by decide)
    rw [time] at large
    have d := norm_sub_norm_le ((n:ℝ) • v) (a x)
    rw [mulnorm,norm_sub_rev] at d
    have q := mul_lt_mul_of_pos_left (show t + 2*ε < ‖v‖ by unfold ε; linarith)
      (Nat.cast_pos.mpr p : 0 < (n:ℝ))
    linarith
  · intro fits N ε pos
    obtain ⟨n,x,p,near⟩ := approach a full v N (half_pos pos)
    have pn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt p)
    have d := norm_sub_norm_le (a x) ((n:ℝ) • v)
    rw [mulnorm] at d
    have rate : D.rate x ≤ (n:ℝ)*(t+ε/2) + D.gauge.drift x := by
      rw [time]
      linarith [mul_le_mul_of_nonneg_left fits pn.le]
    obtain ⟨k,pk,b⟩ := (D.boundary _ _).mp rate ((n:ℝ)*(ε/2)) (mul_pos pn (half_pos pos))
    have pk' : (0:ℝ) < k := Nat.cast_pos.mpr pk
    refine ⟨k*n,k • x,p.trans_le (Nat.le_mul_of_pos_left n pk),?_,?_⟩
    · rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_mul,mul_smul,← smul_sub,mulnorm]
      linarith [mul_lt_mul_of_pos_left near pk',mul_pos pk' (mul_pos pn pos)]
    · intro y
      rw [D.gauge.reciprocal_iff.mp sync,add_sub_cancel_left]
      have shift : D.gauge.drift (k • x) = k*D.gauge.drift x := by
        rw [Gauge.drift,← smul_neg,Gauge.copies,Gauge.copies,Gauge.drift]
        ring
      rw [shift,Nat.cast_mul]
      unfold bill at b
      linarith

theorem actual (sync : D.gauge.Reciprocal) (t : ℝ) (v : D.gauge.Space) :
    D.Approachable D.gauge.place t v ↔ ‖v‖ ≤ t :=
  D.region sync _ D.gauge.full D.gauge.size t v

end
end Relay.Travel
