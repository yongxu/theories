import PacketSums

/-! The number of trials per time unit is not identified with
the clock in advance. An additive exposure with one unit for a
resting tick and no long-run preference between opposite fastest
sends is already fixed on every possible raw transmission. -/
namespace Relay.Travel
noncomputable section
open Set Filter Topology Radar Radar.Carrier
variable {G H V : Type*} [AddCommGroup G] [AddCommGroup H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Travel G} {a : G →+ V} {x y : G} {k l : ℕ}

def exposure (D : Travel G) (k : ℕ) (x : G) := (k:ℝ) - D.gauge.drift x

def first (D : Travel G) (w : ℕ → G → ℝ) (x : G) (n : ℕ) :=
  w (D.ticks (n • x)) (n • x) / n

structure Fair (D : Travel G) (w : ℕ → G → ℝ) : Prop where
  serial : D.Joins w
  rest : w 1 0 = 1
  unbiased : ∀ x, Tendsto (fun n : ℕ => D.first w x n - D.first w (-x) n) atTop (𝓝 0)

variable {w : ℕ → G → ℝ}

theorem Joins.rate_of_rest (h : D.Joins w) (i : w 1 0 = 1) (x : G) :
    Tendsto (D.first w x) atTop (𝓝 (D.rate x + h.offset x)) := by
  apply ((D.limit x).add (tendsto_const_nhds (x := h.offset x))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
  have b : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne'
  unfold first bill
  rw [h.formula le_rfl,i,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,mul_one,
    add_div,mul_div_cancel_left₀ _ b]

theorem Fair.measured (b : D.Fair w) (p : D.ticks x ≤ k) :
    w k x = D.exposure k x := by
  have t := b.serial.rate_of_rest b.rest
  have e := tendsto_nhds_unique ((t x).sub (t (-x))) (b.unbiased x)
  rw [map_neg] at e
  rw [b.serial.formula p,b.rest,nsmul_eq_mul,mul_one]
  change _ = (k:ℝ) - (D.rate x - D.rate (-x))/2
  linarith only [e]

theorem exposure_joins (D : Travel G) (s : D.gauge.Reciprocal) : D.Joins D.exposure := by
  intro k x l y _ _
  simp only [exposure,Nat.cast_add,D.gauge.reciprocal_iff.mp s]
  ring

theorem exposure_fair (D : Travel G) (s : D.gauge.Reciprocal) : D.Fair D.exposure := by
  have h := D.exposure_joins s
  have p : D.exposure 1 0 = 1 := by simp [exposure,Gauge.drift]
  refine ⟨h,p,fun x => ?_⟩
  have o : h.offset x = -(D.rate x - D.rate (-x))/2 := by
    change D.exposure (D.ticks x) x - D.ticks x • D.exposure 1 0 = _
    rw [p,nsmul_eq_mul,mul_one]
    change (D.ticks x:ℝ) - (D.rate x - D.rate (-x))/2 - _ = _
    ring
  have b := (h.rate_of_rest p x).sub (h.rate_of_rest p (-x))
  rw [map_neg,o,show D.rate x + -(D.rate x-D.rate (-x))/2 -
    (D.rate (-x) + -(-(D.rate x-D.rate (-x))/2)) = 0 by ring] at b
  exact b

end
end Relay.Travel
