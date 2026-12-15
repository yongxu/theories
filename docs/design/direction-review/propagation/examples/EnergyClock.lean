import RadiationBalance

/-! The sign in the two elementary solutions can be read on
every future unit clock. This holds at any launch, for the whole
time that the clock runs inside the region. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {p : g.Basis3 e a b} {unit : s^2 = 1} {v : ℝ × V} {T : ℝ}
  {c : (model g (1,e) unit).frame.FreeFall p x v} (r : Runs c T)

include r

theorem cube (z : ℝ) (i : z ∈ Icc 0 T) :
    let A := model g (1,e) unit
    ((A.rate (c.pos z))⁻¹)^3 =
      ((A.rate x)⁻¹)^3 - 3*s*(g.tensor (1,e) v/A.rate x)*z := by
  let A := model g (1,e) unit
  let C := g.tensor (1,e) v/A.rate x
  let u (t : ℝ) := ((A.rate (c.pos t))⁻¹)^3 + 3*s*C*t
  have m (t) (i : t ∈ Icc 0 T) : HasDerivAt u 0 t := by
    have d := ((model_test p unit).sample (gradient unit g (1,e)) two_ne_zero r).stretch t i
    convert (d.pow 3).add ((hasDerivAt_id' t).const_mul (3*s*C)) using 1
    have pos := (A.positive _ (r t i).1).ne'
    simp only [B,Prod.smul_fst,smul_eq_mul,mul_one,show 3-1 = (2:ℕ) from rfl]
    change (0:ℝ) = (3:ℕ) * ((A.rate (c.pos t))⁻¹)^2 *
      (-C * (s * A.rate (c.pos t)^2)) + 3*s*C
    push_cast
    field_simp
    ring
  have d := fixed_ratio m z i
  simp only [u,c.start,mul_zero,add_zero] at d
  exact eq_sub_of_add_eq d

theorem exact_reading (time : g.tensor v v = 1) (future : 0 < v.1) (z : ℝ) (i : z ∈ Icc 0 T) :
    let E := c.stress (source g (1,e) (0,a) s)
    (Real.sqrt (E z))⁻¹ = (Real.sqrt (E 0))⁻¹ - 3*s*z := by
  let A := model g (1,e) unit
  let C := g.tensor (1,e) v/A.rate x
  have hx : x ∈ A.region := by simpa only [c.start] using (r 0 (left_mem_Icc.mpr
    (i.1.trans i.2))).1
  have pos : 0 < C := div_pos (future_pos p.ee time future) (A.positive _ hx)
  have val (t) (h : t ∈ Icc 0 T) :
      (Real.sqrt (c.stress (source g (1,e) (0,a) s) t))⁻¹ =
        ((A.rate (c.pos t))⁻¹)^3 / C := by
    have m := (model_test p unit).later (gradient unit g (1,e)) two_ne_zero r t h
    rw [← model_light g _ _ unit,m]
    change (Real.sqrt (C^2*A.rate (c.pos t)^6))⁻¹ = _
    rw [show C^2*A.rate (c.pos t)^6 = (C*A.rate (c.pos t)^3)^2 by ring,
      Real.sqrt_sq (mul_pos pos (pow_pos (A.positive _ (r t h).1) _)).le]
    simp [div_eq_mul_inv,mul_comm]
  dsimp only
  rw [val z i,val 0 (left_mem_Icc.mpr (i.1.trans i.2)),c.start,cube r z i]
  change (_ - 3*s*C*z)/C = _/C - 3*s*z
  have n := pos.ne'
  field_simp
  ring

end
end Radar.Radiation
