import Measurements

/-! Quantitative distinction after the same first reading.
The last reading can be reported as an interval for the unique
positive sixth root of E(0)/E(T). -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable {y v w : ℝ × V} {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p y w} {T : ℝ}

def LengthReading (first last u : ℝ) := 0 < u ∧ u^6 * last = first

theorem infer (left : Illuminated A p j) (nz : j ≠ 0) (r : Session c T) (u : ℝ) :
    LengthReading (signal c 0) (signal c T) u ↔ u = (ratio c T)⁻¹ := by
  have i := right_mem_Icc.mpr r.duration.le
  have live := (r.sample left nz).positive T i
  have d : ((ratio c T)⁻¹)^6 * signal c T = signal c 0 := by
    rw [at_launch,r.reading left nz T i]
    have n := live.ne'
    field_simp
  refine ⟨fun t => ?_,fun h => h.symm ▸ And.intro (inv_pos.mpr live) d⟩
  have pos : 0 < signal c T := by
    rw [r.reading left nz T i]
    exact mul_pos (pow_pos r.light _) (pow_pos live _)
  exact (pow_left_inj₀ t.1.le (inv_pos.mpr live).le (by decide : 6 ≠ 0)).mp
    (mul_right_cancel₀ pos.ne' (t.2.trans d.symm))

theorem reading_error {u l : ℝ} (left : Illuminated A p j) (right : Illuminated H p j)
    (gravity : 0 < j) (r : Session c T) (s : Session q T)
    (first : signal c 0 = signal q 0)
    (a₀ : LengthReading (signal c 0) (signal c T) u)
    (b₀ : LengthReading (signal q 0) (signal q T) l) :
    T * Real.sqrt (signal c 0) * |mark H e a b y - mark A e a b x| ≤ |u-l| := by
  have h := r.sample left gravity.ne'
  have i := s.sample right gravity.ne'
  rw [← (r.compare s).mp first] at i
  have z := slope_error r.duration r.light gravity.le h i (r.one.trans s.one.symm)
  rw [change,change,c.start,q.start] at z
  rw [(infer left gravity.ne' r _).mp a₀,(infer right gravity.ne' s _).mp b₀,
    at_launch,Real.sqrt_sq r.light.le]
  exact z

end
end Radar.Radiation
