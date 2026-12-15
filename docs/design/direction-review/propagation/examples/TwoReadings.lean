import Measurements

/-! For a shared coordinate description with matched observer
labels, the equivalence of records specializes to equality of
the full scale on the given connected region. -/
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

theorem known_origin {q : H.frame.FreeFall p x v} (left : Illuminated A p j)
    (right : Illuminated H p j) (gravity : 0 < j) (region : H.region = A.region)
    (r : Session c T) (s : Session q T) :
    SameStart c q ↔ EqOn A.rate H.rate A.region := by
  have first := A.positive _ r.start
  have second := H.positive _ s.start
  constructor
  · rintro ⟨α,β⟩
    have atStart := mul_left_cancel₀ (future_pos p.ee r.time r.future).ne'
      (show g.tensor (1,e) v * A.rate x ^ 2 = g.tensor (1,e) v * H.rate x ^ 2 from α)
    have eq := (sq_eq_sq₀ first.le second.le).mp atStart
    rw [mark,mark,← eq,div_left_inj' (pow_ne_zero 2 first.ne')] at β
    exact left.same_state (A.gradient p) gravity.ne' right (H.gradient p) region r.start eq β
  intro same
  have l : A.rate =ᶠ[𝓝 x] H.rate := by
    filter_upwards [A.opened.mem_nhds r.start] with y i using same i
  exact ⟨by rw [strength,strength,same r.start],
    by rw [mark,mark,Ruler.grad,Ruler.grad,l.fderiv_eq,same r.start]⟩

theorem exact_pair {q : H.frame.FreeFall p x v} (left : Illuminated A p j)
    (right : Illuminated H p j) (gravity : 0 < j) (region : H.region = A.region)
    (time : g.tensor v v = 1) (future : 0 < v.1)
    (z : 0 < T) (f : Runs c T) (h : Runs q T) :
    Match c q 0 ∧ Match c q T ↔ EqOn A.rate H.rate A.region := by
  have r := Session.mk time future z f
  have s := Session.mk time future z h
  exact (endpoints left right gravity r s).trans (known_origin left right gravity region r s)

theorem can_compare (p : g.Basis3 e a b) (region : H.region = A.region)
    (h : x ∈ A.region) (v : W) :
    ∃ (c : A.frame.FreeFall p x v) (q : H.frame.FreeFall p x v),
      ∀ᶠ T in 𝓝[>] (0:ℝ), Runs c T ∧ Runs q T := by
  have y : x ∈ H.region := by rwa [region]
  obtain ⟨c⟩ := A.frame.free_fall p h v
  obtain ⟨q⟩ := H.frame.free_fall p y v
  exact ⟨c,q,(short h c).and (short y q)⟩

end
end Radar.Radiation
