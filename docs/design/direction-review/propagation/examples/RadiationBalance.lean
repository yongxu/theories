import IlluminatedLaw
import TwoReadings

/-! An input expressed entirely as vanishing leading heat gaps
along nine light directions. Conservation and the zero cosmological
term now follow, as does the two-reading criterion. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

open Horizon

theorem light_smooth (A : Ruler (ℝ × V)) (p : g.Basis3 e a b) :
    (A.frame.patch p).Smooth (light A g (1,e) (0,a)) := by
  haveI := p.finite
  intro y h u v
  simp only [light_value (beam_axes p.ee p.ea p.aa),LinearMap.smul_apply,smul_eq_mul]
  exact ((((A.smooth y h).differentiableAt (by simp)).pow 4).mul_const _)

theorem light_live (A : Ruler (ℝ × V)) (p : g.Basis3 e a b) (h : x ∈ A.region) :
    0 < light A g (1,e) (0,a) x O O ∧ field g (1,e) (0,a) x ≠ 0 := by
  haveI := p.finite
  have val : light A g (1,e) (0,a) x O O = A.rate x^4 := by
    simp [light_value (beam_axes p.ee p.ea p.aa),flux_apply,Metric.tensor_apply]
  have pos := val.symm ▸ pow_pos (A.positive _ h) 4
  refine ⟨pos,fun z => ?_⟩
  change Maxwell.polar g (1,e) (0,a) = 0 at z
  simp [light,z,stress] at pos

theorem Illuminated.conserved (t : Illuminated A p j) (nz : j ≠ 0) :
    (A.frame.patch p).Conserved e a b (light A g (1,e) (0,a)) :=
  (A.frame.patch p).must_conserve p (A.frame.ricci_differentiable p) (light_smooth A p)
    (A.frame.contracted_bianchi p) (mul_ne_zero two_ne_zero nz) (t.law nz)

theorem Illuminated.unique (t : Illuminated A p j) (nz : j ≠ 0) (live : A.region.Nonempty)
    (Λ : ℝ) :
    (A.frame.patch p).Einstein e a b (A.frame.ricci p) (light A g (1,e) (0,a)) (2*j) Λ ↔
    Λ = 0 := by
  refine ⟨fun l => (A.frame.patch p).unique_constant live l (t.law nz),?_⟩
  rintro rfl
  exact t.law nz

def Balanced (A : Ruler (ℝ × V)) (p : g.Basis3 e a b) (K : Constants) :=
  ∀ y ∈ A.region, ∀ i : Fin 9,
    ∃ (P : A.frame.Bundle p y (Metric.rays e a b i)) (c : ℝ) (t : ℕ → ℝ),
    0 < c ∧ Tendsto t atTop (𝓝[<] (0:ℝ)) ∧
      Tendsto (fun n => P.gap (light A g (1,e) (0,a)) c K (t n)) atTop (𝓝 0)

theorem balance_iff (A : Ruler (ℝ × V)) (p : g.Basis3 e a b) (K : Constants) :
    Balanced A p K ↔ Illuminated A p (K.coupling/2) := by
  rw [Illuminated,mul_div_cancel₀ _ two_ne_zero]
  have m (y) (h : y ∈ A.region) (i) := LocalFrame.exists_gap_iff K (light_smooth A p)
    h (p.lightlike i).1 (p.lightlike i).2
  exact ⟨fun t y h i => (m y h i).mp (t y h i),fun t y h i => (m y h i).mpr (t y h i)⟩

theorem two_energies {K : Constants} {v : ℝ × V} {T : ℝ}
    {c : A.frame.FreeFall p x v} {q : H.frame.FreeFall p x v}
    (left : Balanced A p K) (right : Balanced H p K) (region : H.region = A.region)
    (time : g.tensor v v = 1) (future : 0 < v.1)
    (z : 0 < T) (f : Runs c T) (h : Runs q T) :
    Match c q 0 ∧ Match c q T ↔ EqOn A.rate H.rate A.region :=
  exact_pair ((balance_iff A p K).mp left) ((balance_iff H p K).mp right)
    (half_pos K.positive) region time future z f h

theorem model_test [FiniteDimensional ℝ V] (p : g.Basis3 e a b) (unit : s^2 = 1) :
    Illuminated (model g (1,e) unit) p 2 := by
  rw [Illuminated,model_light g _ _ unit,show (2:ℝ)*2 = 4 by norm_num]
  exact ((model g (1,e) unit).frame.patch p).gives_nine p (coupled p unit)

end
end Radar.Radiation
