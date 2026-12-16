import CountingLaw
import TraceEstimate

/-! How much of a bright ray can be covered by the signal
plus any whole number of dark trials? The order decides both
strict sides of the cut. No receiver probability enters it. -/
namespace Radar.Carrier
noncomputable section
open LinearMap Module
variable {V P Q : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Metric V} {d n k : ℕ} {ε : ℝ}

open Relay
local notation "W" => (ℝ × V)
variable {u v : V} {f : (ℝ × V) → ℝ} {x y : ℝ × V}

def component (g : Metric V) (u : V) (z : W) :=
  (z.1 + g.dot u z.2)/2

theorem component_bounds (g : Metric V) (a : ‖u‖ = 1) (i : Future x) :
    0 ≤ component g u x ∧ component g u x ≤ x.1 := by
  letI := g.spaceProduct
  have l : |g.dot u x.2| ≤ ‖u‖*‖x.2‖ := abs_real_inner_le_norm u x.2
  rw [a,one_mul] at l
  obtain ⟨p,q⟩ := abs_le.mp (l.trans i)
  unfold component
  constructor <;> linarith

theorem component_ray (a : ‖u‖ = 1) (g : Metric V) (r : ℝ) :
    component g u (r • ray u) = r := by
  simp only [component,ray,Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,g.square,a]
  ring

theorem component_shift (a : ‖u‖ = 1) (g : Metric V) (x : W) (r : ℝ) :
    component g u (x + r • ray (-u)) = component g u x := by
  simp only [component,ray,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    map_add,map_neg,map_smul,smul_eq_mul,g.square,a]
  ring

theorem component_sub (g : Metric V) (u : V) (x y : W) :
    component g u (x-y) = component g u x - component g u y := by
  simp only [component,Prod.fst_sub,Prod.snd_sub,map_sub]
  ring

theorem add_dark (a : ‖u‖ = 1) (h : 0 < component g u x) :
    ∃ j : ℕ, Future (x + (j:ℝ) • ray (-u)) := by
  obtain ⟨j,z⟩ := exists_nat_ge (max (-x.1) (-g.lorentz x x / (4*component g u x)))
  obtain ⟨d,e⟩ := max_le_iff.mp z
  have p := (div_le_iff₀ (show 0 < 4*component g u x by positivity)).mp e
  refine ⟨j,(g.future_iff _).mpr ⟨?_,?_⟩⟩
  · simp only [ray,Prod.fst_add,Prod.smul_fst,smul_eq_mul,mul_one]
    linarith
  have v : g.dot u u = 1 := by rw [g.square,a,one_pow]
  simp only [Metric.lorentz,component,ray,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,map_neg,
    LinearMap.neg_apply,v,g.sym x.2 u] at p ⊢
  linarith only [p]

end
end Radar.Carrier
