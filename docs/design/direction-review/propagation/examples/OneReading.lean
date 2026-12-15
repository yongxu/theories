import MaxwellObserverLaw
import ReadingDimension

/-! A converse in arbitrary finite dimension. If every null
direction has the Maxwell curvature response, a single unit
timelike reading supplies the missing scalar. The coefficient in
that reading can be obtained independently by timed delivery. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology Set LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}


variable [FiniteDimensional ℝ V]
  {A Y : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {κ Λ : ℝ}

def RayBalance (g : Metric V) (Y A : Op) (κ : ℝ) :=
  ∀ z : V, g.tensor (Y (‖z‖,z)) (‖z‖,z) = κ * electricSq g A (‖z‖,z)

def UnitBalance (g : Metric V) (Y A : Op) (κ Λ : ℝ) (u : W) (n : ℕ) :=
  ((n : ℝ)-4)*(g.tensor (Y u) u - κ * electricSq g A u) =
    2*(Λ-g.tensor (Y u) u + κ * stress g A u u)

omit [FiniteDimensional ℝ V] in
theorem RayBalance.shift (r : RayBalance g Y A κ)
    (sym : ∀ v w, g.tensor (Y v) w = g.tensor (Y w) v) (h : Skew g A)
    (t : g.tensor u u = 1) :
    Y = κ • A.comp A + (g.tensor (Y u) u - κ * electricSq g A u) • LinearMap.id := by
  let Q := g.tensor.comp Y - κ • g.tensor.comp (A.comp A)
  have eq (v w : W) : Q v w = g.tensor (Y v) w - κ * (-g.tensor (A v) (A w)) := by
    simp only [Q,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.comp_apply,h (A v)]
  have z (v w : W) : Q v w = Q w v := by
    rw [eq,eq,sym v w,g.tensor_symm (A v) (A w)]
  have zero (z : V) : Q (‖z‖,z) (‖z‖,z) = 0 := by
    rw [eq,r z,electricSq,sub_self]
  let c := Q (1,0) (1,0)
  have f (v w : W) : Q v w = c * g.tensor v w :=
    LinearMap.congr_fun (LinearMap.congr_fun (g.null_determines Q z zero) v) w
  have a : g.tensor (Y u) u - κ * electricSq g A u = c := by
    have k := f u u
    rw [eq,t,mul_one] at k
    exact k
  rw [a]
  apply LinearMap.ext
  intro v
  apply g.nondegenerate
  intro w
  have e := f v w
  rw [eq] at e
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.id_apply,map_add,map_smul,smul_eq_mul,h (A v)]
  linarith

theorem complete_local (sym : ∀ v w, g.tensor (Y v) w = g.tensor (Y w) v)
    (h : Skew g A) (t : g.tensor u u = 1) :
    LocalLaw g Y A κ Λ ↔
    RayBalance g Y A κ ∧ UnitBalance g Y A κ Λ u (Module.finrank ℝ (W)) := by
  refine ⟨fun p => ⟨fun z => p.force h (g.null z),p.reading h t⟩,?_⟩
  rintro ⟨r,s⟩ v w
  have shift := r.shift sym h t
  rw [UnitBalance,stress_apply h,t,mul_one] at s
  have a := congrArg (trace ℝ (W)) shift
  simp only [map_add,map_smul,trace_id,smul_eq_mul] at a
  have b := congrArg (fun E : (Op) => g.tensor (E v) w) shift
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.id_apply,map_add,map_smul,smul_eq_mul,h (A v)] at b
  rw [stress_apply h]
  unfold electricSq at a b s
  linear_combination b - (g.tensor v w / 2)*a - (g.tensor v w / 2)*s

open CausalCuts LocalFrame

theorem timed_balance {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : LocalFrame X (ℝ × V)} {P : X → ℝ → X} {y : X} {a b : ℝ} {n : ℕ}
    (i : y ∈ F.region) (s : F.Tight g) (c : ClockBounds (F.Reaches g) P y a b)
    (d : ClockExact (F.Reaches g) P y n)
    (sym : ∀ v w, g.tensor (Y v) w = g.tensor (Y w) v)
    (h : Skew g A) (t : g.tensor u u = 1) :
    LocalLaw g Y A κ Λ ↔ RayBalance g Y A κ ∧ UnitBalance g Y A κ Λ u n := by
  have e := ((s.count i c n).mp d).2
  rw [complete_local sym h t,Module.finrank_prod,Module.finrank_self,e,Nat.add_comm]

end
end Radar.Maxwell
