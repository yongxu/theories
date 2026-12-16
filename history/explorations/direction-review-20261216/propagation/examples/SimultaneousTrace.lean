import ResidualTrace

/-! Compare all constant trace coefficients and couplings.
A different field invariant at two events leaves exactly one
family of equations on these data, including the singular case. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace TraceChoice
open Source
variable {A Y : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {κ α β Λ t : ℝ}

local notation "O" => ((1,0) : ℝ × V)
local notation "D" => (Module.finrank ℝ (ℝ × V) : ℝ)

variable [FiniteDimensional ℝ V]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z y : U}
  {Γ : U → (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {H R : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

omit [FiniteDimensional ℝ V] in
private theorem difference {β' Λ' : ℝ}
    (h : error Y A κ α β Λ = 0) (f : error Y A κ α β' Λ' = 0) :
    Λ - Λ' + κ*(β-β') * trace ℝ (W) (A.comp A) = 0 := by
  have b := congrArg (fun B : (Op) => (B O).1) (h.trans f.symm)
  simp only [error,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.id_apply,
    Prod.fst_add,Prod.smul_fst,smul_eq_mul] at b
  linarith only [b]

theorem exhaustive (l : ∀ p ∈ F.region, Levi F g p (Γ p))
    (m : ∀ p ∈ F.region, Vacuum F (Γ p) g p H)
    (i : z ∈ F.region) (j : y ∈ F.region) (o : invariant H z ≠ invariant H y)
    (k : κ ≠ 0) (h : ∀ p ∈ F.region, LocalLaw g (R p) (H p) κ Λ)
    (c α β a : ℝ) :
    (∀ p ∈ F.region, error (R p) (H p) c α β a = 0) ↔
      c = κ ∧ ∃ t : ℝ, α = left D t ∧ β = right D t ∧ a = scale D t * Λ := by
  have r (t : ℝ) (p : U) (u : p ∈ F.region) :
      error (R p) (H p) κ (left D t) (right D t) (scale D t * Λ) = 0 := by
    rw [transform,normalized.mp (h p u)]
    simp [adjust]
  constructor
  · intro f
    obtain ⟨u,_,v,_,w⟩ := read_coupling l m i j o
    have e : c = κ :=
      (w R c (fun p b => on_null (f p b) (m p b).1)).trans
        (w R κ (fun p b n => (h p b).force (m p b).1 (g.null n))).symm
    subst c
    have n : 2 < D := by
      rw [Module.finrank_prod,Module.finrank_self]
      have t := space_lower l m i j o
      exact_mod_cast show 2 < 1 + Module.finrank ℝ V by omega
    let t := (α - 1/2)/(D/2 - 1)
    have a1 : α = left D t := by
      unfold left t
      rw [div_mul_cancel₀ _ (by linarith : D/2 - 1 ≠ 0)]
      ring
    rw [a1] at f
    have e₁ := difference (f z i) (r t z i)
    have e₂ := difference (f y j) (r t y j)
    have d : (β - right D t) * (κ * (invariant H z - invariant H y)) = 0 := by
      unfold invariant square
      linear_combination e₁ - e₂
    have b := sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right
      (mul_ne_zero k (sub_ne_zero.mpr o)))
    rw [b,sub_self,mul_zero,zero_mul,add_zero] at e₁
    exact ⟨rfl,t,a1,b,sub_eq_zero.mp e₁⟩
  rintro ⟨rfl,t,rfl,rfl,rfl⟩
  exact r t

/-- Start even with just one successful member of the trial family.
No normalized equation is assumed here. -/
theorem from_trial {r : g.Resolution} (h : Raised F r R)
    (l : ∀ p ∈ F.region, Levi F g p (Γ p))
    (m : ∀ p ∈ F.region, Vacuum F (Γ p) g p H)
    (i : z ∈ F.region) (j : y ∈ F.region) (o : invariant H z ≠ invariant H y)
    (k : κ ≠ 0) (d : ∀ p ∈ F.region, error (R p) (H p) κ α β Λ = 0) :
    ∃ b, (∀ p ∈ F.region, LocalLaw g (R p) (H p) κ b) ∧
      ∀ c a u f : ℝ, (∀ p ∈ F.region, error (R p) (H p) c a u f = 0) ↔
        c = κ ∧ ∃ t : ℝ, a = left D t ∧ u = right D t ∧ f = scale D t * b := by
  obtain ⟨b,v⟩ := (h.equation l m κ).mp (fun p u => on_null (d p u) (m p u).1)
  exact ⟨b,v,exhaustive l m i j o k v⟩

theorem singular {r : g.Resolution} (h : Raised F r R)
    (l : ∀ p ∈ F.region, Levi F g p (Γ p))
    (m : ∀ p ∈ F.region, Vacuum F (Γ p) g p H)
    (s : scale D t = 0) :
    (∀ p ∈ F.region, error (R p) (H p) κ (left D t) (right D t) 0 = 0) ↔
      ∃ b, ∀ p ∈ F.region, LocalLaw g (R p) (H p) κ b := by
  constructor
  · intro a
    exact (h.equation l m κ).mp (fun p u => on_null (a p u) (m p u).1)
  rintro ⟨b,d⟩ p u
  have e := transform (R p) (H p) κ b t
  rw [s,zero_mul,normalized.mp (d p u)] at e
  simpa [adjust] using e

omit [FiniteDimensional ℝ V] in
theorem misses_constant (s : scale D t = 0) :
    error (0 : Op) 0 κ (left D t) (right D t) (scale D t * 1) = 0 ∧
      ¬ LocalLaw g 0 0 κ 1 := by
  constructor
  · simp [error,s]
  intro a
  have z := a O O
  simp [stress,Metric.tensor_apply] at z

end TraceChoice
end
end Radar.Optics
