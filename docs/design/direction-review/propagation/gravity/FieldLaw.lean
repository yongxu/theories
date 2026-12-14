import NineRays
import MovingFrame

/-! From a scalar residual to ONE constant on the chart. In
particular we never assume that the residual coefficient is a
half-trace plus a constant. -/
namespace Radar.Patch
noncomputable section
open Filter Topology
variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : Metric V}
  (P : Patch U g) {e a b : V} (p : g.Basis3 e a b)

include p in
theorem metric_div {A : Field U V} {f : U → ℝ}
    (equal : ∀ x ∈ P.region, A x = f x • g.tensor)
    {x : U} (h : x ∈ P.region) (df : DifferentiableAt ℝ f x) (w : ℝ × V) :
    P.div e a b A x w = P.along f x w := by
  have eq := congrArg (fun v => P.along f x v) (p.expand_four w)
  simp only [along,map_add,map_smul,smul_eq_mul] at eq
  simp only [div,P.metric_cov equal h df,Metric.tensor_apply,map_zero,LinearMap.zero_apply,
    zero_mul,one_mul,sub_zero,zero_sub,along]
  linarith

def Bianchi (e a b : V) (R : Field U V) :=
  ∀ x ∈ P.region, ∀ w, P.div e a b R x w = P.along (halfTrace e a b R) x w

def Conserved (e a b : V) (T : Field U V) :=
  ∀ x ∈ P.region, ∀ w, P.div e a b T x w = 0

def Einstein (e a b : V) (R T : Field U V) (κ Λ : ℝ) :=
  ∀ x ∈ P.region, R x - halfTrace e a b R x • g.tensor + Λ • g.tensor = κ • T x

def Nine (e a b : V) (R T : Field U V) (κ : ℝ) :=
  ∀ x ∈ P.region, ∀ i, let v := Metric.rays e a b i; R x v v = κ * T x v v

variable {R T : Field U V} {κ : ℝ}

theorem constant_from_gradient {f : U → ℝ}
    (df : ∀ x ∈ P.region, DifferentiableAt ℝ f x)
    (d : ∀ x ∈ P.region, ∀ v, P.along f x v = 0) :
    ∃ c, ∀ x ∈ P.region, f x = c := by
  apply P.opened.exists_is_const_of_fderiv_eq_zero P.connected
    (fun x h => (df x h).differentiableWithinAt)
  intro x h
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (P.frame x).surjective v
  exact d x h w

include p in
theorem from_scalar (r : P.Smooth R) (t : P.Smooth T) (bianchi : P.Bianchi e a b R)
    (conserved : P.Conserved e a b T) {f : U → ℝ}
    (df : ∀ x ∈ P.region, DifferentiableAt ℝ f x)
    (equal : ∀ x ∈ P.region, residual R T κ x = f x • g.tensor) :
    ∃ Λ, P.Einstein e a b R T κ Λ := by
  let q := halfTrace e a b R
  have dq (x) (h : x ∈ P.region) : DifferentiableAt ℝ q x := P.smooth_trace e a b r h
  have d (x) (h : x ∈ P.region) (v : ℝ × V) : P.along (fun y => q y - f y) x v = 0 := by
    have k := P.linear_div e a b κ r t h v
    rw [P.metric_div p equal h (df x h),bianchi x h,conserved x h,mul_zero,sub_zero] at k
    have l := ((dq x h).hasFDerivAt.sub (df x h).hasFDerivAt).fderiv
    have diff : P.along (fun y => q y - f y) x v = P.along q x v - P.along f x v :=
      DFunLike.congr_fun l (P.frame x v)
    exact diff.trans (sub_eq_zero.mpr k.symm)
  obtain ⟨c,hc⟩ := P.constant_from_gradient (f := fun y => q y - f y)
    (fun x h => (dq x h).sub (df x h)) d
  refine ⟨c,fun x h => ?_⟩
  have part : R x - κ • T x = f x • g.tensor := equal x h
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  have val := LinearMap.congr_fun (LinearMap.congr_fun part u) v
  rw [← hc x h]
  simp only [q,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    at val ⊢
  linarith

include p in
theorem from_nine (r : P.Smooth R) (t : P.Smooth T) (bianchi : P.Bianchi e a b R)
    (conserved : P.Conserved e a b T)
    (sym : ∀ x ∈ P.region, ∀ u v, residual R T κ x u v = residual R T κ x v u)
    (light : P.Nine e a b R T κ) : ∃ Λ, P.Einstein e a b R T κ Λ := by
  let f := fun x => residual R T κ x (1,0) (1,0)
  apply P.from_scalar p r t bianchi conserved (f := f)
    (fun x h => P.smooth_residual κ r t x h _ _)
  intro x h
  apply (p.nine _ (sym x h)).mp
  intro i
  exact sub_eq_zero.mpr (light x h i)

include p in
theorem gives_nine {Λ : ℝ} (law : P.Einstein e a b R T κ Λ) :
    P.Nine e a b R T κ := by
  intro x h i
  have q := LinearMap.congr_fun
    (LinearMap.congr_fun (law x h) (Metric.rays e a b i)) (Metric.rays e a b i)
  simpa [(p.lightlike i).2] using q

theorem unique_constant (live : P.region.Nonempty) {Λ Λ' : ℝ}
    (l : P.Einstein e a b R T κ Λ) (r : P.Einstein e a b R T κ Λ') :
    Λ = Λ' := by
  obtain ⟨x,h⟩ := live
  have eq := (l x h).trans (r x h).symm
  have q := LinearMap.congr_fun (LinearMap.congr_fun eq (1,0)) (1,0)
  simpa [g.clock_unit] using q

end
end Radar.Patch
