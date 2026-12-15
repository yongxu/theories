import HiddenBalance

/-! Two distinct events on a single ray. No affine separation
or radius is passed to the test. An auxiliary derivative proof
uses the affine parameter and then eliminates it. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

variable {y : ℝ × V}

def Next (S : Sheet g) (x y : W) := ∃ t : ℝ, 0 < t ∧ y = x + t • S.k

omit [FiniteDimensional ℝ V] in
theorem Next.grows (h : S.Next x y) : S.β x < S.β y := by
  obtain ⟨t,p,rfl⟩ := h
  rw [map_add,map_smul,S.lk,smul_eq_mul,mul_one]
  exact lt_add_of_pos_right _ p

omit [FiniteDimensional ℝ V] in
theorem Next.inside (h : S.Next x y) (i : x ∈ S.zone) : y ∈ S.zone :=
  lt_trans (show 0 < S.β x from i) h.grows

theorem vector_k (S : Sheet g) (m : Potential) (i : x ∈ S.zone) :
    (S.frame m).vec x S.k = S.k := by simp [S.vec m i,S.kk,S.pk]

theorem Next.constant (m : Potential) (e : S.Next x y) (i : x ∈ S.zone)
    {f : (ℝ × V) → ℝ} (p : ∀ z ∈ S.zone, DifferentiableAt ℝ f z)
    (h : ∀ z ∈ S.zone, (S.frame m).D S.k f z = 0) : f y = f x := by
  obtain ⟨t,r,rfl⟩ := e
  let γ := fun s : ℝ => x+s • S.k
  have l (s : ℝ) (a : s ∈ Icc (0:ℝ) t) : HasDerivAt (f ∘ γ) 0 s := by
    have j : γ s ∈ S.zone := by
      change 0 < S.β (x+s • S.k)
      rw [map_add,map_smul,S.lk,smul_eq_mul,mul_one]
      exact add_pos_of_pos_of_nonneg i a.1
    have b : HasDerivAt γ S.k s := by
      simpa [γ] using (((hasDerivAt_id' s).smul_const S.k).const_add x)
    have c := h _ j
    rw [LocalFrame.D,S.vector_k m j] at c
    exact c ▸ (p _ j).hasFDerivAt.comp_hasDerivAt s b
  obtain ⟨_,_,b⟩ := exists_hasDerivAt_eq_slope (f ∘ γ) (fun _ => 0) r
    (fun s a => (l s a).continuousAt.continuousWithinAt) (fun s a => l s (Ioo_subset_Icc_self a))
  simp only [Function.comp_apply,γ,zero_smul,add_zero,sub_zero] at b
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp b.symm).resolve_right r.ne')

theorem Next.ratio (m : Potential) (e : S.Next x y) (i : x ∈ S.zone)
    {f : (ℝ × V) → ℝ} (p : ∀ z ∈ S.zone, DifferentiableAt ℝ f z)
    (n : ℕ) (h : ∀ z ∈ S.zone, (S.frame m).D S.k f z = -(n:ℝ)*S.δ z*f z) :
    (S.β y/S.β x)^n * f y = f x := by
  have b (z) (j : z ∈ S.zone) : DifferentiableAt ℝ (fun v => S.β v ^ n * f v) z :=
    ((S.beta_smooth.differentiable (by simp) z).pow _).mul (p _ j)
  have v (z) (j : z ∈ S.zone) : (S.frame m).D S.k (fun v => S.β v ^ n * f v) z = 0 := by
    have a := S.point m (S.beta_smooth.differentiable (by simp) z) S.k
    have c := S.point m (p z j) S.k
    have u := S.point m (b z j) S.k
    rw [u.unique ((a.pow n).mul c),S.D_radius m j,h z j]
    have r : 0 < S.β z := j
    cases n with
    | zero => simp
    | succ n =>
      simp only [Pi.pow_apply,zero_smul,add_zero,speed,S.lk,S.kk,mul_zero,sub_zero,δ,Nat.succ_sub_one,pow_succ]
      field_simp
      ring
  have c := e.constant m i b v
  rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero n (show 0 < S.β x from i).ne'),c]
  exact mul_comm _ _

end Sheet
end
end Radar.Optics
