import CommonSlice

/-! Can the field give a probe access to an initially hidden
direction? Allow arbitrary time-dependent charge and steering
in the accessible directions. The hidden speed is conserved
directly by the equation of motion, with no uniqueness oracle. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

structure Motion (M : Model U V) (I : Set ℝ) (e : ℝ → ℝ) (a : ℝ → (W))
    (c : ℝ → U) (v : ℝ → (W)) : Prop where
  inside : ∀ t ∈ I, c t ∈ M.frame.region
  moves : ∀ t ∈ I, HasDerivAt c (M.frame.vec (c t) (v t)) t
  force : ∀ t ∈ I, HasDerivAt v
    (a t + e t • M.field (c t) (v t) - M.Ω (c t) (v t) (v t)) t

variable {I : Set ℝ} {t s : ℝ}

theorem unchanged {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (o : IsOpen I) (j : IsPreconnected I)
    {w : ℝ → T} (d : ∀ t ∈ I, HasDerivAt w 0 t) (i : t ∈ I) (k : s ∈ I) :
    w t = w s :=
  o.is_const_of_deriv_eq_zero j (fun y b => (d y b).differentiableAt.differentiableWithinAt)
    (fun {_} b => (d _ b).deriv) i k

theorem turning_speed {w : ℝ → Plane} {d : ℝ}
    (p : HasDerivAt w (d • J (w t)) t) : HasDerivAt (fun r => dot (w r) (w r)) 0 t := by
  have a := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t p
  have b := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t p
  convert (a.mul a).add (b.mul b) using 1
  simp [rotate]
  ring

namespace Split
variable (P : Split g h) (M : Model U V) (μ B : ℝ)
  {e : ℝ → ℝ} {a : ℝ → ℝ × V} {c : ℝ → U × Plane} {v : ℝ → ℝ × Z}

theorem hidden_velocity (p : Motion (P.extend M μ B) I e (P.keep ∘ a) c v)
    (i : t ∈ I) :
    HasDerivAt (P.side ∘ v) ((e t*B - μ/2*area (c t).2 (P.side (v t))) •
      J (P.side (v t))) t := by
  let hidden := (ContinuousLinearMap.snd ℝ (W) Plane).comp P.read.toContinuousLinearMap
  have d := hidden.hasFDerivAt.comp_hasDerivAt t (p.force t i)
  have eq (u : L) : hidden u = P.side u := rfl
  rw [map_sub,map_add,map_smul,eq,eq,eq] at d
  simpa only [Function.comp_apply,extend,keep,addFlux,P.block_apply,P.side_both,
    LinearMap.smul_apply,turn,zero_add,smul_smul,sub_smul] using d

theorem confined (p : Motion (P.extend M μ B) I e (P.keep ∘ a) c v)
    (o : IsOpen I) (j : IsPreconnected I) (k : s ∈ I)
    (f : P.side (v s) = 0) (i : t ∈ I) :
    P.side (v t) = 0 ∧ (c t).2 = (c s).2 := by
  have m (r) (u : r ∈ I) : P.side (v r) = 0 := by
    have d := unchanged o j
      (fun y n => turning_speed (P.hidden_velocity M μ B p n)) u k
    change dot (P.side (v r)) (P.side (v r)) = dot (P.side (v s)) (P.side (v s)) at d
    rw [f] at d
    simp only [dot,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero] at d
    apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;>
      nlinarith [sq_nonneg (P.side (v r)).1,sq_nonneg (P.side (v r)).2]
  refine ⟨m t i,unchanged o j (w := fun r => (c r).2) ?_ i k⟩
  intro r u
  have d := (ContinuousLinearMap.snd ℝ U Plane).hasFDerivAt.comp_hasDerivAt r (p.moves r u)
  change HasDerivAt (fun y => (c y).2) ((cap μ).vec (c r).2 (P.side (v r))) r at d
  rwa [m r u,map_zero] at d

theorem projected_motion (p : Motion (P.extend M μ B) I e (P.keep ∘ a) c v) :
    Motion M I e a (Prod.fst ∘ c) (P.base ∘ v) := by
  refine ⟨fun _ i => (p.inside _ i).1,fun t i => ?_,fun t i => ?_⟩
  · exact (ContinuousLinearMap.fst ℝ U Plane).hasFDerivAt.comp_hasDerivAt t (p.moves t i)
  let visible := (ContinuousLinearMap.fst ℝ (W) Plane).comp P.read.toContinuousLinearMap
  have d := visible.hasFDerivAt.comp_hasDerivAt t (p.force t i)
  have eq (u : L) : visible u = P.base u := rfl
  rw [map_sub,map_add,map_smul,eq,eq,eq] at d
  simpa only [Function.comp_apply,extend,keep,addFlux,P.block_apply,P.base_both] using d

end Split
end
end Radar.Optics.Extra
