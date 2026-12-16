import QuadraticGap

/-! Coordinate acceleration contains the moving frame and
the connection. Both contributions cancel when we compare
a charged and a neutral probe with the same initial speed. -/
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

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

structure Jet (c : ℝ → U) (x v a : U) : Prop where
  starts : c 0 = x
  data : ∃ d, d 0 = v ∧ (∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt c (d t) t) ∧ HasDerivAt d a 0

namespace Jet
variable {c j : ℝ → U} {v a w : U}
  {σ : ℝ → ℝ} {k z : ℝ}

theorem slope (y : Jet c x v a) : HasDerivAt c v 0 := by
  obtain ⟨_,e,i,_⟩ := y.data
  exact e ▸ i.self_of_nhds

theorem tend (y : Jet c x v a) : Tendsto c (𝓝[>] 0) (𝓝 x) := by
  rw [← y.starts]
  exact y.slope.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

theorem clock (y : Jet c x v a) (f : Jet σ 0 k z) :
    Jet (c ∘ σ) x (k • v) (z • v + k^2 • a) := by
  obtain ⟨d,h,i,t⟩ := y.data
  obtain ⟨d',h',i',t'⟩ := f.data
  have n : Tendsto σ (𝓝 0) (𝓝 0) := by simpa only [f.starts] using f.slope.continuousAt.tendsto
  refine ⟨by simp only [Function.comp_apply,f.starts,y.starts],
    fun r => d' r • (d (σ r)),by simp only [h',f.starts,h],?_,?_⟩
  · filter_upwards [n.eventually i,i'] with r u w using u.scomp r w
  have m : HasDerivAt d a (σ 0) := f.starts.symm ▸ t
  simpa only [Function.comp_apply,h',f.starts,h,smul_smul,sq,add_comm] using t'.smul (m.scomp 0 f.slope)

def offset (b t : ℝ) := t + b*t^2

theorem shift (b : ℝ) : Jet (offset b) 0 1 (2*b) := by
  refine ⟨by simp [offset],fun t => 1 + 2*b*t,by simp,Eventually.of_forall fun t => ?_,?_⟩
  · convert (hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 2).const_mul b) using 1
    simp
    ring
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (2*b)).const_add 1

theorem delayed (y : Jet c x v a) (b : ℝ) :
    Jet (c ∘ offset b) x v ((2*b) • v + a) := by
  simpa using y.clock (shift b)

theorem apart [FiniteDimensional ℝ U] (y : Jet c x v a) (l : Jet j x v w) :
    Tendsto (fun t => (t^2)⁻¹ • (c t - j t)) (𝓝[>] (0:ℝ))
      (𝓝 ((1/2:ℝ) • (a-w))) := by
  obtain ⟨d,h,i,t⟩ := y.data
  obtain ⟨D,H,I,T⟩ := l.data
  exact gap (f := fun t => c t - j t) (d := fun t => d t - D t)
    (by simp only [y.starts,l.starts,sub_self]) (by simp only [h,H,sub_self])
    ((i.and I).mono fun _ m => m.1.sub m.2) (t.sub T)

theorem forward (p : Jet σ 0 k z) (a : 0 < k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ t := by
  have w := p.slope.tendsto_slope_zero_right
  simp only [zero_add,p.starts,sub_zero,smul_eq_mul] at w
  filter_upwards [w.eventually (lt_mem_nhds a),self_mem_nhdsWithin] with t s h
  exact pos_of_mul_pos_right s (inv_pos.mpr (show 0 < t from h)).le

end Jet

def drift (M : Model U V) (x : U) (u : W) (e : ℝ) :=
  let v := M.frame.vec x u
  fderiv ℝ M.frame.vec x v u + M.frame.vec x (e • M.field x u - M.Ω x u u)

theorem Probe.jet (p : M.Probe x u e) :
    Jet p.path x (M.frame.vec x u) (M.drift x u e) := by
  have i := p.moves.inside 0 p.now
  have j := p.moves.moves 0 p.now
  have m := p.moves.force 0 p.now
  have a : DifferentiableAt ℝ M.frame.vec (p.path 0) :=
    (M.frame.smooth _ i).differentiableAt (by simp)
  refine ⟨p.start,fun t => M.frame.vec (p.path t) (p.speed t),by simp only [p.start,p.initial],
    p.opened.eventually_mem p.now |>.mono (fun _ r => p.moves.moves _ r),?_⟩
  have z := (a.hasFDerivAt.comp_hasDerivAt 0 j).clm_apply m
  simpa only [drift,Function.comp_apply,p.start,p.initial,Pi.zero_apply,zero_add,add_comm] using z

end Model
end
end Radar.Optics.Extra
