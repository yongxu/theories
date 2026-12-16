import SlabWindow

/-! A straight segment of light inside the actual slab.
The phase along the segment need not be affine for its
Lorentz metric. Verify the null geodesic equation up to a
multiple of the tangent at every point of the segment. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {s r z t w : ℝ}
  (p : g.Basis3 e a b) (d : s^2 = 1)
local notation "K" => ((1,e) : ℝ × V)
local notation "A" => ((0,a) : ℝ × V)

variable [FiniteDimensional ℝ V] {x y : ℝ × V}

def beamPath (x y : W) (t : ℝ) := x + t • (y-x)
def beamSpeed (g : Metric V) (e : V) (s : ℝ) (x y : W) (t : ℝ) :=
  factor g (1,e) s (beamPath x y t) • (y-x)

def Direct (p : g.Basis3 e a b) (d : s^2 = 1) (x y : W) :=
  let F := (model g (1,e) d).frame
  let c := beamPath x y
  let v := beamSpeed g e s x y
  c 0 = x ∧ c 1 = y ∧ ∀ t ∈ Icc (0:ℝ) 1,
    c t ∈ F.region ∧ HasDerivAt c (F.vec (c t) (v t)) t ∧
    g.tensor (v t) (v t) = 0 ∧ 0 < (v t).1 ∧
    ∃ bnd : ℝ, HasDerivAt v (bnd • v t - F.omega p (c t) (v t) (v t)) t

theorem ray (i : x ∈ interval g K) (j : y ∈ interval g K)
    (o : 0 < (y-x).1) (l : g.tensor (y-x) (y-x) = 0) : Direct p d x y := by
  let c := beamPath x y
  let v := beamSpeed g e s x y
  have z (t) : HasDerivAt c (y-x) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have w : Convex ℝ (model g K d).region :=
    (convex_halfSpace_gt (𝕜 := ℝ) (g.tensor K).isLinear _).inter
      (convex_halfSpace_lt (𝕜 := ℝ) (g.tensor K).isLinear _)
  refine ⟨by simp [beamPath],by simp [beamPath],fun t m => ?_⟩
  have h : c t ∈ interval g K := w.add_smul_sub_mem i j m
  have b := factor_pos d h
  have n : g.tensor (v t) (v t) = 0 := by
    simp only [v,beamSpeed,map_smul,LinearMap.smul_apply,l,smul_zero]
  refine ⟨h,?_,n,?_,?_⟩
  · rw [(model g K d).vec h]
    change HasDerivAt c ((factor g K s (c t))⁻¹ • factor g K s (c t) • (y-x)) t
    rw [inv_smul_smul₀ b.ne']
    exact z t
  · exact mul_pos b o
  have f : HasDerivAt (fun w => factor g K s (c w)) (-(s*g.tensor K (y-x))) t :=
    (((g.tensor K).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (z t)).const_mul s).const_sub 1
  refine ⟨-(s*g.tensor K (y-x))/factor g K s (c t) -
    g.tensor (B g K d (c t)) (v t),?_⟩
  change HasDerivAt v (_ - (model g K d).frame.omega p (c t) (v t) (v t)) t
  rw [(gradient d g K).omega p h,n,zero_smul,zero_sub,sub_neg_eq_add,sub_smul,sub_add_cancel]
  change HasDerivAt v (_ • factor g K s (c t) • (y-x)) t
  rw [smul_smul,div_mul_cancel₀ _ b.ne']
  exact f.smul_const _

theorem Direct.reaches (r : Direct p d x y) :
    (model g K d).frame.Reaches g x y := by
  obtain ⟨m,n,k⟩ := r
  have q : (model g K d).frame.Reaches g (beamPath x y 0) (beamPath x y 1) := by
    refine .segment _ (fun t => (model g K d).frame.vec (beamPath x y t)
      (beamSpeed g e s x y t)) (fun t j => (k t j).1) (fun t j => (k t j).2.1) ?_
    intro t j
    obtain ⟨_,_,l,o,_⟩ := k t j
    rw [LocalFrame.causal_iff,LocalFrame.retract]
    exact (g.future_iff _).mpr ⟨o.le,l.ge⟩
  rwa [m,n] at q

end
end Radar.Radiation.Signal
