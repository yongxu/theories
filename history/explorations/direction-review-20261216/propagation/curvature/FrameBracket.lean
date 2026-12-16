import Derivations

/-! The anholonomy of a frame satisfies a differential Jacobi
identity. It follows by commuting actual second derivatives. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (F : LocalFrame U E) {x : U}

def changeBracket (x : U) (u v w : E) :=
  F.D u (fun y => F.bracket y v w) x + F.bracket x u (F.bracket x v w)

theorem change_eq (h : x ∈ F.region) (u v w : E) :
    F.vec x (F.changeBracket x u v w) =
      F.D u (F.D v F.vec) x w - F.D u (F.D w F.vec) x v -
        F.D (F.bracket x v w) F.vec x u := by
  have a : ContDiffAt ℝ ∞ F.vec x := F.smooth _ h
  have b := F.smooth_D h v a
  have c := F.smooth_D h w a
  have eq := F.D_apply a (F.smooth_bracket h v w) u
  simp only [F.bracket_eq] at eq
  rw [F.D_sub (b.clm_apply contDiffAt_const) (c.clm_apply contDiffAt_const),
    F.D_fixed b,F.D_fixed c] at eq
  rw [changeBracket,map_add,F.bracket_eq,eq]
  abel

theorem jacobi (h : x ∈ F.region) (u v w : E) :
    F.changeBracket x u v w + F.changeBracket x v w u + F.changeBracket x w u v = 0 := by
  have a : ContDiffAt ℝ ∞ F.vec x := F.smooth _ h
  apply (F.move x).injective
  change F.vec x _ = F.vec x _
  rw [map_add,map_add,map_zero,F.change_eq h,F.change_eq h,F.change_eq h,
    ← F.commutator h a,← F.commutator h a,← F.commutator h a]
  simp only [ContinuousLinearMap.sub_apply]
  abel

theorem bracket_add (x : U) (u v w : E) :
    F.bracket x (u+v) w = F.bracket x u w + F.bracket x v w := by
  simp only [bracket,D,map_add,ContinuousLinearMap.add_apply,map_sub]
  abel

theorem bracket_smul (x : U) (r : ℝ) (u v : E) :
    F.bracket x (r • u) v = r • F.bracket x u v := by
  simp only [bracket,D,map_smul,ContinuousLinearMap.smul_apply,map_sub,smul_sub]

theorem bracket_add_right (x : U) (u v w : E) :
    F.bracket x u (v+w) = F.bracket x u v + F.bracket x u w := by
  rw [F.bracket_skew,F.bracket_add,F.bracket_skew x u v,F.bracket_skew x u w,neg_add]

theorem bracket_smul_right (x : U) (r : ℝ) (u v : E) :
    F.bracket x u (r • v) = r • F.bracket x u v := by
  rw [F.bracket_skew,F.bracket_smul,F.bracket_skew x u v,smul_neg]

end
end Radar.LocalFrame
