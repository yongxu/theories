import RoleChannel
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Single-carrier reports from pure states

A meter is a finite family of complex-linear amplitudes whose squared
norms sum to the input squared norm. A second, report-dependent meter
on the output composes to another meter of this type. The lower bound
concerns the full transcript, even if only one final decision is wanted.
The carrier is prepared from a classical situation. No copy operation
on an unknown input is assumed.
-/

namespace RolePointer

open Dao.Analysis.Probability OneSidedReport
open RoleOptions RoleRisk RoleChannel
open scoped InnerProductSpace
noncomputable section

structure Meter (E F Y : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype Y] where
  branch : Y → E →ₗ[ℂ] F
  complete : ∀ x, ∑ y, ‖branch y x‖^2 = ‖x‖^2

variable {E F G Y Z : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [Fintype Y] [Fintype Z]

def follow (M : Meter E F Y) (N : Y → Meter F G Z) : Meter E G (Y × Z) where
  branch yz := ((N yz.1).branch yz.2).comp (M.branch yz.1)
  complete x := by
    rw [Fintype.sum_prod_type]
    simp only [LinearMap.comp_apply,Meter.complete]

def read (M : Meter E F Y) {x : E} (h : ‖x‖ = 1) : FinDist Y where
  w y := ‖M.branch y x‖^2
  nonneg _ := sq_nonneg _
  sumEqOne := by rw [M.complete,h,one_pow]

def project (x : E) : E →ₗ[ℂ] E := (innerₛₗ ℂ x).smulRight x

private theorem normProj {x : E} (hx : ‖x‖ = 1) (u : E) :
    ‖project x u‖ = ‖⟪x,u⟫_ℂ‖ := by
  change ‖⟪x,u⟫_ℂ • x‖ = _
  rw [norm_smul,hx,mul_one]

private theorem other {x : E} (hx : ‖x‖ = 1) (u : E) :
    ‖u - project x u‖^2 = ‖u‖^2 - ‖⟪x,u⟫_ℂ‖^2 := by
  rw [norm_sub_rev,norm_sub_sq (𝕜 := ℂ),normProj hx]
  change ‖⟪x,u⟫_ℂ‖^2 - 2 * RCLike.re ⟪⟪x,u⟫_ℂ • x,u⟫_ℂ + ‖u‖^2 = _
  rw [inner_smul_left,RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]
  ring

/-- Any branch impossible on the ordinary input only sees the
orthogonal component of the exceptional input. -/
theorem lower (M : Meter E F Y) {x u : E} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ‖⟪x,u⟫_ℂ‖^2 ≤ forced (read M hx) (read M hu) := by
  have per (y : Y) :
      (read M hu).w y - (if 0 < (read M hx).w y then (read M hu).w y else 0) ≤
      ‖M.branch y (u - project x u)‖^2 := by
    split
    · rw [sub_self]
      exact sq_nonneg _
    · next z =>
      have dark : M.branch y x = 0 := by
        apply norm_eq_zero.mp
        apply le_antisymm _ (norm_nonneg _)
        change ¬ 0 < ‖M.branch y x‖^2 at z
        exact le_of_not_gt (fun pos => z (pow_pos pos 2))
      have killed : M.branch y (project x u) = 0 := by
        change M.branch y (⟪x,u⟫_ℂ • x) = 0
        rw [map_smul,dark,smul_zero]
      rw [map_sub,killed,sub_zero,sub_zero]
      exact le_rfl
  have e := Finset.sum_le_sum (s := Finset.univ) (fun y _ => per y)
  rw [Finset.sum_sub_distrib,(read M hu).sumEqOne,M.complete,other hx,hu,one_pow] at e
  exact (sub_le_sub_iff_left 1).mp e

def test {x : E} (hx : ‖x‖ = 1) : Meter E E Bool where
  branch b := if b then project x else LinearMap.id - project x
  complete u := by
    rw [Fintype.sum_bool]
    change ‖project x u‖^2 + ‖u - project x u‖^2 = _
    rw [normProj hx,other hx]
    ring

theorem attains {x u : E} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    forced (read (test hx) hx) (read (test hx) hu) = ‖⟪x,u⟫_ℂ‖^2 := by
  have e : project x x = x := by
    change ⟪x,x⟫_ℂ • x = x
    rw [inner_self_eq_norm_sq_to_K,hx]
    simp
  have on : (read (test hx) hx).w true = 1 := by
    change ‖project x x‖^2 = _
    rw [e,hx,one_pow]
  have off : (read (test hx) hx).w false = 0 := by
    change ‖x-project x x‖^2 = _
    rw [e,sub_self,norm_zero]
    norm_num
  rw [forced,Fintype.sum_bool,on,off,if_pos one_pos,if_neg (lt_irrefl _),add_zero]
  change ‖project x u‖^2 = _
  rw [normProj hx]

variable {d a c t i : ℝ}

/-- A possibly different meter may be selected on the exact own bit.
Both sides' pointers are prepared independently given the situation. -/
theorem necessary (h : Region d a) (z : Lottery d a c t i)
    (x u : Bool → E) (hx : ∀ b, ‖x b‖ = 1) (hu : ∀ b, ‖u b‖ = 1)
    (M : Bool → Meter E F Y)
    (ok : Through d a (fun b => read (M b) (hx b)) (fun b => read (M b) (hu b))) :
    ‖⟪x false,u false⟫_ℂ‖^2 ≤ t ∧ ‖⟪x true,u true⟫_ℂ‖^2 ≤ i := by
  obtain ⟨l,r⟩ := (criterion h z _ _).mp ok
  exact ⟨(lower _ _ _).trans l,(lower _ _ _).trans r⟩

theorem possible (h : Region d a) (z : Lottery d a c t i)
    (x u : Bool → E) (hx : ∀ b, ‖x b‖ = 1) (hu : ∀ b, ‖u b‖ = 1) :
    (∃ M : Bool → Meter E E Bool,
      Through d a (fun b => read (M b) (hx b)) (fun b => read (M b) (hu b))) ↔
      ‖⟪x false,u false⟫_ℂ‖^2 ≤ t ∧ ‖⟪x true,u true⟫_ℂ‖^2 ≤ i := by
  constructor
  · rintro ⟨M,ok⟩
    exact necessary h z x u hx hu M ok
  · intro enough
    refine ⟨fun b => test (hx b), (criterion h z _ _).mpr ?_⟩
    simp only [attains]
    exact enough

#print axioms follow
#print axioms lower
#print axioms attains
#print axioms necessary
#print axioms possible

end
end RolePointer
