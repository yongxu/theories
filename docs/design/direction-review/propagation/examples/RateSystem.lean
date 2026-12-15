import ScalarHessian

/-! A linear system for the pair consisting of the scalar part
of the Hessian and the rate gradient. Its coefficients are taken
from the original geometry. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

open ContinuousLinearMap
local notation "J" => ℝ × (ℝ × V)

def system (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (v x : U) :
    (J) →L[ℝ] (J) := by
  haveI := p.finite
  let u := F.back x v
  let L : (J) →ₗ[ℝ] (J) := {
    toFun := fun z => (-F.ricci p x u z.2 / 3, z.1 • u - F.omega p x u z.2)
    map_add' := by
      intro r s
      apply Prod.ext
      · simp only [Prod.fst_add,Prod.snd_add,map_add]; ring
      simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
      abel
    map_smul' := by
      intro t r
      apply Prod.ext
      · simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul,RingHom.id_apply]
        ring
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_sub,smul_smul,
        smul_eq_mul,RingHom.id_apply] }
  exact L.toContinuousLinearMap

theorem system_apply (F : LocalFrame U (ℝ × V)) (v x : U) (z : J) :
    system F p v x z = (-F.ricci p x (F.back x v) z.2 / 3,
      z.1 • (F.back x v) - F.omega p x (F.back x v) z.2) := rfl

theorem smooth_action (i : x ∈ F.region) (v : U) (z : J) :
    ContDiffAt ℝ ∞ (fun y => system F p v y z) x := by
  haveI := p.finite
  have s : ContDiffAt ℝ ∞ (fun y => F.back y v) x :=
    (F.dual _ i).clm_apply contDiffAt_const
  let T (y : U) := (F.ricci p y z.2).toContinuousLinearMap
  have t : ContDiffAt ℝ ∞ T x := by
    apply p.clm_smooth
    exact fun u => F.smooth_ricci p i z.2 u
  have r : ContDiffAt ℝ ∞ (fun y => F.ricci p y (F.back y v) z.2) x := by
    apply (t.clm_apply s).congr_of_eventuallyEq
    filter_upwards [F.opened.mem_nhds i] with y h using F.ricci_sym p h _ _
  simp only [system_apply]
  exact (r.neg.div_const _).prodMk (((contDiffAt_const (c := z.1)).smul s).sub
    (((F.smooth_omega p i).clm_apply s).clm_apply (contDiffAt_const (c := z.2))))

end LocalFrame.Units
end
end Radar
