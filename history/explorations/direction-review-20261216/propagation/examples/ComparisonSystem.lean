import AdjustedGap

/-! Transport coefficients without division by the unknown scale. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap
open LocalFrame
variable {C : Overlap F H}
local notation "J" => ℝ × ℝ × (ℝ × V)

variable (C)

def direct (p : g.Basis3 e a b) (q : g.Basis3 l m n) (u x : U) :
    (J) →L[ℝ] (J) := by
  haveI := p.finite
  let w := F.back x u
  let t := adjusted p (C.gap p q x) w
  let L : (J) →ₗ[ℝ] (J) := {
    toFun := fun z => (g.tensor z.2.2 w,g.tensor t z.2.2,
      z.1 • t + z.2.1 • w - F.omega p x w z.2.2)
    map_add' := by
      intro r s
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply,add_smul]
      abel
    map_smul' := by
      intro t r
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,
          smul_sub,smul_add,smul_smul,smul_eq_mul,RingHom.id_apply] }
  exact L.toContinuousLinearMap

theorem direct_apply (u x : U) (z : J) :
    let w := F.back x u
    let t := adjusted p (C.gap p q x) w
    C.direct p q u x z = (g.tensor z.2.2 w,g.tensor t z.2.2,
      z.1 • t + z.2.1 • w - F.omega p x w z.2.2) := rfl

theorem continuous_direct (i : x ∈ F.region) (v : U) :
    ContinuousAt (C.direct p q v) x := by
  haveI := p.finite
  apply continuousAt_clm_apply.mpr
  intro z
  have r : ContDiffAt ℝ ∞ (fun y => F.back y v) x :=
    (F.dual _ i).clm_apply contDiffAt_const
  have t := C.smooth_adjustment p q i r
  simp only [direct_apply]
  exact ((smooth_tensor p contDiffAt_const r).prodMk
    ((smooth_tensor p t contDiffAt_const).prodMk
      ((((contDiffAt_const (c := z.1)).smul t).add ((contDiffAt_const (c := z.2.1)).smul r)).sub
        (((F.smooth_omega p i).clm_apply r).clm_apply contDiffAt_const)))).continuousAt

end Overlap
end
end Radar
