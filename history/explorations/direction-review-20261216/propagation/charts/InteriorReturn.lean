import OrderWindow

/-! If the pushed velocity is strictly inside the target cone, the
source line has reachable nearby endpoints. Only the forward map
is differentiated. -/
namespace Radar.Overlap
noncomputable section
open Filter Topology Set LocalFrame
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x y z u v : U}

variable {C : Overlap F H}

def pushed (C : Overlap F H) (x : U) : U →L[ℝ] (W) :=
  (H.back (C.atPoint x)).comp (fderiv ℝ C.atPoint x)

theorem pushed_here (C : Overlap F H) (i : x ∈ F.region) (v : U) :
    ContinuousAt (fun y => C.pushed y v) x := by
  have d := C.smooth _ i
  have b := (H.dual _ (C.inside x i)).comp x d
  exact (b.clm_comp (d.fderiv_right (m := ∞) (by simp))).continuousAt.clm_apply
    continuousAt_const

namespace SameOrder
variable (p : C.SameOrder g)
include p

theorem interior (i : x ∈ F.region)
    (lt : ‖(C.pushed x v).2‖ < (C.pushed x v).1) : F.Readable g x v := by
  let c (t : ℝ) := x + t • v
  have r (t) : HasDerivAt c v t := by
    simpa [c] using ((hasDerivAt_id' t).smul_const v).const_add x
  have z : c 0 = x := by simp [c]
  have u : Tendsto c (𝓝 0) (𝓝 x) := by simpa only [z] using (r 0).continuousAt.tendsto
  have a := C.pushed_here i v
  let d (t : ℝ) := fderiv ℝ C.atPoint (c t) v
  have b : ∀ᶠ t in 𝓝 (0:ℝ), (C.atPoint ∘ c) t ∈ H.region ∧
      H.causal g ((C.atPoint ∘ c) t) (d t) ∧ HasDerivAt (C.atPoint ∘ c) (d t) t := by
    filter_upwards [u.eventually (F.opened.mem_nhds i),
      u.eventually (a.snd.norm.eventually_lt a.fst lt)] with t j l
    exact ⟨C.inside _ j,(H.causal_iff g _ _).mpr l.le,
      ((C.smooth _ j).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (r t)⟩
  have k : ∀ᶠ t in 𝓝[>] (0:ℝ), H.Reaches g (C.atPoint x) (C.atPoint (c t)) := by
    simpa only [Function.comp_apply,z] using begins b
  refine ⟨c,z,r 0,?_⟩
  filter_upwards [k,(u.eventually (F.opened.mem_nhds i)).filter_mono
    nhdsWithin_le_nhds] with t h j
  exact (p _ i _ j).mpr h

end SameOrder
end
end Radar.Overlap
