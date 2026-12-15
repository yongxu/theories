import Hessian

/-! The rate whose gradient is affine with scalar linear part. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (A : Ruler (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}

def potential (g : Metric V) (u : W) (c : ℝ) (x : W) :=
  g.tensor u x + c/2 * g.tensor x x

def profile (u : W) (c : ℝ) (y : W) := u + c • y

include p in
theorem step (u : W) (c : ℝ) (x : W) :
    HasFDerivAt (potential g u c) (p.continuousTensor (profile u c x)) x := by
  let L := p.continuousTensor
  have t : HasFDerivAt id (ContinuousLinearMap.id ℝ (W)) x := hasFDerivAt_id _
  have a := (L u).hasFDerivAt (x := x)
  have b := (L.hasFDerivAt.clm_apply t).const_mul (c/2)
  convert a.add b using 1
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.flip_apply,
    profile,id_eq,L,Metric.Basis3.read,map_add,map_smul,smul_eq_mul,g.tensor_symm v x]
  ring

theorem profile_derivative (u : W) (c : ℝ) (x v : W) :
    fderiv ℝ (profile u c) x v = c • v := by
  have t : HasFDerivAt id (ContinuousLinearMap.id ℝ (W)) x := hasFDerivAt_id _
  have m := (hasFDerivAt_const u x (𝕜 := ℝ)).add (t.const_smul c)
  change fderiv ℝ ((fun _ => u) + c • (id : (W) → W)) x v = _
  rw [m.fderiv,zero_add]
  rfl

include p in
theorem gradient_profile {c r : ℝ} {u : W}
    (shape : ∀ y ∈ A.region, A.rate y = potential g u c y + r) :
    A.Gradient g (profile u c) := by
  constructor
  · intro y _
    change ContDiffAt ℝ ∞ ((fun _ => u) + c • (id : (W) → W)) y
    exact contDiffAt_const.add (contDiffAt_id.const_smul c)
  · intro y h v
    have eq : A.rate =ᶠ[𝓝 y] fun z => potential g u c z + r := by
      filter_upwards [A.opened.mem_nhds h] with z hz using shape _ hz
    rw [eq.fderiv_eq,((step p u c y).add_const r).fderiv]
    rfl

end
end Radar.Ruler
