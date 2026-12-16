import RayTests

/-! The missing trace coefficient for a null source.
An actual Einstein equation fixes it to the cosmological constant. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame
open LinearMap

theorem ray_half {k : W} {j L : ℝ} (n : g.tensor k k = 0)
    (h : ∀ v w, F.ricci p x v w =
      L * g.tensor v w + j * g.tensor k v * g.tensor k w) :
    Patch.halfTrace e a b (F.ricci p) x = 2*L := by
  haveI := p.finite
  let R : Module.End ℝ (W) := L • LinearMap.id + j • (g.tensor k).smulRight k
  have u (v : W) : g.tensor (R v) v = F.ricci p x v v := by
    simp only [R,LinearMap.add_apply,LinearMap.smul_apply,id_apply,smulRight_apply,
      map_add,map_smul,smul_eq_mul,h]
    ring
  have d : Module.finrank ℝ (W) = 4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  have r : trace ℝ (W) R = 4*L := by
    simp only [R,map_add,map_smul,trace_smulRight,trace_id,d,n,smul_eq_mul]
    push_cast
    ring
  rw [p.trace] at r
  simp only [Metric.diagonal,u] at r
  rw [Patch.halfTrace,r]
  ring

theorem ray_einstein {T : Field U V} {κ L j : ℝ} {k : W} (i : x ∈ F.region)
    (n : g.tensor k k = 0) (s : (F.patch p).Einstein e a b (F.ricci p) T κ L)
    (a : ∀ v w, T x v w = j * g.tensor k v * g.tensor k w) (v w : W) :
    F.ricci p x v w = L * g.tensor v w + κ*j * g.tensor k v * g.tensor k w := by
  obtain ⟨c,h⟩ := ray_tests p i ((F.patch p).gives_nine p s) a
  have e := ray_half p n h
  have z := LinearMap.congr_fun (LinearMap.congr_fun (s x i) (1,0)) (1,0)
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,e,smul_eq_mul,
    g.clock_unit,h,a] at z
  have y : c = L := by linarith
  rw [h,y]

end LocalFrame
end
end Radar
