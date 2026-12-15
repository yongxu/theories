import NullPlane

/-! Two freely falling clocks, parametrized by their proper times
in the covering space. -/
namespace Radar.Gradiometer.Cylinder
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {d B : ℝ} (hd : 0 < d) (hB : 0 < B)

def line (u v α β : ℝ) (f : 0 < α) (h : 0 < β) (eq : α*β = 1) :
    Clock (space V).flat.frame p where
  duration := univ
  interval := convex_univ
  pos s := point e (u+α*s) (v+β*s)
  vel _ := point e α β
  inside _ _ := mem_univ _
  future _ _ := (causal p α β).mpr ⟨f.le,h.le⟩
  normalized _ _ := (square p α β).trans eq
  time s _ := by
    rw [(space V).flat.vec (mem_univ _)]
    change HasDerivAt (fun t => point e (u+α*t) (v+β*t)) ((1:ℝ) • point e α β) s
    rw [one_smul]
    have a : HasDerivAt (fun t => u+α*t) α s := by
      simpa using (((hasDerivAt_id' s).const_mul α).const_add u)
    have b : HasDerivAt (fun t => v+β*t) β s := by
      simpa using (((hasDerivAt_id' s).const_mul β).const_add v)
    exact ((a.add b).div_const 2).prodMk (((b.sub a).div_const 2).smul_const e)

theorem line_free (u v α β : ℝ) (f : 0 < α) (h : 0 < β) (eq : α*β = 1) :
    (line p u v α β f h eq).Free := by
  intro s i
  rw [(space V).flat_zero p (mem_univ _),neg_zero]
  exact hasDerivAt_const _ _

def central := line p 0 0 1 1 one_pos one_pos (mul_one _)

def remote (d : ℝ) (hB : 0 < B) :=
  line p (-d) (B*d) B⁻¹ B (inv_pos.mpr hB) hB (inv_mul_cancel₀ hB.ne')

theorem origin (s : ℝ) : (central p).pos s = point e s s := by
  simp [central,line]

theorem on_line (d s : ℝ) :
    (remote p d hB).pos s = point e (-d+B⁻¹*s) (B*d+B*s) := rfl

end
end Radar.Gradiometer.Cylinder
