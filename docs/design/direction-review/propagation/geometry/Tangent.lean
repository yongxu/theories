import Observers

/-! A supporting clock vanishes on the boundary signal. It has a local
minimum along every observer variation. Apply this at the two opposite
rays to eliminate the unknown change of spatial axes and clock rate. -/
namespace Radar
noncomputable section
open Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Touches (f : V →L[ℝ] ℝ) (x : V) := (∀ y, f y ≤ ‖y‖) ∧ f x = ‖x‖

theorem supporting (x : V) : ∃ f, Touches f x := by
  obtain ⟨f,b,e⟩ := exists_dual_vector'' ℝ x
  refine ⟨f,?_,by simpa using e⟩
  intro y
  have a := f.le_opNorm y
  rw [Real.norm_eq_abs] at a
  have k := mul_le_mul_of_nonneg_right b (norm_nonneg y)
  exact (le_abs_self _).trans (a.trans (by simpa using k))

theorem Touches.opposite {f : V →L[ℝ] ℝ} {x : V} (h : Touches f x) : Touches (-f) (-x) := by
  refine ⟨fun y => ?_,by simp [h.2]⟩
  simpa using h.1 (-y)

namespace Motion
variable (m : Motion V)

theorem tangent_zero {z : ℝ × V} (future : Future z) (a : (ℝ × V) →L[ℝ] ℝ)
    (pos : ∀ w, Future w → 0 ≤ a w) (zero : a z = 0) : a (m.tangent z) = 0 := by
  let F := fun s => (m.atTime s).act z
  have bottom : IsLocalMin (a ∘ F) 0 := by
    apply Eventually.of_forall
    intro s
    simp only [Function.comp_apply,F,m.start,zero]
    exact pos _ ((m.atTime s).moves z future)
  have d := (a.hasFDerivAt (x := F 0)).comp_hasDerivAt 0 (m.smooth z)
  exact bottom.hasDerivAt_eq_zero d

theorem edge {f : V →L[ℝ] ℝ} {x : V} (h : Touches f x) :
    (m.tangent (‖x‖,x)).1 - f (m.tangent (‖x‖,x)).2 = 0 := by
  let q := (ContinuousLinearMap.fst ℝ ℝ V) - f.comp (ContinuousLinearMap.snd ℝ ℝ V)
  have pos : ∀ w, Future w → 0 ≤ q w := fun w p => sub_nonneg.mpr ((h.1 w.2).trans p)
  exact m.tangent_zero (z := (‖x‖,x)) le_rfl q pos (sub_eq_zero.mpr h.2.symm)

theorem reciprocity {f : V →L[ℝ] ℝ} {x : V} (h : Touches f x) :
    m.shear x = ‖x‖ * f m.drift := by
  have a := m.edge h
  have b := m.edge h.opposite
  rw [norm_neg] at b
  have p : ((‖x‖,x) : ℝ × V) = ‖x‖ • ((1,0) : ℝ × V) + (0,x) := by
    ext <;> simp
  have q : ((‖x‖,-x) : ℝ × V) = ‖x‖ • ((1,0) : ℝ × V) - (0,x) := by
    ext <;> simp
  rw [p] at a
  rw [q] at b
  simp only [map_add,map_sub,map_smul,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,ContinuousLinearMap.neg_apply,smul_eq_mul] at a b
  change (m.tangent (0,x)).1 = ‖x‖ * f (m.tangent (1,0)).2
  linarith

end Motion
end
end Radar
