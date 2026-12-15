import Unreflected

/-! An unreflected signal is a single future null geodesic, with
no corners. A straight lift in the flat cover realizes one. In
the conformal patch a constant null direction precludes a return. -/
namespace Radar.Gradiometer
noncomputable section
open Real Set Filter Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b) {t : ℝ}
variable {p} {D : Type*} [Group D] {A : Ruler (ℝ × V)}
variable (Q : Cover A g D) {x y z : ℝ × V}
  {C R : Clock A.flat.frame p} {s u j k r v : ℝ}

/-- The affine parameter on a nonconstant null segment is
rescaled to [0,1]. -/
def Direct (F : LocalFrame (ℝ × V) (ℝ × V)) (p : g.Basis3 e a b) (x y : W) :=
  ∃ X U : ℝ → W, X 0 = x ∧ X 1 = y ∧
    ∀ r ∈ Icc (0:ℝ) 1, X r ∈ F.region ∧ Future (U r) ∧ 0 < (U r).1 ∧
      g.tensor (U r) (U r) = 0 ∧ HasDerivAt X (F.vec (X r) (U r)) r ∧
      HasDerivAt U (-F.omega p (X r) (U r) (U r)) r

variable {Q}

theorem straight_light (i : s ∈ C.duration) (j : t ∈ C.duration) {n : D}
    (a : (Q.step n).atPoint (C.pos t) - C.pos s ≠ 0)
    (f : Future ((Q.step n).atPoint (C.pos t) - C.pos s))
    (r : g.tensor ((Q.step n).atPoint (C.pos t) - C.pos s)
      ((Q.step n).atPoint (C.pos t) - C.pos s) = 0) :
    Direct A.flat.frame p (C.pos s) ((Q.step n).atPoint (C.pos t)) := by
  let z := (Q.step n).atPoint (C.pos t) - C.pos s
  let x := fun v : ℝ => C.pos s + v • z
  have m : 0 < z.1 := by
    by_contra! le
    have eq : z.2 = 0 := norm_le_zero_iff.mp (f.trans le)
    apply a
    exact Prod.ext (le_antisymm le ((norm_nonneg _).trans f)) eq
  refine ⟨x,fun _ => z,by simp [x],by simp [x,z,add_sub_cancel],?_⟩
  intro u hu
  have l : x u ∈ A.region := by
    apply Q.convex.segment_subset (C.inside _ i) ((Q.step n).inside _ (C.inside _ j))
    rw [segment_eq_image']
    exact ⟨u,hu,rfl⟩
  refine ⟨l,f,m,r,?_,?_⟩
  · rw [A.flat.vec l]
    simpa [Ruler.flat,x] using (((hasDerivAt_id' u).smul_const z).const_add (C.pos s))
  · rw [A.flat_zero p l,neg_zero]
    exact hasDerivAt_const _ _

theorem Cover.SelfReturn.direct (h : Q.SelfReturn C s k) :
    ∃ t ∈ C.duration, s < t ∧ t ≤ k ∧ ∃ n : D, n ≠ 1 ∧
      Direct A.flat.frame p (C.pos s) ((Q.step n).atPoint (C.pos t)) := by
  obtain ⟨i,t,j,st,tk,n,d,a,f,r⟩ := h
  exact ⟨t,j,st,tk,n,d,straight_light (Q := Q) (C := C) (n := n) i j a f r⟩

private theorem unchanged {c : ℝ → ℝ}
    (d : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt c 0 s) {t : ℝ} (i : t ∈ Icc (0:ℝ) 1) :
    c t = c 0 := by
  have m := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := c) (C := 0)
    (fun y hy => (d y hy).differentiableAt) (fun y hy => by rw [(d y hy).deriv,norm_zero])
    (left_mem_Icc.mpr zero_le_one) i
  simpa [sub_eq_zero] using m

variable {B : (ℝ × V) → ℝ × V}

theorem Direct.constant (a : Direct A.frame p x y) (b : A.Gradient g B) :
    ∃ n, g.dot n n = 1 ∧ reading g n x = reading g n y := by
  haveI := p.finite
  obtain ⟨X,U,rfl,rfl,h⟩ := a
  have j : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  obtain ⟨n,unit,m⟩ := support (p := p) (h 0 j).2.1 (h 0 j).2.2.2.1
  let L := (reading g n).toContinuousLinearMap
  have u (t) (i : t ∈ Icc (0:ℝ) 1) : L (U t) = 0 := by
    let f := fun t => L (U t) / (U t).1
    have d (s) (w : s ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 s := by
      obtain ⟨l,_,pos,null,_,vel⟩ := h s w
      rw [b.omega p l,null,zero_smul,zero_sub,neg_neg] at vel
      have res := (L.hasFDerivAt.comp_hasDerivAt _ vel).div vel.fst pos.ne'
      simp only [map_smul,Prod.smul_fst,smul_eq_mul,Function.comp_apply] at res
      convert res using 1
      ring
    have v := unchanged d i
    have a : L (U 0) = 0 := m
    rw [show f 0 = 0 by rw [show f 0 = L (U 0)/(U 0).1 from rfl,a,zero_div]] at v
    exact (div_eq_zero_iff.mp v).resolve_right (h t i).2.2.1.ne'
  have d (s) (w : s ∈ Icc (0:ℝ) 1) : HasDerivAt (L ∘ X) 0 s := by
    obtain ⟨l,_,_,_,m,_⟩ := h s w
    have v := L.hasFDerivAt.comp_hasDerivAt _ m
    rwa [A.vec l,map_smul,u s w,smul_zero] at v
  exact ⟨n,unit,(unchanged d (right_mem_Icc.mpr zero_le_one)).symm⟩

theorem no_direct {C : Clock A.frame p} (b : A.Gradient g B)
    (i : s ∈ C.duration) (j : t ∈ C.duration) (lt : s < t) :
    ¬ Direct A.frame p (C.pos s) (C.pos t) := by
  intro h
  obtain ⟨n,u,w⟩ := h.constant b
  exact (clock_strict C u i j lt).ne w

end
end Radar.Gradiometer
