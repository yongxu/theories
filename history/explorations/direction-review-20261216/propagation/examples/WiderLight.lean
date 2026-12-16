import CountExtension

/-! The same rays regarded in the larger laboratory
still solve the null geodesic equation up to reparametrization.
The embedding carries the connections as well as the cones. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

open Optics Relay.Lattice LocalFrame CausalCuts

def NullLink (N : World) (x y : N.Site) :=
  ∃ (c : ℝ → N.Site) (v : ℝ → ℝ × N.Space),
    c 0 = x ∧ c 1 = y ∧ ∀ t ∈ Icc (0:ℝ) 1,
      c t ∈ N.model.frame.region ∧ HasDerivAt c (N.model.frame.vec (c t) (v t)) t ∧
      N.geom.tensor (v t) (v t) = 0 ∧ 0 < (v t).1 ∧
      ∃ a : ℝ, HasDerivAt v (a • v t - N.model.Ω (c t) (v t) (v t)) t

theorem NullLink.sent {N : World} {x y : N.Site} (q : NullLink N x y) :
    N.model.frame.Reaches N.geom x y := by
  obtain ⟨c,v,rfl,rfl,h⟩ := q
  refine .segment c (fun t => N.model.frame.vec (c t) (v t))
    (fun t j => (h t j).1) (fun t j => (h t j).2.1) ?_
  intro t i
  obtain ⟨_,_,k,l,_⟩ := h t i
  rw [LocalFrame.causal_iff,N.model.frame.retract]
  exact (N.geom.future_iff _).mpr ⟨l.le,k.ge⟩

theorem mapped_light {M N : World} {w : ℝ} (r : Slice M.model M.geom N.model N.geom w)
    {x y : M.Site} (h : NullLink M x y) : NullLink N (r.point x) (r.point y) := by
  obtain ⟨c,v,j,k,b⟩ := h
  refine ⟨r.point ∘ c,r.axis ∘ v,congrArg r.point j,congrArg r.point k,fun t i => ?_⟩
  obtain ⟨u,l,p,q,a,f⟩ := b t i
  refine ⟨(r.inside _).mpr u,?_,(r.metric _ _).trans p,?_,a,?_⟩
  · have o := r.point.hasFDerivAt.comp_hasDerivAt t l
    have m := r.back (c t) (M.model.frame.vec (c t) (v t))
    rw [M.model.frame.retract] at m
    simp only [Function.comp_apply,← m,N.model.frame.onto]
    exact o
  · simpa only [Function.comp_apply,r.time] using q
  have z := r.axis.hasFDerivAt.comp_hasDerivAt t f
  rw [map_sub,map_smul] at z
  simp only [Function.comp_apply,r.transport]
  exact z

theorem carry_direct {s : ℝ} {e a b : E 3} (p : (euclidean 3).Basis3 e a b) (d : s^2 = 1)
    {N : World} (r : Slice (panel p d).model (panel p d).geom N.model N.geom 0)
    {x y : ℝ × E 3} (h : Direct p d x y) : NullLink N (r.point x) (r.point y) :=
  mapped_light (M := panel p d) (N := N) r
    ⟨beamPath (V := E 3) x y,beamSpeed (V := E 3) (euclidean 3) e s x y,h⟩

end
end Radar.Radiation.Signal
