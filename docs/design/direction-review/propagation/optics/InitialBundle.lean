import MovingInputs
import Mathlib.Analysis.ODE.PicardLindelof

/-! Launch a geodesic and two infinitesimal connecting vectors with
specified initial velocities. Local existence holds for every smooth
frame, including a frame on an incomplete open patch. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
open Filter Topology Set
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)

abbrev BeamState (U V : Type*) := (U × (ℝ × V)) × ((ℝ × V) × (ℝ × V)) × ((ℝ × V) × (ℝ × V))

def jacobiRate (x : U) (k : W) (z : (W) × (W)) : (W) × (W) :=
  (z.2 - F.omega p x k z.1, -F.riem p x z.1 k k - F.omega p x k z.2)

def motion (s : BeamState U V) : BeamState U V :=
  ((F.vec s.1.1 s.1.2,-F.omega p s.1.1 s.1.2 s.1.2),
    F.jacobiRate p s.1.1 s.1.2 s.2.1,F.jacobiRate p s.1.1 s.1.2 s.2.2)

theorem smooth_motion {s : BeamState U V} (h : s.1.1 ∈ F.region) :
    ContDiffAt ℝ ∞ (F.motion p) s := by
  have r : ContDiffAt ℝ ∞ (fun z : BeamState U V => z.1.1) s := contDiffAt_fst.fst
  have k : ContDiffAt ℝ ∞ (fun z : BeamState U V => z.1.2) s := contDiffAt_fst.snd
  have a := (((F.smooth _ h).comp s r).clm_apply k).prodMk (F.connection_inputs p (x := s) h r k k).neg
  have f (z : BeamState U V → (W) × (W)) (t : ContDiffAt ℝ ∞ z s) :
      ContDiffAt ℝ ∞ (fun y : BeamState U V => F.jacobiRate p y.1.1 y.1.2 (z y)) s :=
    (t.snd.sub (F.connection_inputs p (x := s) h r k t.fst)).prodMk
      ((F.riem_inputs p (x := s) h r t.fst k k).neg.sub (F.connection_inputs p (x := s) h r k t.snd))
  exact a.prodMk ((f (fun z => z.2.1) contDiffAt_snd.fst).prodMk
    (f (fun z => z.2.2) contDiffAt_snd.snd))

structure Launch (x : U) (k : ℝ × V) (l m : V) where
  beam : ℝ → BeamState U V
  initial : beam 0 = ((x,k),((0,l),0),((0,m),0))
  evolves : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt beam (F.motion p (beam s)) s

theorem launch {x : U} (h : x ∈ F.region) (k : W) (l m : V) :
    Nonempty (F.Launch p x k l m) := by
  haveI := p.finite
  haveI := (F.move x).toLinearEquiv.finiteDimensional
  haveI := FiniteDimensional.complete ℝ U
  haveI := FiniteDimensional.complete ℝ V
  let y : BeamState U V := ((x,k),((0,l),0),((0,m),0))
  have d : ContDiffAt ℝ 1 (F.motion p) y :=
    (F.smooth_motion p (s := y) h).of_le (by simp)
  obtain ⟨z,r,ε,a,b⟩ := d.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  refine ⟨⟨z,r,?_⟩⟩
  filter_upwards [Ioo_mem_nhds (show 0-ε < 0 by linarith)
    (show 0 < 0+ε by linarith)] with t ht using b t ht

end
end Radar.LocalFrame
