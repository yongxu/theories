import HiddenPairs
import OneReading

/-! First compare observers using only pointwise scalars.
The optional clock test is a separate consequence using the
same frame and the observer's own initial velocity. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
open LocalFrame CausalCuts
namespace World
variable (A D : World)

def Reading (ρ Q E : ℝ) : Prop :=
  ∃ x ∈ A.model.frame.region, ∃ u, A.geom.tensor u u = 1 ∧ 0 < u.1 ∧
    ρ = A.geom.tensor (A.model.Y x u) u ∧ Q = electricSq A.geom (A.model.field x) u ∧
    E = stress A.geom (A.model.field x) u u

def hand (u : ℝ × A.Space) (q : A.Site × ℝ) := A.model.frame.vec q.1 u

variable {A D} {κ Λ Γ ρ Q E H : ℝ}

theorem Reading.test (s : A.Controlled) (r : A.Reading ρ Q E) :
    ∃ x ∈ A.model.frame.region, ∃ u, A.geom.tensor u u = 1 ∧ 0 < u.1 ∧
      ρ = A.geom.tensor (A.model.Y x u) u ∧ Q = electricSq A.geom (A.model.field x) u ∧
      E = stress A.geom (A.model.field x) u u ∧
      ClockExact (A.model.frame.Reaches A.geom) (reading (A.hand u)) x A.size := by
  obtain ⟨x,i,u,t,p,a,b,c⟩ := r
  refine ⟨x,i,u,t,p,a,b,c,A.clocks s i ?_⟩
  have m : ContinuousAt A.model.frame.vec x := (A.model.frame.smooth _ i).continuousAt
  have j : ContinuousAt (@Prod.fst A.Site ℝ) (x,0) := continuousAt_fst
  refine ⟨(m.comp j).clm_apply continuousAt_const,?_⟩
  rw [hand,A.model.frame.retract,slack]
  rw [Metric.tensor_apply,A.geom.square] at t
  nlinarith [norm_nonneg u.2]

theorem Reading.prediction (p : A.model.Solution A.geom κ Λ)
    (r : A.Reading ρ Q E) : ((A.size:ℝ)-4)*(ρ-κ*Q) = 2*(Λ-ρ+κ*E) := by
  obtain ⟨x,i,u,t,_,rfl,rfl,rfl⟩ := r
  exact (p.gravity x i).reading (p.free x i).1 t

theorem compare_readings
    (p : A.model.Solution A.geom κ Λ) (z : D.model.Solution D.geom κ Γ)
    (r : A.Reading ρ Q E) (w : D.Reading ρ Q H) :
    ((D.size:ℝ)-A.size)*(ρ-κ*Q) = 2*(Γ-Λ + κ*(H-E)) := by
  linear_combination w.prediction z - r.prediction p

theorem same_energy
    (p : A.model.Solution A.geom κ Λ) (z : D.model.Solution D.geom κ Λ)
    (r : A.Reading ρ Q E) (w : D.Reading ρ Q H) (live : ρ ≠ κ*Q) :
    D.size = A.size ↔ H = E := by
  have e := compare_readings p z r w
  rw [sub_self,zero_add] at e
  constructor
  · intro h
    rw [h,sub_self,zero_mul] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left
      two_ne_zero)).resolve_left p.positive.ne')
  intro i
  rw [i,sub_self,mul_zero,mul_zero] at e
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr live))

variable {r : ℝ}

theorem slice_reading
    (s : Slice A.model A.geom D.model D.geom r)
    {x} (i : x ∈ A.model.frame.region) {u} (t : A.geom.tensor u u = 1) (f : 0 < u.1) :
    let ρ := A.geom.tensor (A.model.Y x u) u
    let Q := electricSq A.geom (A.model.field x) u
    let E := stress A.geom (A.model.field x) u u
    A.Reading ρ Q E ∧ D.Reading ρ Q (E+r) := by
  have j := (s.inside x).mpr i
  exact ⟨⟨x,i,u,t,f,rfl,rfl,rfl⟩,
    ⟨s.point x,j,s.axis u,(s.metric _ _).trans t,by rwa [s.time],
      (s.tidal _ _ _).symm,(s.force _ _).symm,(s.energy x t).symm⟩⟩

theorem Reading.pure (p : A.model.Pure A.geom) (r : A.Reading ρ Q E)
    (s : A.model.Solution A.geom κ Λ) : E = Q := by
  obtain ⟨x,i,u,_,_,_,rfl,rfl⟩ := r
  have a : trace ℝ (ℝ × A.Space) ((A.model.field x).comp (A.model.field x)) = 0 := by
    obtain ⟨k,d,z,b,w⟩ := p x i
    rw [w,b.square,map_smul,trace_smulRight,b.1,smul_zero]
  rw [stress_apply (s.free _ i).1,a,zero_div,zero_mul,sub_zero]
  rfl

/-- No direct product assumption on the competitor. Only its two
matched readings and actual laws. No full clock test is assumed. -/
theorem Pulse.required (p : A.Pulse)
    (z : D.model.Solution D.geom 2 Γ) (r : A.Reading ρ Q E) (w : D.Reading ρ Q H) :
    ((D.size:ℝ)-4) = 2*(Γ-1) + 4*(H-E) := by
  have j := p.four
  have e := r.prediction p.law
  have k := r.pure p.pure p.law
  rw [j] at e
  norm_num only [Nat.cast_ofNat] at e
  have l : ρ-2*Q = 1 := by linarith
  have f := compare_readings p.law z r w
  rw [j,l,mul_one] at f
  norm_num only [Nat.cast_ofNat] at f
  linarith

theorem Pulse.pure_rival (p : A.Pulse)
    (z : D.model.Solution D.geom 2 1) (pure : D.model.Pure D.geom)
    (r : A.Reading ρ Q E) (w : D.Reading ρ Q H) : D.size = 4 := by
  have l := p.required z r w
  rw [w.pure pure z,r.pure p.pure p.law] at l
  exact_mod_cast (show (D.size:ℝ) = 4 by linarith)

end World
end
end Radar.Optics.Extra
