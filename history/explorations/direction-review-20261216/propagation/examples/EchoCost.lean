import TiltWitness

/-! Join the force and velocity readings. The linear
window measures the velocity product. The quadratic window
gives a squared field only up to the square of the clock rate. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

variable {v : ℝ × V} {r k z E : ℝ} {σ : ℝ → ℝ}

def Comparison (M : Model U V) (g : Metric V) (x : U) (u v : W) (r : ℝ) :=
  ∃ (p : M.Probe x u 0) (q : M.Probe x v 0) (σ : ℝ → ℝ) (k z : ℝ),
    Jet σ 0 k z ∧ 0 < k ∧ Relative (ratioTest p q g σ) r

def Response (M : Model U V) (g : Metric V) (x : U) (u : W) (k E : ℝ) :=
  ∃ (p : M.Probe x u 1) (q : M.Probe x u 0) (σ : ℝ → ℝ) (z : ℝ),
    Jet σ 0 k z ∧ 0 < k ∧ Reads (test p q g σ) E

variable [FiniteDimensional ℝ V]
  (m : M.Ready) (d : M.Compatible g) (short : M.frame.Tight g)
  (i : x ∈ M.frame.region) (a : g.tensor u u = 1) (b : 0 < u.1)

include m d short i a b in
theorem comparison_iff (t : g.tensor v v = 1) (l : 0 < v.1) :
    M.Comparison g x u v r ↔ g.tensor u v = r := by
  constructor
  · rintro ⟨p,q,σ,k,z,c,n,y⟩
    exact (relative p q d short a b t l c n).unique y
  rintro rfl
  obtain ⟨p⟩ := m.launch i u 0
  obtain ⟨q⟩ := m.launch i v 0
  have c := Jet.shift 0
  exact ⟨p,q,_,_,_,c,one_pos,relative p q d short a b t l c one_pos⟩

include m d short i a b in
theorem response_iff (n : 0 < k) :
    M.Response g x u k E ↔ k^2 * electricSq g (M.field x) u = E := by
  constructor
  · rintro ⟨p,q,σ,z,c,f,y⟩
    exact (echo_reading p q d short a b c f).unique y
  rintro rfl
  obtain ⟨p⟩ := m.launch i u 1
  obtain ⟨q⟩ := m.launch i u 0
  have c : Jet (fun t : ℝ => k*t) 0 k 0 := by
    refine ⟨mul_zero _,fun _ => k,rfl,Eventually.of_forall fun t => ?_,hasDerivAt_const _ _⟩
    simpa using (hasDerivAt_id' t).const_mul k
  exact ⟨p,q,_,_,c,n,echo_reading p q d short a b c n⟩

end Model

namespace Split
open Model
variable {M : Model U V} {B μ k r Q H : ℝ} {x : U} {u : ℝ × V} {v : ℝ × Z}
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] (P : Split g h)

theorem echo_cost (d : (P.extend M μ B).Compatible h) (o : (P.extend M μ B).frame.Tight h)
    (a : g.tensor u u = 1) (b : 0 < u.1) (t : h.tensor v v = 1) (l : 0 < v.1)
    (i : P.base v = r • u) (n : 1 < r)
    (y : (P.extend M μ B).Response h (x,0) (P.keep u) k Q)
    (z : (P.extend M μ B).Response h (x,0) v k H) :
    k^2 * (stress h ((P.extend M μ B).field (x,0)) (P.keep u) (P.keep u) -
      stress g (M.field x) u u) = (H-r^2*Q) / (2*(r^2-1)) := by
  obtain ⟨s,m,rfl⟩ := P.tilted i a t
  obtain ⟨p,q,σ,f,c,j,w⟩ := y
  obtain ⟨p',q',σ',f',c',j',w'⟩ := z
  have e : 0 < (P.keep u).1 := by
    rw [← P.time]
    change 0 < (P.base (P.keep u)).1
    rw [keep,P.base_both]
    exact b
  have u₁ := w.unique (echo_reading p q d o ((P.visible u u).trans a) e c j)
  have u₂ := w'.unique (echo_reading p' q' d o t l c' j')
  rw [P.gain B M μ x a m n p q p' q',u₁,u₂,read_force,read_force]
  ring

end Split
end
end Radar.Optics.Extra
