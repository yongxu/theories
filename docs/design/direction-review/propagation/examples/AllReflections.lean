import SharedProbes
import EchoCost

/-! Compare every round trip at every valid pair of
ticks, in both directions. The reflector and the observer
may have different velocities and charges. -/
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

open Model

def viaProbe {M : Model U V} (g : Metric V) {x : U} {u v : ℝ × V} {a b : ℝ}
    (p : M.Probe x u a) (q : M.Probe x v b) (r t : ℝ) :=
  r ∈ q.domain ∧ t ∈ q.domain ∧ ∃ y ∈ p.track, M.frame.Reaches g (q.path r) y ∧
    M.frame.Reaches g y (q.path t)

namespace Slice
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M : Model U V} {N : Model X Z} {s : ℝ} {x : U} {u v : ℝ × V} {a b : ℝ}
  (d : Slice M g N h s)

theorem via {p : M.Probe x u a} {q : M.Probe x v b}
    {P : N.Probe (d.point x) (d.axis u) a} {Q : N.Probe (d.point x) (d.axis v) b}
    (i : p.domain = P.domain) (j : q.domain = Q.domain)
    (f : EqOn (d.point ∘ p.path) P.path P.domain)
    (l : EqOn (d.point ∘ q.path) Q.path Q.domain) :
    viaProbe h P Q = viaProbe g p q := by
  funext r t
  apply propext
  unfold viaProbe Probe.track
  rw [i,j]
  constructor
  · rintro ⟨m,n,_,⟨w,k,rfl⟩,e,c⟩
    rw [← l m,← f k.1] at e
    rw [← l n,← f k.1] at c
    exact ⟨m,n,p.path w,⟨w,k,rfl⟩,(d.paths _ _).mp e,(d.paths _ _).mp c⟩
  rintro ⟨m,n,_,⟨w,k,rfl⟩,e,c⟩
  refine ⟨m,n,P.path w,⟨w,k,rfl⟩,?_⟩
  rw [← l m,← l n,← f k.1]
  exact ⟨(d.paths _ _).mpr e,(d.paths _ _).mpr c⟩

theorem ratios (p : M.Probe x u a) (q : M.Probe x v b) (σ : ℝ → ℝ) :
    ratioTest (d.copy p) (d.copy q) h σ = ratioTest p q g σ := by
  have z := d.via (p := p) (q := q) (P := d.copy p) (Q := d.copy q)
    rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
  funext a t
  exact congrFun (congrFun z (σ t)) (σ (a*(a*t)))

variable {d}

theorem Trapped.all_returns (m : d.Trapped) (table : ℝ → ℝ → Prop) :
    (∃ (P : N.Probe (d.point x) (d.axis u) a) (Q : N.Probe (d.point x) (d.axis v) b),
      viaProbe h P Q = table) ↔
    ∃ (p : M.Probe x u a) (q : M.Probe x v b), viaProbe g p q = table := by
  constructor
  · rintro ⟨P,Q,rfl⟩
    obtain ⟨p,i,f,_⟩ := m.reflect P
    obtain ⟨q,j,l,_⟩ := m.reflect Q
    exact ⟨p,q,(d.via i j f l).symm⟩
  rintro ⟨p,q,rfl⟩
  exact ⟨d.copy p,d.copy q,d.via rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)⟩

end Slice
end
end Radar.Optics.Extra
