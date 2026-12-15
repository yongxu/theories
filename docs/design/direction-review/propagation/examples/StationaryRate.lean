import RateCoefficients
import TransportZero

/-! If the Hessian is pure trace, one stationary second jet
fixes the rate on the whole connected patch. This includes any
open regions on which all local curvature contrasts vanish. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame.Units
variable (A : Units F)

namespace ScalarOn
variable {A p} {s : U → ℝ} {Q : Set U} (d : A.ScalarOn p s Q)
include d

theorem flows :
    Radiation.Transported Q (system F p) (fun y => (s y,A.grad p y)) := by
  refine ⟨fun _ i v => (regular_system p (d.subset i) v).continuousAt,?_,?_⟩
  · intro y i
    exact ((d.regular y (d.subset i)).prodMk (A.regular p (d.subset i))).differentiableAt (by simp)
  intro y i v
  let u := F.back y v
  have z := d.trace i u
  have h := d.value y i u
  rw [A.hess_apply,← eq_sub_iff_add_eq] at h
  have l := ((d.regular y (d.subset i)).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((A.regular p (d.subset i)).differentiableAt (by simp)).hasFDerivAt
  rw [l.fderiv,system_apply]
  change (fderiv ℝ s y v, fderiv ℝ (A.grad p) y v) = _
  simp only [u,D,F.onto] at z h
  rw [z,h]

theorem propagate (at_zero : ∀ y ∈ F.region, A.grad p y = 0 → y ∈ Q)
    (i : x ∈ F.region) (r : s x = 0) (h : A.grad p x = 0) :
    ∀ y ∈ F.region, A.grad p y = 0 := by
  have d₀ : (s x,A.grad p x) = 0 := Prod.ext r h
  have reg : ContinuousOn (fun y => (s y,A.grad p y)) F.region :=
    fun y a => ((d.regular y a).prodMk (A.regular p a)).continuousAt.continuousWithinAt
  have r' (y) (j : y ∈ F.region) (w : (s y,A.grad p y) = 0) : y ∈ Q :=
    at_zero _ j (congrArg Prod.snd w)
  intro y j
  exact congrArg Prod.snd (d.flows.zero d.opened F.connected reg r' i d₀ y j)

theorem constant (at_zero : ∀ y ∈ F.region, A.grad p y = 0 → y ∈ Q)
    (i : x ∈ F.region) (r : s x = 0) (h : A.grad p x = 0) :
    ∃ c, ∀ y ∈ F.region, A.rate y = c :=
  A.uniform p (d.propagate at_zero i r h)

end ScalarOn
end LocalFrame.Units
end
end Radar
