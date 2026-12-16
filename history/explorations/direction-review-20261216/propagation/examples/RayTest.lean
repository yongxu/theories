import FluxReading
import Electrovac
import Conformal
import SheetClass

/-! Replace the supplied stress direction by a pointwise scalar test.
The candidate null ray itself still has to be identified. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {e a b : V} {S m}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {q : (ℝ × V) → ℝ} {j Λ κ : ℝ} {r s t : V} (h : g.Basis3 r s t)
  {H : LocalFrame Z (ℝ × V)} {C : Overlap (S.frame m) H}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}


variable {L : ℝ} (p : g.Basis3 e a b) (cones : C.SameCones g)
  (skew : ∀ y ∈ S.zone, Skew g (B (C.atPoint y)))

def Checks (C : Overlap (S.frame m) H) (B : Z → (Op)) :=
  ∀ y ∈ S.zone, ∃ z, Future z ∧ g.tensor z z = 1 ∧
    stress g (B (C.atPoint y)) z z =
      -stress g (B (C.atPoint y)) z (ObserverFlux.sight g z (C.matrix y S.k))

include cones
theorem candidate (i : x ∈ S.zone) :
    C.matrix x S.k ≠ 0 ∧ g.tensor (C.matrix x S.k) (C.matrix x S.k) = 0 := by
  refine ⟨?_,by rw [cones.scale i,show g.tensor S.k S.k = 0 from S.kk,mul_zero]⟩
  intro e
  have a : S.k = 0 := cones.injective i (e.trans (map_zero _).symm)
  have z : g.tensor S.k S.l = 1 := S.kl
  simp [a] at z

include skew p in
theorem checks_iff :
    Checks C B ↔ ∃ w : W → ℝ, ∀ y ∈ S.zone, ∀ u v,
      stress g (B (C.atPoint y)) (C.matrix y u) (C.matrix y v) =
        w y * S.α u * S.α v := by
  constructor
  · intro checks
    refine ⟨fun y => stress g (B (C.atPoint y)) (C.matrix y S.l) (C.matrix y S.l),?_⟩
    intro y i u v
    obtain ⟨z,f,t,r⟩ := checks y i
    obtain ⟨b,n⟩ := candidate cones i
    have s := skew y i
    obtain ⟨j,a⟩ := (ObserverFlux.test s b n f t).mp
      ((ObserverFlux.reading _ b n f t).mp r)
    simp only [a,cones.scale i,show g.tensor S.k S.l = 1 from S.kl,α]
    ring
  rintro ⟨w,r⟩ y i
  let O : W := (1,0)
  have f : Future O := by simp [O,Future]
  have t := g.clock_unit
  obtain ⟨b,n⟩ := candidate cones i
  refine ⟨O,f,t,(ObserverFlux.reading _ b n f t).mpr ?_⟩
  obtain ⟨u,a⟩ := cones.surjective p i O
  rw [← a,r y i,S.kk,mul_zero]

end Sheet
end
end Radar.Optics
