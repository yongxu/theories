import SheetFalloff
import SheetSource

/-! Check both field equations on the whole region for one coupling
and one cosmological constant. The energy entering the source is
measured on the same field that solves Maxwell. -/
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

variable (q : (ℝ × V) → ℝ) (j Λ : ℝ)

def matter : Field W V := fun x => stress g (S.emitter q x)

theorem matter_eq (x : W) :
    S.matter q x = q x^2 • flux g S.k := S.energy q x

structure Solution : Prop where
  positive : 0 < j
  regular : ∀ z ∈ S.zone, DifferentiableAt ℝ q z
  free : ∀ z ∈ S.zone, S.Free m q z
  gravity : ∀ z ∈ S.zone, S.FieldLaw m z (S.matter q z) (2*j) Λ

variable {S m q j Λ}

theorem Solution.source (p : S.Solution m q j Λ) (i : x ∈ S.zone) :
    S.LightLaw m x (q x) j Λ := by
  simpa only [LightLaw,← S.matter_eq] using p.gravity x i

theorem Solution.active_two (p : S.Solution m q j Λ) (i : x ∈ S.zone)
    (lit : q x ≠ 0) : S.active = 2 :=
  (((S.source_free m q i (p.regular x i)).mp (p.free x i)).2.resolve_right lit)

theorem Solution.four (p : S.Solution m q j Λ) (i : x ∈ S.zone)
    (lit : q x ≠ 0) (nz : Λ ≠ 0) : Module.finrank ℝ (W) = 4 :=
  S.lit_four m (p.active_two i lit) (p.source i) nz

variable {e a b : V} (p : g.Basis3 e a b)
open Horizon

theorem Solution.smooth (d : S.Solution m q j Λ) :
    ((S.frame m).patch p).Smooth (S.matter q) := by
  intro z h v w
  simp only [S.matter_eq,LinearMap.smul_apply,smul_eq_mul]
  exact ((d.regular z h).pow 2).mul_const _

theorem Solution.balance (K : Constants) (d : S.Solution m q (K.coupling/2) Λ)
    {c : ℝ} {t : ℕ → ℝ} (pos : 0 < c) (past : Tendsto t atTop (𝓝[<] (0:ℝ))) :
    ((S.frame m).patch p).Conserved e a b (S.matter q) ∧
      (S.frame m).NineGaps p (S.matter q) K c t := by
  have law := (S.equation m p _ _ _).mpr d.gravity
  rw [mul_div_cancel₀ _ two_ne_zero] at law
  have smooth := d.smooth p
  exact ⟨((S.frame m).patch p).must_conserve p ((S.frame m).ricci_differentiable p)
    smooth ((S.frame m).contracted_bianchi p) K.positive.ne' law,
    (LocalFrame.gaps_iff K smooth pos past).mpr (((S.frame m).patch p).gives_nine p law)⟩

end Sheet
end
end Radar.Optics
