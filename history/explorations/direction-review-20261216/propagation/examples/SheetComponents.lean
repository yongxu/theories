import SheetCompass
import SheetIdentities

/-! Calculate the four measured components for an arbitrary
potential, then evaluate their difference for the classified family. -/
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

variable {b : ℝ × V} (d : S.Second b)

theorem along (i : x ∈ S.zone) :
    (S.device d).along (S.curvature m x) = S.bb m x := by
  change g.tensor (S.curvature m x S.k S.l S.k) S.l = _
  simp [S.tidal_reading m i,S.kl,S.lk,S.kk,S.ll,S.h_k,S.h_l]

theorem first_cross (i : x ∈ S.zone) :
    (S.device d).first (S.curvature m x) = S.cross m x := by
  change g.tensor (S.curvature m x S.k S.a S.l) S.a = _
  simp [S.tidal_reading m i,S.read_zero,S.kk,S.kl,S.lk,S.ka,S.la,S.h_k,S.h_l,S.h_a,S.aa,S.al]

theorem other_cross (i : x ∈ S.zone) :
    (S.device d).second (S.curvature m x) = S.cross m x := by
  change g.tensor (S.curvature m x S.l b S.k) b = _
  have r : S.H b b = -1 := by rw [S.h_apply,d.onPlane,d.unit]
  have s : S.H b S.k = 0 := by rw [S.h_sym,S.h_k]
  simp [S.tidal_reading m i,S.read_zero,S.kk,S.kl,S.lk,S.ll,d.first,d.last,
    S.h_k,S.h_l,r,s]

theorem across (i : x ∈ S.zone) :
    (S.device d).across (S.curvature m x) = -2*S.weight m x := by
  change -g.tensor (S.curvature m x S.a b S.a) b = _
  have r : S.H b b = -1 := by rw [S.h_apply,d.onPlane,d.unit]
  have s : S.H b S.a = 0 := by rw [S.h_sym,S.h_a,d.pol]
  simp [S.tidal_reading m i,S.read_zero,S.Q_read,S.ka,S.la,d.first,d.last,
    S.h_a,S.aa,d.pol,r,s]

theorem difference (i : x ∈ S.zone) :
    (S.device d).difference (S.curvature m x) =
    S.bb m x - 2*S.cross m x - 2*S.weight m x := by
  rw [Compass.difference,S.along m d i,S.first_cross m d i,S.other_cross m d i,S.across m d i]
  ring

theorem contrast (M : Mass) (Λ : ℝ) (i : x ∈ S.zone)
    (e : ∀ s r : ℝ, 0 < r → m.value (s,r) = (M.make Λ).value (s,r)) :
    (S.device d).difference (S.curvature m x) = 6*M.value (S.α x) / S.β x^3 := by
  have p : 0 < S.β x := i
  obtain ⟨_,a,b⟩ := partials m e (S.α x) _ p
  rw [S.difference m d i]
  simp only [bb,cross,weight,c,Sheet.b,δ,B,coord,e _ _ p,a,b,M.dsize Λ _ p,M.dsize2 Λ _ p]
  simp only [Mass.make]
  field_simp
  ring

end Sheet
end
end Radar.Optics
