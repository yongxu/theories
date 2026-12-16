import SheetFixed

/-! The last independent component of the curvature
commutator. It detects the radiation part of the Hessian through
the expansion rate. -/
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

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

theorem mixed (m : Potential) (p : g.Basis3 e a b) (i : x ∈ S.zone) (v : W) :
    S.pol ((S.frame m).riem p x S.a S.l v) =
      -(S.J m x * S.α v + S.cross m x * S.β v) := by
  change g.tensor S.a _ = _
  rw [g.tensor_symm,S.match_riem m p i,S.tidal_reading m i,S.h_sym v S.a]
  simp only [S.ka,S.la,S.kl,S.ll,S.h_l,S.h_a,S.aa,Q₀,LinearMap.sub_apply,
    LinearMap.smul_apply,S.pl,smul_zero,sub_zero,S.Q_read]
  ring

theorem Aligned.transport (d : S.Aligned m p A) (i : x ∈ S.zone)
    {t : ℝ} (h : A.Shape p x S.k t) :
    S.pol ((S.frame m).riem p x S.a S.l (A.grad p x)) =
      (S.frame m).D S.l (A.level p S.k S.l) x - t * S.δ x := by
  have y : g.tensor S.a ((S.frame m).omega p x S.a S.k) = -S.δ x := by
    rw [S.match_omega m p i,S.Ωk,S.L_apply,S.ka,mul_zero,zero_smul,zero_add,
      S.pa,map_smul,smul_eq_mul,show g.tensor S.a S.a = -1 from S.aa]
    ring
  have der := LocalFrame.Units.side_deriv (F := S.frame m) (p := p) (A := A)
    (k := S.k) (l := S.l) (z := S.a) i d S.kk S.lk S.ak
  change g.tensor S.a _ = _
  rw [A.exchange p i,map_sub,map_sub,map_add,map_add,der,der,
    h.side S.kk S.lk (show g.tensor S.a S.k = 0 from S.ak),h.value S.kk S.lk,
    h.value S.kk S.lk,← (S.frame m).torsion p x S.a S.l]
  simp only [map_sub,map_add,map_smul,smul_eq_mul,y,
    show g.tensor S.a S.l = 0 from S.al,show g.tensor S.a S.a = -1 from S.aa,
    show g.tensor S.k S.l = 1 from S.kl,show g.tensor S.k S.a = 0 from S.ka]
  ring

end Sheet
end
end Radar.Optics
