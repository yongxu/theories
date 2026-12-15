import SheetDirection

/-! Once the paired stress weights and the constancy of the
scale follow, one positive reading by a matched unit observer
decides calibration. The two routes to these facts share this step. -/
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
  {q : (ℝ × V) → ℝ} {j Λ : ℝ} {r s t : V} (h : g.Basis3 r s t)
  {H : LocalFrame Z (ℝ × V)} {C : Overlap (S.frame m) H}
  {B : Z → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

omit [FiniteDimensional ℝ V] in
theorem phase_ne_zero (S : Sheet g) (future : Future v) (unit : g.tensor v v = 1) :
    S.α v ≠ 0 := by
  intro z
  have a : S.k ≠ 0 := by
    intro l
    have u : g.tensor S.k S.l = 1 := S.kl
    simp [l] at u
  have b := g.oriented.index_one future (unit.symm ▸ zero_lt_one : 0 < g.tensor v v)
    ((g.tensor_symm v S.k).trans z) a
  exact (show g.tensor S.k S.k = 0 from S.kk).not_lt b

theorem positive_reading (S : Sheet g) (lit : q x ≠ 0) (future : Future v)
    (unit : g.tensor v v = 1) : 0 < S.matter q x v v := by
  rw [S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,← sq]
  exact mul_pos (sq_pos_of_ne_zero lit) (sq_pos_of_ne_zero (S.phase_ne_zero future unit))

namespace Solution
variable (d : S.Solution m q j Λ) (p : g.Basis3 e a b) (cones : C.SameCones g)
include d cones p

variable {κ : ℝ} {T : Field Z V} {w : (ℝ × V) → ℝ}
  (align : ∀ y ∈ S.zone, ∀ u v, T (C.atPoint y) (C.matrix y u) (C.matrix y v) =
    w y * S.α u * S.α v)
  (weights : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S.zone, C.factor g y = c ∧ κ*w y = 2*j*q y^2)
include align weights

omit d in
theorem normalized_energy :
    ∃ c : ℝ, 0 < c ∧ ∀ y ∈ S.zone, C.factor g y = c ∧
      ∀ v, let z := ((cones.units p).normal C).matrix y v
           c * (κ * T (C.atPoint y) z z) = 2*j * S.matter q y v v := by
  obtain ⟨c,a,r⟩ := weights
  refine ⟨c,a,fun y b => ⟨(r y b).1,?_⟩⟩
  intro v
  have u := (r y b).2
  have k := cones.relation p b
  rw [(r y b).1] at k
  dsimp only
  rw [LocalFrame.Units.matrix,S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,
    smul_eq_mul,flux_apply]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,align y b,α]
  linear_combination
    (κ*w y * g.tensor S.k v * g.tensor S.k v) * k +
    (g.tensor S.k v * g.tensor S.k v) * u

theorem one_energy (i : x ∈ S.zone) (lit : q x ≠ 0) (v : W)
    (future : Future v) (unit : g.tensor v v = 1) :
    let z := ((cones.units p).normal C).matrix x v
    Future z ∧ g.tensor z z = 1 ∧ 0 < S.matter q x v v ∧
    (C.Calibrated g ↔ κ * T (C.atPoint x) z z = 2*j * S.matter q x v v) := by
  have t := cones.normalized p
  refine ⟨(t.future.test i v).mp future,(t.iso i v v).trans unit,?_⟩
  have pos := S.positive_reading lit future unit
  obtain ⟨c,_,r⟩ := normalized_energy (p := p) cones align weights
  have a := (r x i).2 v
  refine ⟨pos,?_⟩
  constructor
  · intro b
    have e := (r x i).1.symm.trans (b.tick x i)
    simpa only [e,one_mul] using a
  intro b
  have nz := (mul_pos (mul_pos zero_lt_two d.positive) pos).ne'
  have e : c = 1 := mul_right_cancel₀ nz (by rw [one_mul,← b];exact a.trans b.symm)
  exact ⟨cones,fun y u => (r y u).1.trans e⟩

end Solution
end Sheet
end
end Radar.Optics
