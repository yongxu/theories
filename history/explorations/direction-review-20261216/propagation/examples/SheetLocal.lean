import SheetObserver

/-! An observer can test the Einstein equation inside this metric
family without using coordinate values or a synchronized clock. The
possibility of unseen directions remains explicit. -/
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

def LocalLaw (q : W → ℝ) (j Λ : ℝ) (x v : W) :=
  S.response m d x v = j*S.matter q x v v ∧
  S.axisValue m d x = S.sectionValue m d x ∧
  2*S.mixedValue m d x + S.sectionValue m d x = Λ

theorem local_iff (n : S.active = 2) (i : x ∈ S.zone) (p : 0 < S.α v)
    (q : W → ℝ) (j Λ : ℝ) :
    S.FieldLaw m x (S.matter q x) (2*j) Λ ↔
      S.LocalLaw m d q j Λ x v ∧ (Λ = 0 ∨ S.Full) := by
  rw [S.matter_eq]
  change S.LightLaw m x (q x) j Λ ↔ _
  rw [S.light_iff m n,LocalLaw,S.source_test m d i p,axisValue,sectionValue,mixedValue,
    S.along m d i,S.across m d i,S.first_cross m d i,baseRic,sideRic,n]
  constructor
  · rintro ⟨a,b,c,r⟩
    exact ⟨⟨a,by linarith only [b,c],by linarith only [b]⟩,r⟩
  rintro ⟨⟨a,b,c⟩,r⟩
  exact ⟨a,by linarith only [c],by linarith only [b,c],r⟩

theorem local_source (i : x ∈ S.zone) (p : 0 < S.α v)
    {q : (ℝ × V) → ℝ} {j Λ : ℝ} (s : S.Solution m q j Λ)
    {y : ℝ × V} (h : y ∈ S.zone) (lit : q y ≠ 0) :
    S.LocalLaw m d q j Λ x v :=
  ((S.local_iff m d (s.active_two h lit) i p q j Λ).mp (s.gravity x i)).1

theorem unique_source (p : 0 < S.α v)
    {q : (ℝ × V) → ℝ} {j k Λ M : ℝ} (lit : q x ≠ 0)
    (a : S.LocalLaw m d q j Λ x v) (r : S.LocalLaw m d q k M x v) : j = k ∧ Λ = M := by
  have pos : 0 < S.matter q x v v := by
    rw [S.observed]
    exact mul_pos (sq_pos_of_ne_zero lit) (sq_pos_of_ne_zero p.ne')
  exact ⟨mul_right_cancel₀ pos.ne' (a.1.symm.trans r.1),a.2.2.symm.trans r.2.2⟩

end Sheet
end
end Radar.Optics
