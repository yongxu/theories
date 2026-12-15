import SheetTraceFlow
import SheetExpansionRate

/-! The metric coefficient of Ricci is allowed to be an
unknown constant. The dark set of the comparison solution is
not supplied, even on open zero-mass regions. -/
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

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ}

namespace Solution
variable (d : S.Solution m q j Λ)
include d

variable (n : S.active = 2) (h : S.Aligned m p A)
include n h

variable {L : ℝ} (fixed : ∀ y ∈ S.zone, A.frame.ricci p y S.l S.k = L)
include fixed

theorem off_trace (i : x ∈ S.zone) {t : ℝ} (z : A.Shape p x S.k t) :
    t * S.rescaledOpening m p A x = 0 := by
  have j := d.trace_flow n h i z
  rw [(S.frame m).D_congr i (g := fun _ => L) fixed] at j
  have e : (S.frame m).D S.l (fun _ => L) x = 0 := by simp [LocalFrame.D]
  rw [e] at j
  unfold rescaledOpening
  linarith only [j]

theorem while_expanding : A.ScalarOn p (A.level p S.k S.l) (S.expanding m p A) := by
  refine ⟨fun _ i => i.1,S.expanding_open m p A,fun _ i => A.smooth_level p i _ _,?_⟩
  intro y i v
  obtain ⟨t,z⟩ := h y i.1
  have u := (mul_eq_zero.mp (d.off_trace n h fixed i.1 z)).resolve_right i.2
  rw [z.value S.kk S.lk,u,zero_mul,zero_smul,add_zero]

theorem fixed_gradient (i : x ∈ S.zone) (lit : q x ≠ 0) :
    ∀ y ∈ S.zone, A.grad p y = 0 := by
  have w := d.flat_jet i lit h
  exact (d.while_expanding n h fixed).propagate (fun _ t r => opened_at t r)
    i (by simp [LocalFrame.Units.level,w.2]) w.1

end Solution
end Sheet
end
end Radar.Optics
