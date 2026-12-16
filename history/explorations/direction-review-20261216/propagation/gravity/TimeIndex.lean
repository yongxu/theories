import Observers
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecificLimits.Basic

/-! No prior split as time times space in this theorem. A closed
choice of future cannot orient a positive two-plane. The hypothesis
that it covers all non-spacelike vectors is essential. -/
namespace Radar
noncomputable section
open Set Filter Topology

abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Oriented (Q : Form E) (C : Set E) : Prop where
  symmetric : ∀ x y, Q x y = Q y x
  closed : IsClosed C
  scales : ∀ x ∈ C, ∀ s : ℝ, 0 ≤ s → s • x ∈ C
  sharp : ∀ x ∈ C, -x ∈ C → x = 0
  covers : ∀ x, 0 ≤ Q x x → x ∈ C ∨ -x ∈ C

namespace Oriented
variable {Q : Form E} {C : Set E} (h : Oriented Q C)
include h

theorem entire_line {u : E} (inside : u ∈ C) (v : E) (timelike : ∀ s : ℝ,
    0 < Q (u+s • v) (u+s • v)) (s : ℝ) : u+s • v ∈ C := by
  let f := fun t : ℝ => u+t • v
  have cont : Continuous f := by unfold f; fun_prop
  have eq : (f ⁻¹' C)ᶜ = (fun t => -(f t)) ⁻¹' C := by
    ext t
    change f t ∉ C ↔ -f t ∈ C
    refine ⟨fun n => (h.covers (f t) (timelike t).le).resolve_left n,fun b a => ?_⟩
    have pos : 0 < Q (f t) (f t) := timelike t
    simp [h.sharp _ a b] at pos
  have cl : IsClopen (f ⁻¹' C) :=
    ⟨h.closed.preimage cont,isClosed_compl_iff.mp (by rw [eq]; exact h.closed.preimage cont.neg)⟩
  have full := cl.eq_univ ⟨0,by simpa [f]⟩
  exact (show s ∈ f ⁻¹' C by rw [full]; trivial)

theorem end_of_line {u v : E} (line : ∀ s : ℝ, u+s • v ∈ C) : v ∈ C := by
  have t := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
    (tendsto_const_nhds (x := u))).add (tendsto_const_nhds (x := v))
  rw [zero_smul,zero_add] at t
  apply h.closed.mem_of_tendsto t
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n p
  have k := h.scales _ (line n) _ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
  rw [smul_add,inv_smul_smul₀ (Nat.cast_ne_zero.mpr p.ne' : (n:ℝ) ≠ 0)] at k
  exact k

theorem index_one {u : E} (inside : u ∈ C) (p : 0 < Q u u)
    {v : E} (perp : Q u v = 0) (ne : v ≠ 0) : Q v v < 0 := by
  by_contra! n
  have line (s : ℝ) : u+s • v ∈ C := by
    apply h.entire_line inside
    intro t
    simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,h.symmetric v u,perp]
    linarith [mul_nonneg (sq_nonneg t) n]
  have opp (s : ℝ) : u+s • (-v) ∈ C := by simpa using line (-s)
  exact ne (h.sharp _ (h.end_of_line line) (h.end_of_line opp))

end Oriented
end
end Radar
