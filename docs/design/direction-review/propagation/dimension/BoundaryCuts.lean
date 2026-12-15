import CutMargin

/-! Changing how a lightlike arrival is counted changes individual
answers. It preserves the families admitting all two-sided cuts. -/
namespace Radar.CausalCuts
noncomputable section
open Set Module
variable {V : Type*} [NormedAddCommGroup V]
local notation "W" => ℝ × V
variable {I : Type*} {p : I → ℝ × V}

open Filter Topology
variable [Finite I]

theorem from_flat (h : Splits Flat p) : Strict p := by
  apply shift (f := id) h
  intro x y
  by_cases b : Flat x y
  · have a := (flat_iff x y).mp b
    filter_upwards [self_mem_nhdsWithin] with t r
    have q : 0 < lead x y + id t := add_pos_of_nonneg_of_pos a r
    exact ⟨q.ne',iff_of_true q b⟩
  have a := not_le.mp ((flat_iff x y).not.mp b)
  filter_upwards [(eventually_lt_nhds (neg_pos.mpr a)).filter_mono
    nhdsWithin_le_nhds] with t j
  have q : lead x y + id t < 0 := by change t < _ at j; change lead x y + t < 0; linarith
  exact ⟨q.ne,iff_of_false q.not_gt b⟩

theorem from_early (h : Splits Early p) : Strict p := by
  apply shift (f := fun t => -t) h
  intro x y
  by_cases b : Early x y
  · have a : 0 < lead x y := b
    filter_upwards [(eventually_lt_nhds a).filter_mono nhdsWithin_le_nhds] with t j
    have q : 0 < lead x y + -t := by linarith
    exact ⟨q.ne',iff_of_true q b⟩
  have a : lead x y ≤ 0 := le_of_not_gt b
  filter_upwards [self_mem_nhdsWithin] with t r
  have q : lead x y + -t < 0 := add_neg_of_nonpos_of_neg a (neg_neg_of_pos r)
  exact ⟨q.ne,iff_of_false q.not_gt b⟩

theorem early_iff : Splits Early p ↔ Splits Flat p :=
  ⟨fun h => (from_early h).flat,fun h => (from_flat h).early⟩

end
end Radar.CausalCuts
