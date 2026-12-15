import MeetSlack

/-! The same bound on one-way ticks applies to the average of
the outward and return bills. The clocks need not be synchronized. -/
namespace Relay.Guard
noncomputable section
open Filter Topology Set Radar.CausalCuts
variable {G J : Type*} [AddCommGroup G]
local notation "Label" => ℤ × G
variable {q : G → ℝ} {c : Gauge G} {b : ℝ}

def direct (D : Travel G) (x : G) : ℝ := D.ticks x
def round (D : Travel G) (x : G) := (direct D x + direct D (-x))/2

theorem outbound (D : Travel G) : Tracks (direct D) D.gauge := by
  refine ⟨fun x => ?_,D.limit⟩
  simpa only [Travel.bill,one_smul,Nat.cast_one,div_one] using
    D.no_larger x (n := 1) (by decide)

theorem return_trip (D : Travel G) : Tracks (round D) D.gauge.radar := by
  refine ⟨fun x => ?_,fun x => ?_⟩
  · exact div_le_div_of_nonneg_right
      (add_le_add ((outbound D).lower _) ((outbound D).lower _)) (by norm_num : (0:ℝ) ≤ 2)
  have eq (n : ℕ) : round D (n • x)/n = (D.bill x n/n + D.bill (-x) n/n)/2 := by
    unfold round direct Travel.bill
    rw [smul_neg,← add_div,div_right_comm]
  simp only [eq]
  exact ((D.limit x).add (D.limit (-x))).div_const _

theorem round_lag {D : Travel G} (h : Ahead (direct D) D.gauge b) :
    Ahead (round D) D.gauge.radar b := by
  intro x
  change (direct D x + direct D (-x))/2 ≤ (D.gauge.time x + D.gauge.time (-x))/2 + b
  linarith [h x,h (-x)]

end
end Relay.Guard
