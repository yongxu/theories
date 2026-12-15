import Timetables
import RoundTrip
import TwoSidedCuts

/-! Put the same integer multiplier on station addresses and on
the available budget. Strict delivery is witnessed by a finite
protocol. A round trip always starts and ends at one station. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

def SendsBefore (X Y : ℤ × G) (m : ℕ) :=
  ∃ k : ℕ, Delivers L k (P (m • X.2) M.ref) (P (m • Y.2) M.ref) ∧
    (k:ℝ) < m * ((Y.1:ℝ)-X.1)

def ReturnsBefore (X Y : ℤ × G) (m : ℕ) :=
  ∃ k l : ℕ, Delivers L k (P (m • X.2) M.ref) (P (m • Y.2) M.ref) ∧
    Delivers L l (P (m • Y.2) M.ref) (P (m • X.2) M.ref) ∧
      (k:ℝ) + l < m * (2 * ((Y.1:ℝ)-X.1))

def DirectTest (X Y : ℤ × G) := ∃ m : ℕ, 0 < m ∧ M.SendsBefore X Y m
def RoundTest (X Y : ℤ × G) := ∃ m : ℕ, 0 < m ∧ M.ReturnsBefore X Y m

theorem send_bill (X Y : ℤ × G) (m : ℕ) :
    M.SendsBefore X Y m ↔ M.clock.bill (Y.2-X.2) m < m * ((Y.1:ℝ)-X.1) := by
  unfold SendsBefore Travel.bill
  rw [smul_sub]
  simp only [M.sends]
  exact ⟨fun ⟨_,a,b⟩ => lt_of_le_of_lt (Nat.cast_le.mpr a) b,fun h => ⟨_,le_rfl,h⟩⟩

theorem return_bill (X Y : ℤ × G) (m : ℕ) :
    M.ReturnsBefore X Y m ↔ M.clock.bill (Y.2-X.2) m + M.clock.bill (-(Y.2-X.2)) m <
      m * (2 * ((Y.1:ℝ)-X.1)) := by
  unfold ReturnsBefore Travel.bill
  rw [neg_sub,smul_sub,smul_sub]
  simp only [M.sends]
  exact ⟨fun ⟨_,_,a,b,c⟩ => lt_of_le_of_lt
    (add_le_add (Nat.cast_le.mpr a) (Nat.cast_le.mpr b)) c,fun h => ⟨_,_,le_rfl,le_rfl,h⟩⟩

end
end Relay.Medium
