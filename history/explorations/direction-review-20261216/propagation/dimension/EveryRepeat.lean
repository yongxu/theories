import MeasuredFour

/-! When the direct rate agrees with the round-trip time,
one set of labels works for both tables at EVERY positive multiplier. -/
namespace Relay.Medium
noncomputable section
open Filter Topology Set Radar Radar.CausalCuts
variable {G W I O T V : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : Medium L P)

def BothTables {J : Type*} (p : J → ℤ × G) (y z : Set J → ℤ × G) (m : ℕ) :=
  Table M.SendsBefore p y z m ∧ Table M.ReturnsBefore p y z m

theorem send_rescale (X Y : ℤ × G) (m b : ℕ) :
    M.SendsBefore (b • X) (b • Y) m ↔ M.SendsBefore X Y (m*b) := by
  rw [M.send_bill,M.send_bill]
  simp only [Prod.smul_fst,Prod.smul_snd,← smul_sub,Travel.bill,← mul_smul,
    nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_assoc,mul_sub]

theorem trip_rescale (X Y : ℤ × G) (m b : ℕ) :
    M.ReturnsBefore (b • X) (b • Y) m ↔ M.ReturnsBefore X Y (m*b) := by
  rw [M.return_bill,M.return_bill]
  simp only [Prod.smul_fst,Prod.smul_snd,← smul_sub,← smul_neg,Travel.bill,← mul_smul,
    nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  ring_nf

theorem every_repeat {J : Type*} [Finite J]
    (even : ∀ x, M.clock.rate x = M.clock.gauge.radar.time x)
    (a : Allows M.DirectTest J) :
    ∃ (p : J → ℤ × G) (y z : Set J → ℤ × G),
      ∀ m : ℕ, 0 < m → M.BothTables p y z m := by
  obtain ⟨p,h⟩ := a
  choose y e using fun A => (h A).1
  choose z f using fun A => (h A).2
  have eq (u v) : M.RoundTest u v ↔ M.DirectTest u v := by
    rw [(M.forward_cost _ _).1,(M.round_cost _ _).1,even]
  have r : ∀ᶠ m in atTop, M.BothTables p y z m := by
    apply Eventually.and
    · exact (CausalCuts.common (R := M.DirectTest) (P := M.SendsBefore) (fun _ _ => Iff.rfl)
        (fun u v => (M.forward_cost u v).2) p y z).mono
        (fun _ t => t.mpr fun A i => ⟨e A i,f A i⟩)
    exact (CausalCuts.common (R := M.RoundTest) (P := M.ReturnsBefore) (fun _ _ => Iff.rfl)
      (fun u v => (M.round_cost u v).2) p y z).mono
      (fun _ t => t.mpr fun A i => ⟨(eq _ _).trans (e A i),(eq _ _).trans (f A i)⟩)
  obtain ⟨b,hb⟩ := eventually_atTop.1 r
  refine ⟨fun i => b • p i, fun A => b • y A, fun A => b • z A,fun m hm => ?_⟩
  obtain ⟨u,v⟩ := hb (m*b) (Nat.le_mul_of_pos_left _ hm)
  exact ⟨fun A i => ⟨(M.send_rescale _ _ _ _).trans (u A i).1,
    (M.send_rescale _ _ _ _).trans (u A i).2⟩,fun A i =>
    ⟨(M.trip_rescale _ _ _ _).trans (v A i).1,(M.trip_rescale _ _ _ _).trans (v A i).2⟩⟩

end
end Relay.Medium
