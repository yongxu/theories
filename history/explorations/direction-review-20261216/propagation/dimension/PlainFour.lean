import OrdinaryTies
import SharpGuard

/-! Replacing just the tie rule restores the four-event bound,
even for the inclusive test. All labels are fixed once. -/
namespace Relay.Deadline
noncomputable section
open Set Lattice Filter Radar Radar.CausalCuts

open Guard

theorem shifted {X Y : ℤ × Grid 3} {yes : Prop}
    (q : WithSlack (direct system.clock) 2 X Y yes) :
    (Flat (register (grid 3) 0 X) (register (grid 3) 0 (Guard.shift (-2) Y)) ↔ yes) ∧
    (Flat (register (grid 3) 0 (Guard.shift 2 X)) (register (grid 3) 0 Y) ↔ yes) := by
  have p : ‖grid 3 (Y.2-X.2)‖ ≤ direct system.clock (Y.2-X.2) ∧
      direct system.clock (Y.2-X.2) ≤ ‖grid 3 (Y.2-X.2)‖ + 1 := by
    rw [system_clock]
    exact close _
  simp only [Flat,Radar.Future,register,Guard.shift,Prod.snd_sub,Prod.fst_sub,
    Int.cast_add,Int.cast_neg,Int.cast_ofNat,← map_sub,Pi.zero_apply,sub_zero]
  constructor <;> constructor
  · intro t
    by_contra k
    linarith [q.2 k,p.2]
  · intro t
    linarith [q.1 t,p.1]
  · intro t
    by_contra k
    linarith [q.2 k,p.2]
  intro t
  linarith [q.1 t,p.1]

theorem standard_result (n : ℕ) :
    (∃ (p : Fin n → ℤ × Grid 3) (y z : Set (Fin n) → ℤ × Grid 3),
      ∀ m : ℕ, 0 < m → Table standard.SendsBy p y z m ∧ Table standard.ReturnsBy p y z m)
      ↔ n ≤ 4 := by
  constructor
  · rintro ⟨p,y,z,u⟩
    have h := (u 1 (by decide)).1
    have a : Allows (Flat (V := E 3)) (Fin n) :=
      ⟨register (grid 3) 0 ∘ p,fun A => ⟨
        ⟨register (grid 3) 0 (y A),fun i =>
          (plain_at _ _ (m := 1) (by decide)).1.symm.trans (h A i).1⟩,
        ⟨register (grid 3) 0 (z A),fun i =>
          (plain_at _ _ (m := 1) (by decide)).1.symm.trans (h A i).2⟩⟩⟩
    rw [capacity (euclidean 3),finrank_euclideanSpace_fin] at a
    exact a
  intro le
  obtain ⟨p,y,z,r⟩ := (guard_limit n 2).mpr (Or.inr le)
  refine ⟨p,fun A => Guard.shift (-2) (y A),fun A => Guard.shift 2 (z A),fun m ok => ?_⟩
  have hit A i := (plain_at _ _ ok).1.trans (shifted (r A i).1).1
  have start A i := (plain_at _ _ ok).1.trans (shifted (r A i).2).2
  exact ⟨fun A i => ⟨hit A i,start A i⟩,
    fun A i => ⟨(plain_at _ _ ok).2.trans (hit A i),(plain_at _ _ ok).2.trans (start A i)⟩⟩

end
end Relay.Deadline
