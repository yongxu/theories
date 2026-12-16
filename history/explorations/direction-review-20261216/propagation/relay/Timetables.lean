import DelayClock

/-! Test the finite horizon using actual universal transmission
protocols between arbitrary sites. No finite list of user probes,
nor even the complete table below the budget, distinguishes the two. -/
namespace Relay
noncomputable section
variable {G W I O T : Type*} [AddCommGroup G] {S : Survey W I O} {L : Lab W}
  {P : G → T → Port S} (M : Medium L P)

theorem Medium.sends (x y : G) (n : ℕ) :
    Delivers L n (P x M.ref) (P y M.ref) ↔ M.clock.ticks (y-x) ≤ n := by
  constructor
  · intro h
    apply (duration_le _).mpr
    have t := M.translate h (-x)
    rwa [neg_add_cancel,add_comm (-x) y,← sub_eq_add_neg] at t
  · intro h
    have k := M.translate ((duration_le (M.reach (y-x))).mp h) x
    rwa [add_zero,add_comm x,sub_add_cancel] at k

namespace Travel
variable (D E : Travel G)

theorem clock_eq (sep : D.Separated) : (D.realize sep).clock = D := by
  have h := funext (D.realizes sep)
  have ext {A B : Travel G} (eq : A.ticks = B.ticks) : A = B := by
    cases A; cases B; cases eq; rfl
  exact ext h

theorem table (s : D.Separated) (t : E.Separated) (B : ℕ) {k : ℕ} (h : k ≤ B) (x y : G) :
    Delivers (D.hide E B).wiring k (floorPort x ()) (floorPort y ()) ↔
    Delivers (E.hide D B).wiring k (floorPort x ()) (floorPort y ()) := by
  let F := (D.hide E B).realize (D.hidden_sep E B s)
  let H := (E.hide D B).realize (E.hidden_sep D B t)
  refine (F.sends x y k).trans (Iff.trans ?_ (H.sends x y k).symm)
  rw [show F.clock = _ from (D.hide E B).clock_eq _,show H.clock = _ from (E.hide D B).clock_eq _]
  exact D.same_below E B _ h

theorem logs (F : Finset G) (n : ℕ) :
    ∃ B ≥ n, ∀ x ∈ F, (D.hide E B).ticks x = (E.hide D B).ticks x := by
  let B := max n (F.sup (fun x => max (D.ticks x) (E.ticks x)))
  refine ⟨B,le_max_left _ _,fun x m => ?_⟩
  have bound : max (D.ticks x) (E.ticks x) ≤ B :=
    (Finset.le_sup (f := fun y => max (D.ticks y) (E.ticks y)) m).trans (le_max_right _ _)
  have p := (D.hidden_low E B x le_rfl).mpr (max_le_iff.mp bound)
  have q := (D.same_below E B x le_rfl).mp p
  exact le_antisymm ((D.same_below E B x q).mpr le_rfl) ((D.same_below E B x p).mp le_rfl)

end Travel
end
end Relay
