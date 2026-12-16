import SettlementTree
import CausalHeight

/-!
# TreeHeight: Intrinsic Causal Height on the Settlement Tree

Computes the exact intrinsic causal height `height H e` (longest strict causal predecessor chain
length) for events in the settlement tree presentation `H := Settlement.laws.presentation`, without
attaching external workload or job-index labels:
- `intrinsic_height`: any event freshly added along a one-step move `x → y` has causal height
  equal to `rank x`.
- `prior_rank`, `active_rank`, `closed_rank`: exact causal heights of events located at
  `Site.prior n`, `Site.active n j`, and `Site.closed n j`.

Scope note: these equalities hold for the settlement tree presentation `H` (a tree with unique
predecessors and unit-step `rank`), not for arbitrary non-tree presentations.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System
open Site

private theorem height_of_at_cut {x y : Site} {d : Settlement.Event}
    (hx : (∀ e, H.seen x e → height H e < rank x) ∧
      (rank x = 0 ∨ ∃ e, H.seen x e ∧ height H e + 1 = rank x))
    (hd : AddsOne H d x y) :
    height H d = rank x := by
  have hle : height H d ≤ rank x := by
    rcases height_cases H d with h0 | ⟨c, hcd, hc⟩
    · rw [h0]
      exact Nat.zero_le (rank x)
    · rw [← hc]
      have hxc : H.seen x c := by
        rcases (hd.seen c).mp (H.down y hcd hd.2.2) with hxc | hEq
        · exact hxc
        · subst hEq
          exact False.elim (H.net.precIrrefl _ hcd)
      exact Nat.succ_le_of_lt (hx.1 c hxc)
  have hge : rank x ≤ height H d := by
    rcases hx.2 with h0 | ⟨e, hxe, he⟩
    · rw [h0]
      exact Nat.zero_le (height H d)
    · have hed : H.net.prec e d := by
        refine ⟨?_, ?_⟩
        · have hex : process.Reach e.val x := hxe
          have hxy : process.Reach x y := Reach.ofStep hd.1
          rw [dest hd]
          exact hex.trans hxy
        · intro hEq
          exact hd.2.1 (hEq ▸ hxe)
      rw [← he]
      exact height_lt hed
  exact Nat.le_antisymm hle hge

private theorem at_cut (x : Site) :
    (∀ e, H.seen x e → height H e < rank x) ∧
    (rank x = 0 ∨ ∃ e, H.seen x e ∧ height H e + 1 = rank x) := by
  have hreach : process.Reach Site.start x := laws.rooted x
  induction hreach with
  | refl =>
    refine ⟨fun e he => False.elim (not_start e he), Or.inl rfl⟩
  | tail _ hstep ih =>
    rcases available hstep with ⟨d, hd⟩
    have hhd := height_of_at_cut ih hd
    have hrank := rank_step hstep
    refine ⟨?_, Or.inr ⟨d, hd.2.2, ?_⟩⟩
    · intro e he
      rcases (hd.seen e).mp he with hye | hEq
      · rw [hrank]
        exact Nat.lt_trans (ih.1 e hye) (Nat.lt_succ_self _)
      · rw [hEq, hhd, hrank]
        exact Nat.lt_succ_self _
    · rw [hhd, hrank]

/-- Any freshly added event in a one-step transition of the settlement tree has causal height
equal to the rank of its source site. -/
theorem intrinsic_height {e : Settlement.Event} {x y : Site}
    (a : AddsOne H e x y) : height H e = rank x :=
  height_of_at_cut (at_cut x) a

private theorem height_of_move {e : Settlement.Event} {x y : Site}
    (mv : Move x y) (he : e.val = y) : height H e = rank x := by
  rcases available mv with ⟨d, hd⟩
  have hEq : d = e := Subtype.ext ((dest hd).trans he.symm)
  rw [← hEq]
  exact intrinsic_height hd

/-- An intrinsic event at `Site.prior n` has causal height `n`. -/
theorem prior_rank {e : Settlement.Event} {n : Nat} (he : e.val = Site.prior n) :
    height H e = n := by
  cases n with
  | zero => exact height_of_move Move.beginRun he
  | succ m => exact height_of_move (Move.grow m) he

/-- An intrinsic event at `Site.active n j` has causal height `n + j + 1`. -/
theorem active_rank {e : Settlement.Event} {n j : Nat} (he : e.val = Site.active n j) :
    height H e = n + j + 1 := by
  cases j with
  | zero => exact height_of_move (Move.breakAt n) he
  | succ k =>
    have h := height_of_move (Move.work n k) he
    change height H e = n + k + 2 at h
    omega

/-- An intrinsic event at `Site.closed n j` has causal height `n + j + 2`. -/
theorem closed_rank {e : Settlement.Event} {n j : Nat} (he : e.val = Site.closed n j) :
    height H e = n + j + 2 :=
  height_of_move (Move.close n j) he

end Intrinsic.Repair.Receipt.Settlement
