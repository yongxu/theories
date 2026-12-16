import CausalMessages

/-!
# CausalHeight: Longest Strict Causal Chain Length

Derives for each event `e` in a presentation `H : Presentation D E` its causal
height `height H e`, equal to the maximum length of a strict causal chain
ending at `e`, together with its downward range `lower_height` and covering
property `height_cover`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S}

private theorem peak (H : Presentation D E) (e : E) (r : ∀ d, H.net.prec d e → Nat) :
    ∃ n, (∀ d hd, r d hd < n) ∧ (n = 0 ∨ ∃ d hd, r d hd + 1 = n) := by
  by_cases hne : ∃ d, H.net.prec d e
  · rcases H.visible e with ⟨x, hxe⟩
    have hfin : FinitePred (fun d => H.net.prec d e) :=
      (H.finite x).subset (fun _ hd => H.down x hd hxe)
    let lt : E → E → Prop := fun a b => ∃ ha hb, r a ha < r b hb
    have hirr : ∀ a, ¬ lt a a := by
      rintro a ⟨ha, _, hlt⟩
      exact Nat.lt_irrefl (r a ha) hlt
    have htrans : ∀ {a b c}, lt a b → lt b c → lt a c := by
      rintro a b c ⟨ha, _, hab⟩ ⟨_, hc, hbc⟩
      exact ⟨ha, hc, Nat.lt_trans hab hbc⟩
    rcases hfin.exists_maximal lt hne hirr htrans with ⟨m, hm, hmax⟩
    refine ⟨r m hm + 1, ?_, Or.inr ⟨m, hm, rfl⟩⟩
    intro d hd
    have hle : r d hd ≤ r m hm :=
      Nat.le_of_not_gt fun hgt => hmax d hd ⟨hm, hd, hgt⟩
    exact Nat.lt_succ_of_le hle
  · refine ⟨0, ?_, Or.inl rfl⟩
    intro d hd
    exact False.elim (hne ⟨d, hd⟩)

private noncomputable def top (H : Presentation D E) :
    ∀ e, (∀ d, H.net.prec d e → Nat) → Nat :=
  fun e r => Classical.choose (peak H e r)

/-- Longest strict causal predecessor chain length of an event in `H`. -/
noncomputable def height (H : Presentation D E) : E → Nat :=
  (prec_wf H).fix (C := fun _ => Nat) (top H)

private theorem height_spec (H : Presentation D E) (e : E) :
    (∀ d, H.net.prec d e → height H d < height H e) ∧
    (height H e = 0 ∨ ∃ d, H.net.prec d e ∧ height H d + 1 = height H e) := by
  have heq : height H e = top H e (fun d _ => height H d) :=
    WellFounded.fix_eq (C := fun _ => Nat) (prec_wf H) (top H) e
  have hspec := Classical.choose_spec (peak H e (fun d _ => height H d))
  refine ⟨?_, ?_⟩
  · intro d hd
    have hlt : height H d < top H e (fun d _ => height H d) := hspec.1 d hd
    rw [← heq] at hlt
    exact hlt
  · rcases hspec.2 with h0 | ⟨d, hd, hstep⟩
    · exact Or.inl (heq.trans h0)
    · exact Or.inr ⟨d, hd, hstep.trans heq.symm⟩

/-- Strict causal precedence strictly increases causal height. -/
theorem height_lt {H : Presentation D E} {d e : E} (h : H.net.prec d e) :
    height H d < height H e :=
  (height_spec H e).1 d h

/-- Every event has height `0` or one more than some strict causal predecessor. -/
theorem height_cases (H : Presentation D E) (e : E) :
    height H e = 0 ∨ ∃ d, H.net.prec d e ∧ height H d + 1 = height H e :=
  (height_spec H e).2

/-- The strict predecessors of `e` realize every height strictly below `height H e`. -/
theorem lower_height (H : Presentation D E) (e : E) (n : Nat) :
    n < height H e ↔ ∃ d, H.net.prec d e ∧ height H d = n := by
  constructor
  · refine (prec_wf H).induction
      (C := fun x => n < height H x → ∃ d, H.net.prec d x ∧ height H d = n) e ?_
    intro x ih hlt
    rcases height_cases H x with h0 | ⟨m, hmx, hm⟩
    · rw [h0] at hlt
      exact False.elim (Nat.not_lt_zero n hlt)
    · rw [← hm] at hlt
      have hle : n ≤ height H m := Nat.le_of_lt_succ hlt
      rcases Nat.eq_or_lt_of_le hle with hEq | hltm
      · exact ⟨m, hmx, hEq.symm⟩
      · rcases ih m hmx hltm with ⟨d, hdm, hd⟩
        exact ⟨d, H.net.precTrans hdm hmx, hd⟩
  · rintro ⟨d, hde, rfl⟩
    exact height_lt hde

/-- Any predecessor of height one below `e` is immediately covered by `e` in `H.net.prec`. -/
theorem height_cover {H : Presentation D E} {d e : E} (h : H.net.prec d e)
    (he : height H d + 1 = height H e) :
    ∀ f, H.net.prec d f → ¬ H.net.prec f e := by
  have _ := h
  intro f hdf hfe
  have h1 : height H d + 1 ≤ height H f := height_lt hdf
  have h2 : height H f < height H e := height_lt hfe
  rw [← he] at h2
  exact Nat.lt_irrefl (height H f) (Nat.lt_of_lt_of_le h2 h1)

end Intrinsic.Repair
