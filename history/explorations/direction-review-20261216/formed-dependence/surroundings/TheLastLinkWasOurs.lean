import ACloserLinkCanDisappear
import OneLayerOut

/-! The directly involved X cuts its last link to U. L was already
outside. The old proof of sufficiency changes from true to false at
every positive query depth, although neither U nor L has changed.
Both final attempts are genuine, visible to their own actors. -/
namespace Composite.Ties.Return.Gap
open Finset Composite.Possibility.Four Interval

def ask : Call G := (X,J)
def separated : Scene G := ⟨losing.here.erase A,∅,{extra,other},∅,∅⟩
def met : Scene G := ⟨insert T separated.here,{other},{extra},∅,∅⟩
def turned : Scene G :=
  ⟨insert (child aside) separated.here,{aside},{extra,other},∅,∅⟩

theorem actual_break :
    record losing extra separated ∧ record separated other met ∧
    record separated aside turned := by
  simp only [record,scene_eq]
  repeat' first | apply And.intro | decide

theorem losing_made : Made losing := by
  have a : Made s₂ := planted.2 ▸ from_empty ..
  have b : Made s₃ := reversed_steps.1.2.2 ▸ a.after extra
  exact reversed_steps.2.1.2.2 ▸ b.after other

theorem at_the_break : AtStep s₃ other X J ask ∧
    enabled losing.here ask.1 ask.2 ∧ child ask = T ∧ T ∉ losing.here ∧
    enabled separated.here ask.1 ask.2 ∧ T ∉ separated.here := by
  rw [AtStep,reversed_steps.2.1.2.2]
  repeat' first | apply And.intro | decide

theorem only_L (n : Nat) : outside losing ask (n+1) = {L} := by
  have d : outside losing ask 1 = {L} := by decide
  have m : names (Ties.heard (asScene (net losing)) ask n) =
      names (Ties.heard (asScene (net losing)) ask 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change names (view (asScene (net losing)) (names (Ties.heard (asScene (net losing)) ask n))) = _
      rw [ih];decide
  rw [outside,reach,m];exact d

theorem no_way_before (n : Nat) : ¬ potential losing ask (n+1) T := by
  intro h
  unfold potential at h
  rw [only_L] at h
  have w : T = L := h (· = L) (fun a b => mem_singleton.mp b)
    (fun _ _ u v d _ => (d (by rw [u,v])).elim)
  exact (show T ≠ L by decide) w

theorem after_cut (n : Nat) : reach separated ask n = pair ask := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reach_more,atRange,ih]; decide

theorem outside_after (n : Nat) : outside separated ask n = {U,L} := by
  rw [outside,after_cut];decide

theorem fills_now (n : Nat) :
    potential separated ask n T ∧ ¬ Covered separated ask n ∧
    Unnoticed ask n separated [other] ∧ Unnoticed ask n separated [aside] := by
  have a : Made separated := actual_break.1.2.2 ▸ losing_made.after extra
  have b : enabled separated.here ask.1 ask.2 := at_the_break.2.2.2.2.1
  have u : ¬among other (reach separated ask n) := by rw [after_cut,among];decide
  have v : ¬among aside (reach separated ask n) := by rw [after_cut,among];decide
  have z : Unnoticed ask n separated [other] :=
    ⟨(unseen_fresh a b actual_break.2.1.1 (by decide)).mpr u,trivial⟩
  refine ⟨z.derivable a b (by rw [after_cut];decide) ?_,
    fun h => u (h other actual_break.2.1.1 (by decide)),z,
    ⟨(unseen_fresh a b actual_break.2.2.1 (by decide)).mpr v,trivial⟩⟩
  rw [sceneAfter,sceneAfter,actual_break.2.1.2.2];decide

theorem enough_then_insufficient (n : Nat) :
    (∃ answer, Reliable losing ask (n+1) answer) ∧
    (¬∃ answer, Reliable separated ask (n+1) answer) ∧
    detectable ask (n+1) losing extra := by
  have y : Made separated := actual_break.1.2.2 ▸ losing_made.after extra
  have q := at_the_break.2.1
  have u : child ask ∉ losing.here := by decide
  have v : child ask ∉ separated.here := by decide
  have a : ∃ answer, Reliable losing ask (n+1) answer :=
    (exact_after_silence losing_made q u).mpr (by rw [at_the_break.2.2.1];exact no_way_before n)
  refine ⟨a,fun h => (fills_now _).2.1
    (any_length_covers_one y at_the_break.2.2.2.2.1 v h),?_⟩
  exact no_hidden_cut_loss losing_made q actual_break.1.1 (by decide)
    (any_length_covers_one losing_made q u a) (by rw [actual_break.1.2.2];exact (fills_now _).2.1)

end Composite.Ties.Return.Gap
