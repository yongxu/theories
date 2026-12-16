import FromTheLesson

/-! There were no direct contacts between the eventual partners.
Exchange two earlier successful contacts: same matter, different route. -/
namespace Composite.Invitation

variable {H : Type*} [Group H] [DecidableEq H]

def hits (s : State H) : Script H → Script H
  | [] => []
  | (x,y)::l =>
    if enabled s x y then (x,y)::hits (step s x y) l else hits s l

theorem seen (s : World H) (l : Script H) :
    history s l = history s (hits s.here l) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨x,y⟩ := a
    rw [history,hits]
    split
    · exact ih _
    next off => rw [idle off,← ih]

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Composite.Invitation.Mark Finset

abbrev Local := Invitation.World G

/-- X on the left gives M, X on the right gives N. The flag is
used for comparisons, not provided to the contact mechanism. -/
def traceItem (d : Bool) := if d then M else N
def recordAt (d : Bool) := put d X V
def useAt (d : Bool) := put d X (traceItem d)
def firstPair (d : Bool) := put d J (traceItem d)
def withTrace (d : Bool) : Script G :=
  [recordAt d,(X,K),useAt d,(U,K)]

def arrived (d : Bool) : Local := history point (recordAt d :: withdrawal)
def prepared (d : Bool) : Local := ⟨insert (traceItem d) base,fun a =>
  if a = T then Mark.ask true U else
  if a = K then Mark.ask false U else
  if a = traceItem d then Mark.ask (!d) J else blank⟩

theorem origin (d : Bool) :
    arrived d = history (bare old) (past ++ recordAt d :: withdrawal) ∧
    arrived d = history near (withTrace d) := by
  refine ⟨by rw [history_append]; rfl,?_⟩
  rw [arrived,seen,recovered_past]
  have e : hits near.here (recordAt d :: withdrawal) = withTrace d := by
    cases d <;> decide
  rw [e]

/-- The two sites that will meet have never done so in either
direction. This checks even the unsuccessful attempts of the prefix. -/
theorem untried (d : Bool) :
    (J,traceItem d) ∉ past ++ recordAt d :: withdrawal ∧
    (traceItem d,J) ∉ past ++ recordAt d :: withdrawal := by
  cases d <;> decide

theorem prepared_clear (d : Bool) : Clear (prepared d) := by
  intro a h
  unfold prepared at *
  dsimp at *
  split_ifs with e k z
  · subst a; exact (h (mem_insert_of_mem (by decide))).elim
  · subst a; exact (h (mem_insert_of_mem (by decide))).elim
  · subst a; exact (h (mem_insert_self ..)).elim
  · rfl

theorem from_X (d : Bool) :
    (arrived d).note (traceItem d) = Mark.ask (!d) J := by
  rw [(origin d).2]
  have k : X*K = J := by decide
  rw [← k]
  cases d <;> rfl

def reversedOrder (d : Bool) : Script G := [recordAt d,useAt d,(X,K),(U,K)]
def late (d : Bool) : Local := history point (reversedOrder d)

theorem same_members (d : Bool) :
    (late d).here = (arrived d).here ∧ Live point.here (reversedOrder d) ∧
    Live point.here (withTrace d) := by
  rw [late,same_matter,(origin d).2,same_matter,recovered_past]
  cases d <;> simp only [reversedOrder,withTrace,recordAt,useAt,put,if_true,if_false,
    Bool.false_eq_true,Live] <;> decide

theorem lost_link (d : Bool) :
    (late d).note (traceItem d) = Mark.ask (!d) (traceItem d) := by
  rw [late,recovered_past]
  cases d <;> rfl

def beginning (early d : Bool) : Script G :=
  if early then [recordAt d,(X,K),useAt d] else [recordAt d,useAt d,(X,K)]

def waitingX (early d : Bool) := history near (beginning early d)

theorem same_last (e d : Bool) :
    (if e then arrived d else late d) = meet (waitingX e d) U K := by
  cases e
  · rw [if_neg (by decide : false ≠ true),late,recovered_past]; rfl
  · rw [if_pos rfl,(origin d).2]; rfl

/-- These four surviving entries agree across the histories. In particular,
U and K know different recent products when they withdraw X. -/
theorem before_last (e d : Bool) :
    let s := waitingX e d
    s.note T = Mark.ask true U ∧ s.note U = made X ∧
    s.note K = made J ∧ s.note J = blank := by
  have a : X*K = J := by decide
  change (waitingX e d).note T = Mark.ask true U ∧
    (waitingX e d).note U = made X ∧ (waitingX e d).note K = made J ∧
    (waitingX e d).note J = blank
  refine ⟨?_,?_,?_,?_⟩
  · cases d <;> cases e <;> rfl
  · cases d <;> cases e <;> rfl
  · rw [← a]; cases d <;> cases e <;> rfl
  · cases d <;> cases e <;> rfl

theorem agreed (e d : Bool) :
    let s := meet (waitingX e d) U K
    s.note T = Mark.ask true U ∧ s.note U = blank ∧
    s.note K = Mark.ask false U ∧ s.note J = blank := by
  obtain ⟨a,b,c,f⟩ := before_last e d
  have active : enabled (waitingX e d).here U K ∧ U*K ∈ (waitingX e d).here := by
    unfold waitingX; rw [same_matter]
    cases e <;> cases d <;> decide
  dsimp only
  rw [off_site (i := T) (x := U) (y := K) (by decide) (by decide) (by decide),
      off_site (i := J) (x := U) (y := K) (by decide) (by decide) (by decide),a,f]
  simp only [meet,if_pos active.1,Invitation.changed,if_pos active.2,if_true,
    if_neg (by decide : K ≠ U),b,c]
  rw [show U*K = X by decide]
  decide

theorem at_handoff (d : Bool) : arrived d = prepared d := by
  have h : Clear (arrived d) := clear_history (clear_history (clear_bare old) past) _
  refine same_world h (prepared_clear d) ?_ ?_
  · rw [(origin d).2,same_matter]
    cases d <;> decide
  intro a p
  have h₁ : arrived d = meet (waitingX true d) U K := same_last true d
  obtain ⟨b,c,f,g⟩ := agreed true d
  change a ∈ insert (traceItem d) {T,U,K,J} at p
  simp only [mem_insert,mem_singleton] at p
  rcases p with rfl|rfl|rfl|rfl|rfl
  · rw [from_X]; cases d <;> rfl
  · rw [h₁,b]; cases d <;> rfl
  · rw [h₁,c]; cases d <;> rfl
  · rw [h₁,f]; cases d <;> rfl
  · rw [h₁,g]; cases d <;> rfl

end Composite.Possibility.Four.Echo
