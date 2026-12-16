import Feedback

/-!
Along an adaptive plan, each attempt reports only whether contact was enabled
at that step, and stopping yields no further bits. Two initial states that
produce the same heard trace share one live script reaching both terminal
states, so equal heard traces on reacting hidden cases identify the case.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Hidden

universe u
variable {G : Type u} [Group G] [DecidableEq G]

/-- Record the enabled/disabled bit at each attempt made by `path`,
emitting no further bits once the plan stops or the step budget ends. -/
def heard (s : State G) : Nat → Plan G → List Bool
  | 0, _ => []
  | _+1, .stop => []
  | k+1, .ask x y a b =>
    decide (enabled s x y) :: heard (step s x y) k (if enabled s x y then a else b)

/-- Equal heard traces yield one live script reaching both terminal states
by dropping every step where both sides miss. -/
theorem commonLive (s t : State G) (k : Nat) (tree : Plan G)
    (eq : heard s k tree = heard t k tree) :
    ∃ L : Script G,
      Live s L ∧ run s L = run s (path s k tree) ∧
      Live t L ∧ run t L = run t (path t k tree) := by
  induction k generalizing s t tree with
  | zero => exact ⟨[], trivial, rfl, trivial, rfl⟩
  | succ k ih =>
    cases tree with
    | stop => exact ⟨[], trivial, rfl, trivial, rfl⟩
    | ask x y a b =>
      rw [heard, heard] at eq
      obtain ⟨head, tail⟩ := List.cons.inj eq
      by_cases hs : enabled s x y <;> by_cases ht : enabled t x y
      · rw [if_pos hs, if_pos ht] at tail
        obtain ⟨L, ls, rs, lt, rt⟩ := ih (step s x y) (step t x y) a tail
        refine ⟨(x, y) :: L, ⟨hs, ls⟩, ?_, ⟨ht, lt⟩, ?_⟩
        · rw [path, run, run, if_pos hs]
          exact rs
        · rw [path, run, run, if_pos ht]
          exact rt
      · exact False.elim (ht (of_decide_eq_true (head.symm.trans (decide_eq_true hs))))
      · exact False.elim (hs (of_decide_eq_true (head.trans (decide_eq_true ht))))
      · have ss : step s x y = s := by rw [step, if_neg hs]
        have st : step t x y = t := by rw [step, if_neg ht]
        rw [if_neg hs, if_neg ht, ss, st] at tail
        obtain ⟨L, ls, rs, lt, rt⟩ := ih s t b tail
        refine ⟨L, ls, ?_, lt, ?_⟩
        · rw [path, run, if_neg hs, ss]
          exact rs
        · rw [path, run, if_neg ht, st]
          exact rt

/-- Distinct reacting hidden cases cannot produce the same heard trace
when `d.a` is not generated from the common stock. -/
theorem heardSeparates {d : Two G} {P : Finset Nat} (fr : d.Free)
    (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    {k : Nat} {tree : Plan G} {h j : P}
    (one : reacts d P k h tree) (two : reacts d P k j tree)
    (eq : heard (scene d P h) k tree = heard (scene d P j) k tree) : h = j := by
  obtain ⟨L, lh, rh, lj, rj⟩ := commonLive (scene d P h) (scene d P j) k tree eq
  have left : clean d (scene d P h) L := ⟨lh, rh.trans one⟩
  have right : clean d (scene d P j) L := ⟨lj, rj.trans two⟩
  exact Subtype.ext (Classical.byContradiction fun ne =>
    missing (distinguishes fr ne L left right))

end JointDecision.Attempts
