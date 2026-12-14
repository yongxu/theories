import HeardCalls

/-!
No success oracle: compute exactly which presences changed, using just
the public decision tree and the recorded outcomes of attempted contacts.
-/
set_option autoImplicit false
namespace JointDecision.Attempts
open Composite Finset Hidden

universe u
variable {G : Type u} [Group G] [DecidableEq G]

/-- Toggle the products of precisely the live calls on this branch.
Only logs produced by the specified plan are covered by the theorem. -/
def changes : Plan G → List Bool → State G
  | .stop, _ => ∅
  | .ask .., [] => ∅
  | .ask x y a _, true :: tail => Composite.flip (x*y) (changes a tail)
  | .ask _ _ _ b, false :: tail => changes b tail

theorem checkChanges (s : State G) (k : Nat) (tree : Plan G) (z : G) :
    z ∈ changes tree (heard s k tree) ↔ ¬ (z ∈ run s (path s k tree) ↔ z ∈ s) := by
  induction k generalizing s tree with
  | zero => cases tree <;> simp [changes, heard, path, run]
  | succ k ih =>
    cases tree with
    | stop => simp [changes, path, run]
    | ask x y a b =>
      by_cases live : enabled s x y
      · simp only [heard, path, run, if_pos live, decide_eq_true live, changes]
        by_cases isZ : z = x*y
        · subst z
          rw [target, ih, step, if_pos live, target]
          tauto
        · rw [other _ isZ, ih, step, if_pos live, other _ isZ]
      · simpa only [heard, path, run, if_neg live, decide_eq_false live, changes,
          step] using ih s b

theorem checkExit {s : State G} {a : G} (before : a ∈ s) (k : Nat) (tree : Plan G) :
    changes tree (heard s k tree) = {a} ↔ run s (path s k tree) = s.erase a := by
  rw [Finset.ext_iff, Finset.ext_iff]
  apply forall_congr'
  intro x
  rw [checkChanges, mem_singleton, mem_erase]
  by_cases eq : x = a
  · subst x
    simp [before]
  · simp [eq]

/-- Even a failing run cannot masquerade as a successful one on another
history, provided the initial report and the tree are known. -/
theorem noFalseTwin {d : Two G} {P : Finset Nat} (fr : d.Free)
    (missing : ¬Residue.generated ((d.home P).erase d.a) d.a)
    {k : Nat} {tree : Plan G} {h j : P} (one : reacts d P k h tree)
    (eq : heard (scene d P h) k tree = heard (scene d P j) k tree) : h = j := by
  have before (i : P) : d.a ∈ scene d P i := mem_insert_of_mem (atHome d P)
  have seen := (checkExit (before h) k tree).mpr one
  rw [eq] at seen
  exact heardSeparates fr missing one ((checkExit (before j) k tree).mp seen) eq

end JointDecision.Attempts
