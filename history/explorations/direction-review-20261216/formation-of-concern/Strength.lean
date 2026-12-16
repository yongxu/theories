import Reordered

set_option autoImplicit false
namespace Concern.Reaction.OldUse

universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w : Nat} {h k : Memory S} {r s t : Round edge x y}
  {rs : List (Round edge x y)}

/-- Below w, one actual timely return from the other side reduces the
    advantage. Hence the threshold is necessary as well as sufficient. -/
theorem protected_iff (ne : x ≠ y) (positive : 0 < w) (opposite : SecondOnly o life s) :
    (∀ (more : List (Round edge x y)) (last : Memory S), Series w o life more h last →
      diff (read x y h) ≤ diff (read x y last)) ↔ (w : Int) ≤ diff (read x y h) := by
  constructor
  · intro protect
    apply Decidable.byContradiction
    intro small
    have lose : Right (contest w o s h true) := by
      apply (right_iff ..).2
      rw [margin]
      have eq : diff (supply w o s) = -(w : Int) := by
        simp [supply,opposite.1.1,opposite.2,diff]; omega
      omega
    have returned : Write o life s.second h (((),y)::h) := by
      apply (writes_iff ..).2
      exact (if_pos opposite.1).symm
    have next := protect [s] _ (.cons (.second lose returned) (.nil _))
    rw [write_second (r := s) ne returned,if_pos opposite.1] at next
    omega
  · intro enough more last path
    rw [above ne positive enough path]
    omega

/-- Reachability of the threshold cannot be obtained from persistence
    alone. This lemma executes an arbitrary length of sole timely deliveries
    from any nonnegative starting difference, then passes the exact stock
    to a still unrestricted suffix. -/
theorem build (ne : x ≠ y) (positive : 0 < w) (one : FirstOnly o life r)
    (safe : 0 ≤ diff (read x y h)) (n : Nat)
    (path : Series w o life (List.replicate n r ++ rs) h k) :
    ∃ mid, diff (read x y mid) = diff (read x y h) + n ∧ Series w o life rs mid k := by
  induction n generalizing h with
  | zero => exact ⟨h,by simp,path⟩
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at path
    have gain : diff (contest w o r h true) = diff (read x y h) + w := by
      rw [margin]
      simp [supply,one.1.1,one.2,diff]
    cases path with
    | cons step rest =>
      cases step with
      | first _ write =>
        have delta := write_first (r := r) ne write
        rw [if_pos one.1] at delta
        obtain ⟨mid,eq,more⟩ := ih (by omega) rest
        exact ⟨mid,by omega,more⟩
      | second won _ => have bad := (right_iff ..).1 won; omega
      | silent stop => have bad := (silent_iff ..).1 stop; omega

/-- The order effect is available at every positive delivery strength.
    Equal numbers of opposed rounds, then a jointly successful round. -/
theorem blocks (ne : x ≠ y) (positive : 0 < w) (one : FirstOnly o life r)
    (two : SecondOnly o life s) (joint : timely o life t.first ∧ timely o life t.second)
    (path : Series w o life (List.replicate w r ++ (List.replicate w s ++ [t])) [] k) :
    diff (read x y k) = (w : Int) + 1 := by
  have blank : diff (read x y []) = 0 := rfl
  obtain ⟨mid,formed,more⟩ := build ne positive one (by omega) w path
  have no : ¬ timely o life s.first := fun ok => two.2 ok.1
  have hits (n : Nat) : returns o life (List.replicate n s ++ [t]) = 1 := by
    induction n with
    | zero => simp [returns,joint.1]
    | succ n ih => simp [List.replicate_succ,returns,ih,no]
  rw [above ne positive (by omega) more,hits]
  omega

end Concern.Reaction.OldUse
