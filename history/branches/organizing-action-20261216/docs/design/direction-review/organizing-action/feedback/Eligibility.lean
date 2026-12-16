import Repair

/-! The return should reach a different set of sites according to
what the work has just tested. Can that difference be observed
without the supplied trial label or a boundary in the pulse train? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

def bothRepeated (xs : List Bool) :=
  (contrary true none xs).isSome && (contrary false none xs).isSome

theorem old_only (c : Bool) (xs : List Bool) (init : Bool)
    (clean : contrary init none xs = none) :
    (contrary c none xs).isSome = true ↔ listen none xs = some (!c) := by
  cases seen : listen none xs with
  | none => rw [no_repeat _ _ _ seen]; simp
  | some b =>
    have first := same_first _ _ _ clean b seen
    subst init
    by_cases eq : c = b
    · subst c; rw [clean]; cases b <;> decide
    · rw [contrary_seen _ _ _ _ eq seen]
      cases b <;> cases c <;> first | contradiction | decide

theorem segment (xs : List Bool) (a : Bool) (k : Nat) (long : 2 ≤ k) :
    bothRepeated (xs ++ List.replicate k a) = (contrary a none xs).isSome := by
  have same : (contrary a none (xs ++ List.replicate k a)).isSome =
      (contrary a none xs).isSome := by
    cases g : contrary a none xs with
    | none => rw [check_later _ _ _ g _ _ long,if_pos rfl]
    | some c => rw [maintains _ _ _ _ _ g]
  have new : (contrary (!a) none (xs ++ List.replicate k a)).isSome = true := by
    cases g : contrary (!a) none xs with
    | none => rw [check_later _ _ _ g _ _ long,if_neg (by cases a <;> decide)]; rfl
    | some c => rw [maintains _ _ _ _ _ g]; rfl
  cases a
  · rw [bothRepeated]
    rw [show (contrary true none (xs ++ List.replicate k false)).isSome = true from new,
      Bool.true_and,same]
  · rw [bothRepeated]
    rw [show (contrary false none (xs ++ List.replicate k true)).isSome = true from new,
      Bool.and_true,same]

variable {w : Work}

theorem detected (x : Encounter w) (wide : 2 ≤ count w) :
    bothRepeated (signs x.q x.i x.d x.e) = x.probes := by
  have blind := earlier x.q.desk.ear (x.q.early x.i) x.d x.initial
    (Nat.min_le_right ..) (phase_eq x.q)
  rw [supply,segment _ _ _ wide,Bool.eq_iff_iff,old_only _ _ _ blind,
    Encounter.tests,visible_change]

end Organizing.Ports.Drafts.Feedback.Arrival.Repair
