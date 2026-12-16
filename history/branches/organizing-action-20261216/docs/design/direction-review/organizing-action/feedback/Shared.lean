import Witness

/-! One set of traces for choosing how to finish the job now
and for determining what the recovery may change afterwards. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

structure Shared where
  pen : Pen
  signs : Witness

namespace Shared

def blank (w : Work) : Shared := ⟨Pen.blank w,Witness.blank⟩

def target (s : Witness) (p : H) :=
  (projection p).bind fun c => if s.has (!c) then some (!c) else none

def tick (seed : Bool → Bool) (s : Shared) (o : Option Bool) : Shared :=
  let t := PulsesOnly.listen Witness.tick s.signs o
  ⟨s.pen.tick (o.map seed) (target t s.pen.text),t⟩

def run (seed : Bool → Bool) (w : Work) (xs : Log) := xs.foldl (tick seed) (blank w)

theorem answer (c : Bool) (last : Option Bool) (xs : List Bool) :
    (if (contrary c last xs).isSome then some (!c) else none) = contrary c last xs := by
  induction xs generalizing last with
  | nil => rfl
  | cons b xs ih =>
    rw [contrary]
    split
    next e => cases b <;> cases c <;> first | rfl | simp at e
    next => exact ih _

theorem reads (xs : Log) (p : H) (c : Bool) (first : projection p = some c) :
    target (Witness.run xs) p = contrary c none (xs.filterMap id) := by
  rw [target,first,Option.bind_some,Witness.run,Witness.signals,Witness.remembers]
  exact answer _ _ _

theorem waiting (seed : Bool → Bool) (w : Work) (xs : Log)
    (quiet : xs.filterMap id = []) :
    Author.run (Author.compareWith seed) w xs = Author.begin w := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    cases o with
    | some b => simp at quiet
    | none =>
      rw [Author.run,List.foldl_cons,Author.no_tick _ _ rfl]
      exact ih quiet

theorem same_target (seed : Bool → Bool) (w : Work) (xs : Log) (o : Option Bool) :
    let a := Author.run (Author.compareWith seed) w
    target (Witness.run (xs++[o])) (a xs).pen.text = result (a (xs++[o])).marks := by
  dsimp only
  by_cases no : xs.filterMap id = []
  · rw [waiting _ _ _ no,Author.run,List.foldl_append]
    rw [show xs.foldl (Author.step _) (Author.begin w) = _ from waiting seed w xs no]
    cases o with
    | none => rw [List.foldl_cons,Author.no_tick _ _ rfl]; rfl
    | some b =>
      change none = result (Author.step (Author.compareWith seed) (Author.begin w) (some b)).marks
      rw [result,(Author.recorded seed w b).2.2]; rfl
  · have seen : (xs++[o]).filterMap id ≠ [] := by simp [no]
    rw [reads _ _ _ (Author.reads_own seed w xs no).1,(Author.reads_own seed w _ seen).2]
    rw [List.filterMap_append]
    cases e : xs.filterMap id with
    | nil => contradiction
    | cons => rfl

/-- For every prefix including pauses, the entire pen history
is unchanged when the writer uses just the shared three traces. -/
theorem same (seed : Bool → Bool) (w : Work) (xs : Log) :
    run seed w xs =
      ⟨(Author.run (Author.compareWith seed) w xs).pen,Witness.run xs⟩ := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => rfl
  | cons o ys ih =>
    rw [List.reverse_cons,run,List.foldl_append]
    rw [show List.foldl _ _ ys.reverse = _ from ih]
    have t := same_target seed w ys.reverse o
    simp only [Author.run,Witness.run,List.foldl_append,List.foldl_cons,List.foldl_nil] at t ⊢
    rw [tick,t]
    rfl

end Shared
end Organizing.Ports.Drafts.Feedback.Arrival.Repair
