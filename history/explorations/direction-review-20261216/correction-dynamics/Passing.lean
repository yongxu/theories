import Becoming.Arising
import Becoming.RenewalBound

/-!
On one actual course, use the archived notions of a beginning, a
nonempty line, renewal without end, ceasing and generation. The
relation E records what continues across a step. It need not be the
identity of an agent. The course itself will be supplied by a policy.
-/
namespace Correction.Passing
open Becoming

/-- From every moment the present line reaches (possibly immediately)
a point that gives rise to a continuing line, and so on. -/
def Passes (E : «际» Nat) : Prop :=
  ∀ i, ∃ n, «所及» Steps.next E i n ∧ «生生» Steps.next E n

variable {E : «际» Nat} {i n : Nat}

theorem ends (h : ¬ E n (n+1)) : «亡» Steps.next E n ∧ «生» Steps.next E (n+1) :=
  let endHere : «亡» Steps.next E n := fun next => h (Steps.hasSucc_iff.mp next)
  ⟨endHere, Steps.wang_iff_sheng_next.mp endHere⟩

theorem later (h : «所及» Steps.next E i n) : i ≤ n := by
  rcases h with rfl | path
  · exact Nat.le_refl _
  induction path with
  | @one a b edge => cases edge.1; exact Nat.le_succ _
  | @more a b c edge _ ih => cases edge.1; exact Nat.le_trans (Nat.le_succ _) ih

/-- A change ends its old line. The renewal owed by that line must
therefore occur at this very step, not at some unrelated later one. -/
theorem atEnd (h : Passes E) (change : ¬ E n (n+1)) :
    «生生» Steps.next E n ∧ ¬ «息» Steps.next E n := by
  obtain ⟨m, line, birth⟩ := h n
  rcases line with rfl | line
  · exact ⟨birth, «生生不息» birth⟩
  · exact False.elim ((ends change).1 («及之首步» line))

theorem separates (h : Passes E) (change : ¬ E n (n+1)) : E (n+1) (n+2) := by
  obtain ⟨y, step, _, more⟩ := «生生则复生» (atEnd h change).1
  cases step
  exact Steps.hasSucc_iff.mp more

theorem recurs (h : Passes E) (i : Nat) : ∃ n, i ≤ n ∧ ¬ E n (n+1) := by
  obtain ⟨m, path, live⟩ := h i
  obtain ⟨y, step, born, _⟩ := «生生则复生» live
  cases step
  exact ⟨m, later path, fun eq => born (Steps.hasPred_iff.mpr eq)⟩

/-- Locate the first change without choosing from infinitely many paths. -/
private theorem first (decision : ∀ t, Decidable (E t (t+1)))
    (le : i ≤ n) (last : ¬ E n (n+1)) :
    ∃ m, «所及» Steps.next E i m ∧ ¬ E m (m+1) := by
  have search : (∃ m, «所及» Steps.next E i m ∧ ¬ E m (m+1)) ∨ «所及» Steps.next E i n := by
    clear last
    induction le with
    | refl => exact .inr (.inl rfl)
    | @step k _ ih =>
      rcases ih with hit | path
      · exact .inl hit
      cases decision k with
      | isFalse h => exact .inl ⟨k, path, h⟩
      | isTrue h => exact .inr («所及之传递» path (.inr (.one ⟨rfl, h⟩)))
  exact search.elim id (fun path => ⟨n, path, last⟩)

/-- Exact test at a decidable grain. Infinite turnover is insufficient.
Every newly started line must itself get at least one continuation. -/
theorem exact (decision : ∀ t, Decidable (E t (t+1))) :
    Passes E ↔ (∀ i, ∃ n, i ≤ n ∧ ¬ E n (n+1)) ∧
      ∀ n, ¬ E n (n+1) → E (n+1) (n+2) := by
  refine ⟨fun h => ⟨recurs h, fun _ => separates h⟩, ?_⟩
  rintro ⟨again, holds⟩
  have find (i : Nat) : ∃ m, «所及» Steps.next E i m ∧ ¬ E m (m+1) :=
    match again i with | ⟨_, le, last⟩ => first decision le last
  intro i
  obtain ⟨n, path, change⟩ := find i
  refine ⟨n, path, «生生最大» (S := fun k => ¬ E k (k+1)) ?_ change⟩
  intro k h
  obtain ⟨m, line, last⟩ := find (k+1)
  refine ⟨k+1, m, rfl, (ends h).2, ?_, last⟩
  rcases line with rfl | line
  · exact False.elim (last (holds k h))
  · exact line

/-- This also provides the old coarse-line conclusion. It does not
identify that conclusion alone with renewal without end. -/
theorem generates (h : Passes E) (i : Nat) : «全生成» Steps.next «一» E i := by
  refine ⟨fun y _ => ⟨y+1, rfl, trivial⟩, ?_⟩
  intro y _
  obtain ⟨n, path, live⟩ := h y
  obtain ⟨m, step, born, _⟩ := «生生则复生» live
  refine ⟨n, m, ?_, ⟨step, trivial⟩, born⟩
  exact path.imp_right («及之单调» (R := «续» Steps.next E)
    (S := «续» Steps.next «一») (fun _ _ edge => ⟨edge.1, trivial⟩) y n)

/-- No change in what is being sustained, even on an infinite course. -/
theorem constantTail (i : Nat) (same : ∀ n, i ≤ n → E n (n+1)) : ¬ Passes E := by
  intro h
  obtain ⟨n, after, change⟩ := recurs h i
  exact change (same n after)

/-- Merely changing the label every step also fails. -/
theorem flicker (a : ¬ E n (n+1)) (b : ¬ E (n+1) (n+2)) : ¬ Passes E :=
  fun h => b (separates h a)

#print axioms ends
#print axioms atEnd
#print axioms exact
#print axioms generates
#print axioms constantTail
#print axioms flicker
end Correction.Passing
