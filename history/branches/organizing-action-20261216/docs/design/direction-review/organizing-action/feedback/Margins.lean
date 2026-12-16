import ReturnWord

/-! Before the distance to silence has been covered, no active
word can have changed the observed signs. The endpoint imposes
the same restriction running backwards. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

theorem trace_before (h g : H) (xs : List Bool)
    (same : port h = port g) (lh : xs.length ≤ size h) (lg : xs.length ≤ size g) :
    front h xs = repairs g xs.length ∧
    (xs.length < size h → xs.length < size g →
      port (walk h xs) = port (drain g xs.length)) := by
  induction xs generalizing h g with
  | nil => exact ⟨rfl,fun _ _ => same⟩
  | cons a xs ih =>
    rw [List.length_cons] at lh lg ⊢
    rw [front,repairs,same]
    by_cases long : 0 < xs.length ∨ (1 < size h ∧ 1 < size g)
    · have u : 1 < size h := by omega
      have v : 1 < size g := by omega
      have eq : port (hit h a) = port (spend g) := by
        unfold hit; rw [invisible h u,same,spend_port g v]
      have step := OneLook.unit h a
      obtain ⟨left,right⟩ := ih (hit h a) (spend g) eq (by omega) (by rw [spend_size]; omega)
      rw [left,walk_cons,drain_succ]
      exact ⟨rfl,fun x y => right (by omega) (by rw [spend_size]; omega)⟩
    · have zero : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst xs
      exact ⟨rfl,by simp only [List.length_nil]; intro; omega⟩

def Fixed (h : H) (n : Nat) (p : Option Bool) :=
  (n < size h → p = port (drain h n)) ∧
  (n = size h → p ≠ none → p = (lastOld h).map (!·))

theorem boundary (h : H) (xs : List Bool) (le : xs.length ≤ size h) :
    Fixed h xs.length (port (walk h xs)) := by
  refine ⟨fun lt => (trace_before h h xs rfl le le).2 lt lt,?_⟩
  intro atEnd on
  obtain ⟨ys,rfl⟩ : ∃ ys, xs = ys.reverse := ⟨xs.reverse,List.reverse_reverse _ |>.symm⟩
  cases ys with
  | nil =>
    have endAt : 0 = size h := atEnd
    exact (on ((silent h).mpr endAt.symm)).elim
  | cons b ys =>
    rw [List.reverse_cons,walk_append,walk_cons] at on ⊢
    rw [List.reverse_cons,List.length_append,List.length_singleton] at atEnd
    let t := walk h ys.reverse
    have old : port t = lastOld h := by
      have low : ys.reverse.length < size h := by omega
      rw [lastOld,show size h - 1 = ys.reverse.length by omega]
      exact (trace_before h h _ rfl (Nat.le_of_lt low) (Nat.le_of_lt low)).2 low low
    have alive : port t ≠ none := by
      rw [old,lastOld,Ne,silent,drain_size]; omega
    change port (hit t b) ≠ none at on
    change port (hit t b) = _
    rw [← old,read_outside,hit_outside,read_outside]
    rw [Ne,read_outside,hit_outside,sign_none] at on
    rw [Ne,read_outside,sign_none] at alive
    unfold sign
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;>
      repeat' first | omega | split | rfl

theorem frame (h g : H) (xs : List Bool) (i j : Nat)
    (total : xs.length = i+j) (left : i ≤ size h) (right : j ≤ size g)
    (ends : outside (walk h xs) = outside g) :
    ∃ p, path h xs = (repairs h i ++ [p]) ++ (repairs g j).reverse ∧
      Fixed h i p ∧ Fixed g j p ∧ p = port (walk h (xs.take i)) := by
  let us := xs.take i
  let vs := xs.drop i
  have splitAt : xs = us ++ vs := (List.take_append_drop ..).symm
  have a : us.length = i := by simp [us]; omega
  have b : vs.reverse.length = j := by simp [vs]; omega
  have pos : xs.take i = us := rfl
  rw [pos]
  rw [splitAt] at ends ⊢
  have eq : port (walk g vs.reverse) = port (walk h us) := by
    rw [read_outside,read_outside,return_middle h g us vs ends]
  have first := trace_before h h us rfl (by omega) (by omega)
  have last := trace_before g g vs.reverse rfl (by omega) (by omega)
  refine ⟨port (walk g vs.reverse),?_,?_,?_,eq⟩
  · rw [halves h g _ _ ends,first.1,last.1,a,b]
  · rw [eq,← a]; exact boundary _ _ (by omega)
  · rw [← b]; exact boundary _ _ (by omega)

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
