import ManySites

/-!
A comparison between two histories is itself one history. Keep the
initial offsets *joint* across the observers. Independent existential
choices for different observers need not describe an actual world.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division

variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {a b : I} {P L : Plan I}

def add (v w : Values I) (k : ℤ) : Values I := fun i => v i + k * w i

theorem linearPlay (s : Stock I K) (P : Plan I) (v w : Values I) (k : ℤ) :
    play s (add v w k) P = add (play s v P) (play s w P) k := by
  induction P generalizing s v w with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨i,j⟩ := p
    have h : Division.send s (add v w k) i j =
        add (Division.send s v i j) (Division.send s w i j) k := by
      funext u
      simp only [add,effect]
      split <;> ring
    rw [play,h,ih]; rfl

theorem linearAdjust (v w : Values I) (a : I) (x y k : ℤ) :
    adjust (add v w k) a (x+k*y) = add (adjust v a x) (adjust w a y) k := by
  funext i
  simp only [add,adjust,spike]
  split <;> ring

def combine (u v : Trace) (k : ℤ) : Trace := (add u.1 v.1 k,add u.2 v.2 k)

theorem linearTrace (s : Stock I K) (a b : I) (P L : Plan I)
    (v w : Values I) (x y k : ℤ) :
    trace s a b P L (add v w k) (x+k*y) =
      combine (trace s a b P L v x) (trace s a b P L w y) k := by
  apply Prod.ext
  · funext i
    simp only [trace,reads,linearPlay]; rfl
  · funext i
    simp only [trace,reads,linearPlay,linearAdjust]; rfl

theorem translate {v w : Values I} {x y : ℤ}
    (equal : trace s a b P L v x = trace s a b P L w y)
    (u : Values I) (z k : ℤ) :
    trace s a b P L (add u v k) (z+k*x) = trace s a b P L (add u w k) (z+k*y) := by
  rw [linearTrace,linearTrace,equal]

/-- For a fixed observer and calendar one alternative works for every
initial value and every pulse. Even the values at all other sites can
be supplied separately. Only the initial value at A need be unknown. -/
theorem dichotomy (thin : small s) (ne : a ≠ b) (left : size s a ≤ 1)
    (right : size s b ≤ 1) (P L : Plan I) :
    (∀ v x, trace s a b P L v x = trace s a b P L v 0) ∨
    (∀ v x, trace s a b P L v x = trace s a b P L (adjust v a x) 0) := by
  rcases obscured thin ne left right P L (fun _ => 0) 1 with h|h
  · left
    intro v x
    simpa [show add v (fun _ => 0) x = v by funext i; simp [add]] using translate h v 0 x
  · right
    intro v x
    have e : add v (adjust (fun _ => 0) a 1) x = adjust v a x := by
      funext i; simp [add,adjust,spike]
    simpa [e,show add v (fun _ => 0) x = v by funext i; simp [add]] using translate h v 0 x

/-- The choice of schedule can be adaptive. Consistency of a completed
run with the policy must be determined by the schedule and the local
readings on that schedule. The policy may also inspect the split time. -/
theorem adaptive (thin : small s) (ne : a ≠ b) (left : size s a ≤ 1)
    (right : size s b ≤ 1) (allowed : Plan I → Plan I → Trace → Prop)
    (v : Values I) (x : ℤ) (run : allowed P L (trace s a b P L v x)) :
    ∃ w, (∀ i, i ≠ a → w i = v i) ∧ allowed P L (trace s a b P L w 0) ∧
      trace s a b P L w 0 = trace s a b P L v x := by
  rcases obscured thin ne left right P L v x with h|h
  · exact ⟨v,fun _ _ => rfl,h ▸ run,h.symm⟩
  · exact ⟨_,fun i e => by simp [adjust,spike,e],h ▸ run,h.symm⟩

end JointDecision.Raw
