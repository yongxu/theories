import ThreeRuns

/-!
A single receiver's entire local history. No restriction on the number
of intermediate sites or the two finite lists of directed encounters.
Each site carries a finite vector of integers. The initial values v
are unrestricted, and the observer is not given a comparison run.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division

variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {a b : I}

theorem starts (s : Stock I K) (thin : small s) (light : size s a ≤ 1)
    (P : Plan I) (v : Values I) (x : ℤ) :
    Matches (stock s P) (adjust (play s v P) a x) (play s v P)
      (play s (adjust v a x) P) := by
  have low := le_trans ((lastSize thin P).2 a) light
  have h := shift s light v x
  have big := h.finish thin P
  have other := shift (stock s P) low (play s v P) x
  refine ⟨other,fun i live => (other i live).trans (big i live).symm,?_⟩
  intro i alive
  by_cases eq : i = a
  · subst i
    right
    have atA := (before h thin light alive).1
    simp [adjust,spike] at atA ⊢
    omega
  · exact .inl (by simp [adjust,spike,eq])

/-- Given the same initial values v and any input x, one of just two
zero-input histories matches the entire observation at B, before and
after injection. The second possibility changes only the initial value
at A, by precisely x. The matching alternative need not be the same for
another receiver or for another pair of contact schedules. -/
theorem obscured (thin : small s) (ne : a ≠ b) (left : size s a ≤ 1)
    (right : size s b ≤ 1) (P L : Plan I) (v : Values I) (x : ℤ) :
    trace s a b P L v x = trace s a b P L v 0 ∨
    trace s a b P L v x = trace s a b P L (adjust v a x) 0 := by
  have bound := (lastSize thin P).1
  have keep : adjust (play s v P) a x b = play s v P b := by
    simp [adjust,spike,ne.symm]
  by_cases dead : size (stock s P) b = 0
  · left
    rw [trace,trace,zero]
    exact Prod.ext rfl (frozen bound dead keep L)
  have alive : 0 < size (stock s P) b := by have := nonneg (stock s P) b;omega
  obtain ⟨terminal,all⟩ := before (shift s left v x) thin right alive
  have initial : adjust v a x b = v b := by simp [adjust,spike,ne.symm]
  rw [initial] at terminal
  have past : reads s v P b = reads s (adjust v a x) P b := by
    funext i
    have diff := all i
    rw [initial] at diff
    omega
  have witness := (starts s thin left P v x).watch bound
    (le_trans ((lastSize thin P).2 b) right) ⟨keep,by omega⟩ L
  rcases witness with same | changed
  · left
    rw [trace,trace,zero]
    exact Prod.ext rfl same
  · right
    rw [trace,trace,zero]
    exact Prod.ext past changed

theorem noReference (thin : small s) (ne : a ≠ b) (left : size s a ≤ 1)
    (right : size s b ≤ 1) (P L : Plan I) (x : ℤ) :
    ¬ separates s a b P L x := by
  intro ok
  let v : Values I := fun _ => 0
  exact (obscured thin ne left right P L v x).elim (ok _ _) (ok _ _)

open Division.Demo

theorem originalLine (P L : Plan Demo.I) (x : ℤ) :
    ¬ separates line Demo.a Demo.b P L x := by
  have thin : small line := by
    rintro (_|(_|⟨⟩)) <;> simp [size,gain,line,Demo.three,Fintype.sum_option]
  apply noReference thin (by decide) <;> simp [size,gain,line,Demo.three,Fintype.sum_option,Demo.a,Demo.b]

end JointDecision.Raw
