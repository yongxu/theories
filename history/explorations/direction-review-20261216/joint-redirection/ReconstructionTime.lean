import Calibration

/-! The same time bound suffices to recover every integer input, even
though the lower bound only asks to distinguish one input from zero. -/
set_option autoImplicit false

namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I] {a b : I}

theorem scaled (s : Stock I K) (ne : a ≠ b) (k : Nat) :
    possible s a b k ↔
    ∃ P L, live s a b P L ∧ P.length + L.length ≤ k ∧
    ∃ f : Trace → ℤ, ∃ d : ℤ, d ≠ 0 ∧ ∀ v x, f (trace s a b P L v x) = x*d := by
  constructor
  · intro ok
    obtain ⟨hit,h⟩ := (time s ne k).mp ok
    by_cases small : gain (s a) (s a) = -1
    · obtain ⟨one,two,enough⟩ := h.resolve_left (fun p => p.1 small)
      have ready' := prepare ne hit small one two
      exact ⟨_,_,(reverseFirst ne hit ready').1,enough,_,_,useful ready',three s ne⟩
    · have r : ready s a b := ⟨hit,small⟩
      exact ⟨_,_,(perform ne r).1,by change 2 ≤ k;omega,_,_,useful r,two s ne⟩
  · rintro ⟨P,L,run,le,f,d,nonzero,decode⟩
    refine ⟨P,L,1,run,le,?_⟩
    intro v w same
    have bad := congrArg f same
    rw [decode,decode,one_mul,zero_mul] at bad
    exact nonzero bad

open Division.Demo

theorem comparisons (k : Nat) :
    Formed (Demo.three 1 1 1) ∧ Formed (Demo.three 1 1 0) ∧
    (possible (Demo.three 1 1 1) Demo.a Demo.b k ↔ 2 ≤ k) ∧
    (possible (Demo.three 1 1 0) Demo.a Demo.b k ↔ 3 ≤ k) ∧
    ¬ possible (retain line m Demo.b) Demo.a Demo.b k ∧
    ¬ possible (pay line m Demo.b) Demo.a Demo.b k := by
  have ne : Demo.a ≠ Demo.b := by decide
  refine ⟨(shares 1).1,(shares 0).1,?_,?_,?_,?_⟩ <;>
    rw [time _ ne] <;> simp [gain,retain,pay,effect,line,Demo.three,Demo.a,Demo.b,m,Fintype.sum_option]
  omega

end JointDecision.Raw
