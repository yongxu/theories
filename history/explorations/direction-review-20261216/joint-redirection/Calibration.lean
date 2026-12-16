import NoBaseline

/-!
A receiver can compare two changes in its own readings. The first is
measured before injection, the second after it. No reference run or
initial offset is supplied. The factor is fixed by the contact law.
-/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I]
  {s : Stock I K} {a b : I}

/-- A finite reading of the trace. k counts the preparatory reverse
contacts before the first forward pulse. -/
def residual (k : Nat) (α : ℤ) (t : Trace) :=
  (t.2 1 - t.1 (k+1)) - (1+α) * (t.1 (k+1) - t.1 k)

theorem two (s : Stock I K) (ne : a ≠ b) (v : Values I) (x : ℤ) :
    residual 0 (gain (s a) (s a)) (trace s a b [(a,b)] [(a,b)] v x) =
      x * (gain (s a) (s b) * (1 + gain (s a) (s a))) := by
  simp [residual,trace,reads,play,stock,effect,adjust,spike,ne,ne.symm,cross _ ne]
  ring

theorem three (s : Stock I K) (ne : a ≠ b) (v : Values I) (x : ℤ) :
    let t := retain s b a
    residual 1 (gain (t a) (t a)) (trace s a b [(b,a),(a,b)] [(a,b)] v x) =
      x * (gain (t a) (t b) * (1 + gain (t a) (t a))) :=
  two (retain s b a) ne (Division.send s v b a) x

def ready (s : Stock I K) (a b : I) :=
  gain (s a) (s b) ≠ 0 ∧ gain (s a) (s a) ≠ -1

omit [DecidableEq I] in
theorem useful (ok : ready s a b) :
    gain (s a) (s b) * (1 + gain (s a) (s a)) ≠ 0 :=
  mul_ne_zero ok.1 (by have := ok.2;omega)

theorem perform (ne : a ≠ b) (h : ready s a b) :
    live s a b [(a,b)] [(a,b)] ∧ separates s a b [(a,b)] [(a,b)] 1 := by
  have g := useful h
  constructor
  · exact ⟨⟨⟨.inl rfl,.inr rfl,ne,h.1⟩,trivial⟩,
      ⟨.inl rfl,.inr rfl,ne,by rw [stock,stock,cross _ ne];exact g⟩,trivial⟩
  · intro v w eq
    have wrong := congrArg (residual 0 (gain (s a) (s a))) eq
    rw [two s ne,two s ne,one_mul,zero_mul] at wrong
    exact g wrong

theorem prepare (ne : a ≠ b) (hit : gain (s a) (s b) ≠ 0)
    (small : gain (s a) (s a) = -1)
    (one : gain (s b) (s b) ≠ -1) (two : gain (s b) (s b) ≠ -2) :
    ready (retain s b a) a b := by
  have rev : gain (s b) (s a) ≠ 0 := by rw [swap];exact hit
  constructor
  · rw [swap,cross s ne.symm]
    exact mul_ne_zero rev (by omega)
  · rw [retained,shape,small]
    have p := mul_ne_zero (pow_ne_zero 2 rev) (show 2 + gain (s b) (s b) ≠ 0 by omega)
    omega

theorem reverseFirst (ne : a ≠ b) (hit : gain (s a) (s b) ≠ 0)
    (ok : ready (retain s b a) a b) :
    live s a b [(b,a),(a,b)] [(a,b)] ∧ separates s a b [(b,a),(a,b)] [(a,b)] 1 := by
  obtain ⟨active,split⟩ := perform ne ok
  have rev : gain (s b) (s a) ≠ 0 := by rw [swap];exact hit
  refine ⟨⟨⟨⟨.inr rfl,.inl rfl,ne.symm,rev⟩,active.1⟩,active.2⟩,?_⟩
  intro v w eq
  apply split (Division.send s v b a) (Division.send s w b a)
  have h := congrArg Prod.snd eq
  exact Prod.ext (funext fun t => congrFun (congrArg Prod.fst eq) (t+1)) h

/-- The protocol may choose arbitrary fixed live preparations, input
amplitude and continuation. A unit input and two or three contacts
meet the optimal bound whenever it can be met. -/
theorem time (s : Stock I K) (ne : a ≠ b) (k : Nat) :
    possible s a b k ↔
    gain (s a) (s b) ≠ 0 ∧
    ((gain (s a) (s a) ≠ -1 ∧ 2 ≤ k) ∨
      (gain (s b) (s b) ≠ -1 ∧ gain (s b) (s b) ≠ -2 ∧ 3 ≤ k)) := by
  constructor
  · rintro ⟨P,L,x,run,le,ok⟩
    obtain ⟨hit,two,up|⟨one,large,three⟩⟩ := need ne run ok
    · exact ⟨hit,.inl ⟨up,two.trans le⟩⟩
    · exact ⟨hit,.inr ⟨one,large,three.trans le⟩⟩
  · rintro ⟨hit,h⟩
    by_cases small : gain (s a) (s a) = -1
    · obtain ⟨one,two,enough⟩ := h.resolve_left (fun p => p.1 small)
      obtain ⟨path,works⟩ := reverseFirst ne hit (prepare ne hit small one two)
      exact ⟨_,_,_,path,enough,works⟩
    · have enough : 2 ≤ k := by omega
      obtain ⟨path,works⟩ := perform ne ⟨hit,small⟩
      exact ⟨_,_,_,path,enough,works⟩

end JointDecision.Raw
