import Translation

/-! One source, two distinct places where the changes can be read.
Only the first place sees a pre-input change. Only the second sees a
post-input change. This does not by itself give either place a new
route for further transmission. -/
set_option autoImplicit false
namespace JointDecision.Raw
open Division
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {a b c : I}

structure Fork (s : Stock I K) (a b c : I) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  first : gain (s a) (s b) = 1
  second : gain (s a) (s c) = 1

/-- All readings of one site in the same two-contact run. -/
def localTrace (s : Stock I K) (a b c i : I) (v : Values I) (x : ℤ) :=
  trace s a i [(a,b)] [(a,c)] v x

def early (t : Trace) := t.1 1 - t.1 0
def lateChange (t : Trace) := t.2 1 - t.2 0

namespace Fork

theorem liveBoth (h : Fork s a b c) :
    Active s (fun _ => True) [(a,b),(a,c)] := by
  refine ⟨⟨trivial,trivial,h.ab,by rw [h.first];decide⟩,⟨trivial,trivial,h.ac,?_⟩,trivial⟩
  rw [untouched _ h.ab,untouched _ h.bc.symm,h.second];decide

theorem before (h : Fork s a b c) (v : Values I) (x : ℤ) :
    early (localTrace s a b c b v x) = v a := by
  simp [early,localTrace,trace,reads,play,effect,h.first]

theorem later (h : Fork s a b c) (v : Values I) (x : ℤ) :
    lateChange (localTrace s a b c c v x) = v a + x := by
  simp [lateChange,localTrace,trace,reads,play,stock,effect,adjust,spike,
    h.ab,h.ac.symm,h.bc.symm,untouched _ h.ab,untouched _ h.bc.symm,h.second]

theorem together (h : Fork s a b c) (v : Values I) (x : ℤ) :
    lateChange (localTrace s a b c c v x) - early (localTrace s a b c b v x) = x := by
  rw [h.later,h.before,add_sub_cancel_left]

/-- Even complete individual histories have the two *different*
ambiguities. No bounds on the squared lengths are needed here. -/
theorem firstSame (h : Fork s a b c) (v : Values I) (x : ℤ) :
    localTrace s a b c b v x = localTrace s a b c b v 0 := by
  refine Prod.ext rfl (funext fun j => ?_)
  cases j <;> simp [localTrace,trace,reads,play,effect,h.bc,adjust,spike,h.ab.symm]

theorem lastSame (h : Fork s a b c) (v : Values I) (x : ℤ) :
    localTrace s a b c c v x = localTrace s a b c c (adjust v a x) 0 := by
  apply Prod.ext <;> funext j <;> cases j <;>
    simp [localTrace,trace,reads,play,effect,h.bc.symm,h.ab,zero,adjust,spike,h.ac.symm]

theorem exhausted (h : Fork s a b c)
    (one : size s a = 1) (left : size s b = 1) (right : size s c = 1) :
    let t := stock s [(a,b),(a,c)]
    size t b = 0 ∧ size t c = 0 ∧
      ∀ i, gain (t b) (t i) = 0 ∧ gain (t c) (t i) = 0 := by
  intro t
  have e : size t b = 0 := by
    have u := change s a b
    rw [h.first,one,left] at u
    rw [show t = retain (retain s a b) a c from rfl,size,untouched _ h.bc]
    exact u
  have f : size t c = 0 := by
    have u : size (retain s a b) c = size s c := by rw [size,untouched _ h.bc.symm];rfl
    have v : size (retain s a b) a = size s a := by rw [size,untouched _ h.ab];rfl
    rw [show t = retain (retain s a b) a c from rfl,change,u,v,
      untouched _ h.ab,untouched _ h.bc.symm,h.second,one,right];decide
  exact ⟨e,f,fun i => ⟨inert e i,inert f i⟩⟩

end Fork
end JointDecision.Raw
