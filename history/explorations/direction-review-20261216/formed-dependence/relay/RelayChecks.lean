import RemainingField
import LastChoice

namespace Division.Return
variable {I K : Type} [DecidableEq I] [Fintype K]

/-- The original, unchanged paid data rule, with no three-turn schedule. -/
def valueAt (p : Nat → Pulse I K) (v : Values I) : Nat → Values I
  | 0 => v
  | n+1 => pass (p n).before (valueAt p v n) (p n).src (p n).dst

theorem passes_along (p : Nat → Pulse I K) (chain : ∀ n, FreshRelay.Follows (p n) (p (n+1)))
    (v : Values I) (x : ℤ) (n : Nat) :
    valueAt p (adjust v (p 0).src x) n = adjust (valueAt p v n) (p n).src x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [valueAt,valueAt,ih,moves_difference (p n).real.1.ready,(chain n).2.1]

/-- Even after filtering out failed histories, the endpoint with all
its paid data need not tell us which newly accessible site to use. -/
theorem no_choice (e : Pulse I K) (k : FreshRelay.Fork e) :
    ¬∃ choose : Stock I K → Values I → I,
      ∀ t v, BackAt e.before e.src v t →
        (∃ a, New t e.before e.src a) → New t e.before e.src (choose e.before v) := by
  rintro ⟨choose,h⟩
  apply FreshRelay.blind relay_laws reverse_act ⟨e,rfl,rfl,k⟩
  refine ⟨choose e.before (spike e.src 1),?_⟩
  intro b t r rev long
  have ret : BackAt e.before e.src (spike e.src 1) t := by
    refine ⟨b,r.1,r.2,(reverse_act r).1,?_⟩
    rw [forward_spike r.1.ready,forward_spike (reverse_act r).1.ready]
  obtain ⟨q,f⟩ := (FreshRelay.one_iff relay_laws).mpr ((FreshRelay.endless_iff relay_laws).mp long)
  exact (opens_iff rev _).mpr (h _ _ ret ⟨q.dst,(opens_iff rev _).mp f.opens⟩)

namespace Shared

def toRight : Pulse Sites Modes :=
  ⟨start,middle,right,result,real,by
    intro eq
    have u := complete left middle (by decide)
    rw [eq] at u
    exact before u⟩

/-- The four-site increase in direct contacts leaves the new sender
no fresh, effective partner. In fact the receiver had no blind peer. -/
theorem no_new_step : ¬∃ f, FreshRelay.Follows toRight f := by
  rw [FreshRelay.one_iff relay_laws]
  rintro ⟨a,o,_⟩
  have z : gain (start right) (start a) = 0 := o.2
  rcases a with _|(_|(_|⟨⟩)) <;>
    simp only [right,start,Division.Demo.b,coeff] at z <;> contradiction

/-- A positive unit increment by itself gives a false positive:
the left site is not a unit responder and the new sender couples
to it with gain two. The site is different from the holder. -/
theorem positive_but_unusable :
    left ≠ right ∧ gain (packetLeft toRight).w (result left) = 1 ∧
      size (result left) = 2 ∧ ¬New start result right left := by
  refine ⟨by decide,?_,?_,?_⟩
  · rw [packetLeft,remaining,stayed.1]
    change gain (total (row (-1) 1) (row 0 (-1))) (row 1 1) = _
    rw [total,shift_gain,coeff,coeff]; decide
  · rw [stayed.1,size,coeff]; decide
  · intro h
    obtain ⟨f,w,_⟩ := ((opens_iff toRight left).mpr h).next
    exact no_new_step ⟨f,w⟩

theorem no_signal (a : Sites) : ¬responds (packetLeft toRight) (toRight.after a) := by
  rw [heard]
  intro h
  obtain ⟨f,w,_⟩ := h.next
  exact no_new_step ⟨f,w⟩

end Shared
end Division.Return

namespace Division.Demo
open Division.Return

def firstUse : Pulse I K :=
  ⟨line,m,b,step line m b,reaches.2.1.fire right.1.symm,
    (reaches.2.1.changes (reaches.2.1.forward right.1.symm)).mpr rfl⟩

theorem first_fork : FreshRelay.Fork firstUse := by
  have h : Hub line m := reaches.2.1
  refine ⟨a,⟨by decide,h.apart b a right.1.symm left.1 (by decide)⟩,?_⟩
  exact can_iff.mpr ⟨left.1.symm,h.large,h.unit a left.1,h.link a left.1⟩

/-- On the original three sites every reachable fresh prefix has
exactly one responding site. No rotation or initial hub in the rule. -/
theorem one_answer {e : Pulse I K} (w : FreshRelay.Prefix firstUse e) :
    ∃! a, responds (packetLeft e) (e.after a) := by
  have k := w.fork relay_laws first_fork
  obtain ⟨f,h⟩ := (FreshRelay.one_iff relay_laws).mpr k
  refine ⟨f.dst,(heard _ _).mpr h.opens,?_⟩
  intro a q
  have diff (v : I) (p : FreshRelay.Opens e v) : e.src ≠ v ∧ e.dst ≠ v :=
    ⟨(can_iff.mp ((relay_laws.carry e.real p.1).mpr p.2)).1,p.1.1⟩
  have three (i j x y : I) (d : i ≠ j) (p : i ≠ x ∧ j ≠ x)
      (r : i ≠ y ∧ j ≠ y) : x = y := by
    revert i j x y
    simp [I,Option.forall]
  exact three _ _ _ _ e.real.1.ready.1 (diff _ ((heard _ _).mp q)) (diff _ h.opens)

end Division.Demo
