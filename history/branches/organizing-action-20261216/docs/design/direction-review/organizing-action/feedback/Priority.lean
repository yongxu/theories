import OneLook

/-! Can my experiment be informative at the very position at which
a second participant needs to be heard? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.OneLook

/-- This needs only separation, not the eventual ability to recover.
Every fixed experiment that identifies the private reversal has a
branch in which an immediate paired visit is wholly hidden. -/
theorem conflict (h : H) (xs : List Bool) (live : size h ≠ 0)
    (tells : port (sendWord h false xs) ≠ port (sendWord h true xs)) :
    ∃ c, ¬ Binary (sendWord h c xs) := by
  by_cases a : Binary (sendWord h false xs)
  · refine ⟨true,?_⟩
    intro b
    rw [binary_iff] at a b
    have sum := opposed h h xs
    unfold size at *
    have eq : outside (sendWord h false xs) = outside (sendWord h true xs) := by omega
    rw [read_outside,read_outside,eq] at tells
    contradiction
  · exact ⟨false,a⟩

/-- The cost to the other party can be larger on the even beat.
The extra unit follows from parity and the need to separate. -/
theorem peak (h : H) (xs : List Bool) (one : size h = 1)
    (tells : port (sendWord h false xs) ≠ port (sendWord h true xs)) :
    ∃ c, (if xs.length%2 = 0 then 3 else 2) ≤ size (sendWord h c xs) := by
  obtain ⟨c,blocked⟩ := conflict h xs (by omega) tells
  rw [binary_iff] at blocked
  have parity := (range h c xs).2
  exact ⟨c,by split <;> omega⟩

theorem double (h : H) (b : Bool) : outside (hit (hit h b) b) = outside h :=
  twice_outside h (some b)

/-- The second visitor can take its two beats immediately after
the first pulse, or after its companion. Same pulses, same clocks,
same end balance. -/
theorem placement (h : H) (a b : Bool) :
    outside (hit (hit (hit (hit h a) b) b) a) = outside h ∧
    outside (hit (hit (hit (hit h a) a) b) b) = outside h := by
  constructor
  · rw [hit_outside,double,hit_outside]; omega
  · rw [double,double]

theorem access (h : H) (a : Bool) (one : size h = 1) :
    (Binary (hit h a) ↔ port (hit h a) = none) ∧ Binary (hit (hit h a) a) := by
  rw [binary_iff,binary_iff,silent]
  have dist := unit h a
  have restores : size (hit (hit h a) a) = 1 := by rw [size,double]; exact one
  omega

/-- The record even includes the middle of the second visit. If
the first inquiry went high, neither that record nor the endpoint
can give the second visitor a voice. -/
def early (h : H) (a b : Bool) :=
  [port h,port (hit h a),port (hit (hit h a) b),port (hit (hit (hit h a) b) b),
    port (hit (hit (hit (hit h a) b) b) a)]

def later (h : H) (a b : Bool) :=
  [port h,port (hit h a),port (hit (hit h a) a),port (hit (hit (hit h a) a) b),
    port (hit (hit (hit (hit h a) a) b) b)]

theorem nested_visit (h : H) (one : size h = 1) :
    ∃ a, early h a true = early h a false := by
  have tells : port (sendWord h false [true]) ≠ port (sendWord h true [true]) :=
    (binary_iff h).mpr (by omega)
  obtain ⟨c,blind⟩ := conflict h [true] (by omega) tells
  let a := via c true
  have same : port (hit (hit h a) true) = port (hit (hit h a) false) := by
    by_cases eq : port (hit (hit h a) true) = port (hit (hit h a) false)
    · exact eq
    · exact (blind eq).elim
  refine ⟨a,?_⟩
  rw [early,early,same]
  simp only [read_outside,double,(placement ..).1]

theorem consecutive (h : H) (one : size h = 1) (a b a' b' : Bool)
    (same : later h a b = later h a' b') : a = a' ∧ b = b' := by
  have distinguish (g : H) (ok : Binary g) {u v : Bool}
      (eq : port (hit g u) = port (hit g v)) : u = v := by
    cases u <;> cases v <;> first | rfl | exact (ok eq).elim | exact (ok eq.symm).elim
  simp only [later,List.cons.injEq,true_and] at same
  have eq : a = a' := distinguish h ((binary_iff h).mpr (by omega)) same.1
  subst a'
  exact ⟨rfl,distinguish _ (access h a one).2 same.2.2.1⟩

end Organizing.Ports.Drafts.Feedback.Arrival.OneLook
