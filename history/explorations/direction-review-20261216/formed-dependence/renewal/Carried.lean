import RunAgain

namespace Division.Return
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {i j : I}

theorem moves_difference (r : Ready s i j) (v : Values I) (x : ℤ) :
    pass s (adjust v i x) i j = adjust (pass s v i j) j x := by
  funext k
  by_cases a : k = i
  · subst k
    rw [(passes_unit _ r.1 r.2.1).1,adjust,(passes_unit _ r.1 r.2.1).1]
    simp [spike,r.1]
  by_cases b : k = j
  · subst k
    simp [pass,effect,adjust,spike,r.1.symm,r.2.1,add_assoc]
  simp [pass,effect,a,b,adjust,spike]

namespace Turn

/-- Transport ordinary data with the same unit paid transfer at every
turn. The local response coefficients take the mid-contact return. -/
def data (p : Turn I K) (v : Values I) : Nat → Values I
  | 0 => v
  | n+1 =>
    let z := p.atTurn n
    pass z.stock (data p v n) z.sender z.receiver

theorem travels {p : Turn I K} (h : p.valid) (v : Values I) (x : ℤ) (n : Nat) :
    p.data (adjust v p.sender x) n =
      adjust (p.data v n) (p.atTurn n).sender x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := iterate h n
    rw [data,data,ih,moves_difference (a.1.forward a.2.1)]
    rw [show p.atTurn (n+1) = (p.atTurn n).advance by
      rw [atTurn,Function.iterate_succ_apply']; rfl]
    rfl

/-- All three role responses recur after four uses. Role labels rotate
after three. The perpetual witness cannot supply unbounded novelty. -/
abbrev Triple (K : Type) := Row K × Row K × Row K
def profile (p : Turn I K) : Triple K := (p.stock p.sender,p.stock p.receiver,p.stock p.third)
def turnRows (q : Triple K) : Triple K := (shift q.1 2 q.2.1,q.2.2,scale (-1) q.2.1)

theorem profile_step {p : Turn I K} (h : p.valid) :
    p.advance.profile = turnRows p.profile := by
  have b := returns (h.1.unit _ h.2.1) (h.1.link _ h.2.1)
  simp only [profile,advance,turnRows,target _ h.2.1.symm,source,
    outside _ h.2.2.1 h.2.2.2,b.1,b.2]

theorem cycle_four {p : Turn I K} (h : p.valid) :
    p.advance.advance.advance.advance.profile = p.profile := by
  rw [profile_step (next (next (next h))),profile_step (next (next h)),
    profile_step (next h),profile_step h]
  simp only [turnRows]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext k <;> simp only [shift,scale] <;> ring

theorem profile_period {p : Turn I K} (h : p.valid) (n : Nat) :
    (p.atTurn (n+4)).profile = (p.atTurn n).profile := by
  rw [Nat.add_comm,atTurn,Function.iterate_add_apply]
  exact cycle_four (iterate h n)

theorem roles_period (p : Turn I K) (n : Nat) :
    let z := p.atTurn n
    let q := p.atTurn (n+3)
    (q.sender,q.receiver,q.third) = (z.sender,z.receiver,z.third) := by
  unfold atTurn
  rw [Nat.add_comm,Function.iterate_add_apply]
  rfl

end Turn
end Division.Return
