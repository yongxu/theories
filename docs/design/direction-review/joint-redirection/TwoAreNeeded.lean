import OpenTwo

/-! The first contact need not transfer in units. Even with shared
inheritance two divisions are sometimes necessary, with no bound on contacts. -/
set_option autoImplicit false
namespace JointDecision.Field.Cut
open Division
variable {I K : Type} {s : Stock I K} {b : I → Bool} {p : I}
    {t : Stock (Option I) (Option K)} {n : ℕ}

def EvenRows (s : Stock I K) := ∀ i k, (2 : ℤ) ∣ s i k

theorem EvenRows.divides (h : EvenRows s) (b : I → Bool) : Divides s b 2 :=
  fun i _ _ k => dvd_mul_of_dvd_left (h i k) _

theorem EvenRows.once (h : EvenRows s) (e : Event s p t) (b : I → Bool) :
    Divides t (heirs b p) 2 := by
  have other (i : Option I) (diff : parent p i ≠ p) (k : Option K) : 2 ∣ t i k := by
    cases i with
    | none => exact (diff rfl).elim
    | some r =>
      rw [e.away r diff]
      cases k with
      | none => exact dvd_zero _
      | some k => exact h _ _
  intro i j off k
  by_cases ip : parent p i = p
  · have jp : parent p j ≠ p := fun eq => off (congrArg b (ip.trans eq.symm))
    exact dvd_mul_of_dvd_right (other j jp k) _
  · exact dvd_mul_of_dvd_left (other i ip k) _

theorem EvenRows.keep [Fintype K] [DecidableEq I] (h : EvenRows s) (i j : I) :
    EvenRows (retain s i j) := by
  intro r k
  by_cases e : r = j
  · subst r;rw [retained,tilt];exact dvd_add (h _ _) (dvd_mul_of_dvd_right (h _ _) _)
  · rw [untouched s e];exact h _ _

theorem EvenRows.pay [Fintype K] [DecidableEq I] (h : EvenRows s) (i j : I) :
    EvenRows (Division.pay s i j) := by
  intro r k
  rw [Division.pay]
  split
  · exact dvd_sub (h _ _) (dvd_mul_of_dvd_right (h _ _) _)
  · exact h.keep _ _ _ _

theorem null (h : Divides s b 2) {m : Mode} : ¬Reach m UnitGain s b 0 := by
  intro found
  obtain ⟨r,_,even,ok⟩ := found.lower (fun _ => Or.inr rfl) h
  rcases ok with l|l <;> rw [l] at even <;> omega

theorem atLeastTwo (h : EvenRows s) {m : Mode} (found : Reach m UnitGain s b n) : 2 ≤ n := by
  induction found with
  | hit off on ok => exact (null (m := m) (h.divides _) (.hit off on ok)).elim
  | keep _ _ ih => exact ih (h.keep _ _)
  | pay _ _ ih => exact ih (h.pay _ _)
  | @divide _ _ _ _ _ _ n evt _ r _ =>
    cases n with
    | zero => exact (null (h.once evt _) r).elim
    | succ => omega

def pairSide := alone (I := Option Unit) none

theorem sharp :
    Grown (Demo.pair 2) ∧ Reach .sharing UnitGain (Demo.pair 2) pairSide 2 ∧
    (∀ n, Reach .sharing UnitGain (Demo.pair 2) pairSide n → 2 ≤ n) ∧
    (∀ n, ¬Reach .whole UnitGain (Demo.pair 2) pairSide n) := by
  have h : EvenRows (Demo.pair 2) := by
    intro i k
    have eq : k = none := Subsingleton.elim _ _
    subst k;cases i <;> simp [Demo.pair,divide]
  refine ⟨Demo.pair_grown _,?_,fun _ => atLeastTwo h,?_⟩
  · exact openTwo (i := none) (j := some ()) (k := none) (by decide) (by decide)
  · intro _ found
    obtain ⟨r,_,dv,ok⟩ := found.lower (fun _ => Or.inl rfl) (h.divides _)
    rcases ok with e|e <;> rw [e] at dv <;> omega

end JointDecision.Field.Cut
