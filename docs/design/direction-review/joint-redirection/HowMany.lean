import TwoNames

/-! The exact alternatives in terms of local and joint observability.
A rule with any number of names can be replaced by one sending at most
one of three names. This uses additivity of both records. -/
set_option autoImplicit false
namespace JointDecision.Reports
variable {V M : Type} [AddCommGroup V] [AddCommGroup M] {f : Maps V M}

def blind (f : Maps V M) := ∀ i, ∃ v w, f i v 1 = f i w 0

omit [AddCommGroup V] [AddCommGroup M] in
theorem one : coordinated (read f) yes Unit ↔ ¬ edge f := by
  rw [canName]
  exact ⟨fun ⟨n,good⟩ ⟨v,w,p⟩ => good v w p (Subsingleton.elim _ _),
    fun off => ⟨fun _ => (),fun v w p _ => off ⟨v,w,p⟩⟩⟩

theorem blindIff (h : linear f) : blind f ↔ edge f := by
  constructor
  · intro none
    apply Classical.byContradiction
    intro off
    obtain ⟨i,ok⟩ := h.plain.mp (one.mpr off)
    obtain ⟨v,w,bad⟩ := none i
    exact ok v w bad
  · rintro ⟨v,w,u,l,r⟩ i
    cases i
    · exact ⟨v,u,l⟩
    · exact ⟨w,u,r⟩

theorem classification (h : linear f) :
    (coordinated (read f) yes Unit ↔ ¬ blind f) ∧
    (coordinated (read f) yes Bool ↔ ¬ blind f ∨ noOdd f) ∧
    (single (read f) yes Bool ↔ ¬ blind f ∨ noOdd f) ∧
    (single (read f) yes (Option Bool) ↔ ¬ hidden f 1) ∧
    (∀ K : Type, coordinated (read f) yes K → single (read f) yes (Option Bool)) := by
  rw [blindIff h]
  exact ⟨one,exactTwo h,twoEnough h,threeEnough h,
    fun _ win => (threeEnough h).mpr (detectable win)⟩

end JointDecision.Reports
