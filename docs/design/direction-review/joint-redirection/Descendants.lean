import AcrossDivision

/-! Exclusive inheritance retains every coordinate divisibility barrier.
Even shared inheritance retains disjointness. New components can join
siblings, but a pair of siblings never straddles a cut by ancestry. -/
set_option autoImplicit false
namespace JointDecision.Field.Cut
open Division
variable {I K : Type} {s : Stock I K} {p : I} {t : Stock (Option I) (Option K)}
    {b : I → Bool} {d : ℤ}

def parent (p : I) : Option I → I
  | none => p
  | some i => i

def heirs (b : I → Bool) (p : I) (i : Option I) := b (parent p i)

theorem fresh (e : Balance s p t) {i : Option I} (on : t i none ≠ 0) :
    parent p i = p := by
  cases i with
  | none => rfl
  | some i =>
    by_contra ne
    exact on (by rw [e.away i ne]; rfl)

theorem inherited (e : Event s p t) (strict : d ≠ 0 → Split s p t)
    (i : Option I) (k : K) (x : ℤ) (old : d ∣ s (parent p i) k * x) :
    d ∣ t i (some k) * x := by
  have child (same : parent p i = p) :
      d ∣ t none (some k) * x ∧ d ∣ t (some p) (some k) * x := by
    rw [same] at old
    by_cases eq : d = 0
    · subst d
      by_cases z : x = 0
      · simp [z]
      rw [zero_dvd_iff] at old
      obtain ⟨l,r⟩ := e.no_import ((mul_eq_zero.mp old).resolve_right z)
      simp [l,r]
    · have bal := e.balance (some k)
      rw [extend] at bal
      rcases (strict eq).exclusive k with z|z
      · rw [z,zero_add] at bal
        simp [z,bal,old]
      · rw [z,add_zero] at bal
        simp [z,bal,old]
  cases i with
  | none => exact (child rfl).1
  | some j =>
    by_cases jp : j = p
    · subst j;exact (child rfl).2
    · rw [e.away j jp]; exact old

theorem Divides.fork (h : Divides s b d) (e : Event s p t)
    (strict : d ≠ 0 → Split s p t) : Divides t (heirs b p) d := by
  intro i j ne k
  cases k with
  | none =>
    by_cases l : t i none = 0
    · simp [l]
    have r : t j none = 0 := Classical.byContradiction fun r =>
      ne (congrArg b ((fresh e.toBalance l).trans (fresh e.toBalance r).symm))
    simp [r]
  | some k =>
    apply inherited e strict
    rw [mul_comm]
    exact inherited e strict _ _ _ (h _ _ ne.symm _)

end JointDecision.Field.Cut
