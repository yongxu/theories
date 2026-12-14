import WhereAgain

/-! Remove conservation of the reading. Pairing does not recreate
a lost total. It realizes exactly the one jointly present. -/
set_option autoImplicit false
namespace JointDecision.Field
open Division
variable {I K : Type} [Fintype K] [DecidableEq I] {s : Stock I K} {p : I}
    {t : Stock (Option I) (Option K)}

theorem totalIff (z : s p = 0) (e : Event s p t) (unit : Cut.UnitGain (t none none))
    (u δ : Values (Option I)) (x : ℤ) :
    (Division.send t (u+δ) none (some p) (some p) = x + δ none + δ (some p)) ↔
      u none + u (some p) = x := by
  rw [effect,if_pos rfl,(fromZero z e).1,sq_eq_one_iff.mpr unit,mul_one]
  simp only [Pi.add_apply]
  omega

/-- Quantify over both directions, all allocations, both laws and
new changes on both children. The necessity already follows from the
one direction with no additional changes. -/
theorem alwaysRejoins (z : s p = 0) (e : Event s p t) (v : Values I) :
    (∀ u, inherits v p u → ∀ δ : Values (Option I),
      let x := v p + δ none + δ (some p)
      Rejoined t (u+δ) none (some p) x ∧ Rejoined t (u+δ) (some p) none x) ↔
      Cut.UnitGain (t none none) := by
  constructor
  · intro all
    apply (restoresIff z e v).mp
    intro u h
    simpa using (all u h 0).1.kept
  · exact fun unit _ h => rejoin z e unit h

/-- With a fixed allocation a correct result alone does not even
certify that the receiver obtained anything from the sender. -/
theorem onOneCase (z : s p = 0) (e : Event s p t)
    {v : Values I} {u : Values (Option I)} (ok : inherits v p u) (δ : Values (Option I)) :
    (Division.send t (u+δ) none (some p) (some p) = v p + δ none + δ (some p)) ↔
      (u none + δ none = 0 ∨ Cut.UnitGain (t none none)) := by
  rw [effect,if_pos rfl,(fromZero z e).1,← ok.1]
  simp only [Pi.add_apply]
  rw [show Cut.UnitGain (t none none) ↔ (t none none)^2 = 1 from sq_eq_one_iff.symm,
    ← sub_eq_zero (a := (t none none)^2) (b := 1),← mul_eq_zero]
  rw [← sub_eq_zero]
  exact iff_of_eq (congrArg (fun n : ℤ => n = 0)
    (show u (some p) + δ (some p) + (u none + δ none) * (t none none)^2 -
      (u none + u (some p) + δ none + δ (some p)) =
      (u none + δ none) * ((t none none)^2 - 1) by ring))

end JointDecision.Field
