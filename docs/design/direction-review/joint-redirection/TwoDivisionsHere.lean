import ActOnTheSum

/-! Identify three actual descendants. Keep the old coordinates:
their coefficients are proved zero, not cropped out of the field. -/
set_option autoImplicit false
namespace InTime.SharedDecision
open Division Division.Return WhoActs JointDecision.Field

def place {I : Type} (p : I) : Demo.I → Option (Option I)
  | none => none
  | some none => some none
  | some (some _) => some (some p)

variable {I K : Type} [DecidableEq I] {p : I} {s : Stock I K}
    {v : Values I} {w : Values (Option I)} {u : Values (Option (Option I))}

def family (s : Stock I K) (p : I) (u : Values (Option (Option I))) :
    Situation Demo.I (Option (Option K)) :=
  ⟨splitAt (splitAt s p 1) none 1 ∘ place p,u ∘ place p⟩

theorem formed (s : Stock I K) (p : I) :
    Event s p (splitAt s p 1) ∧
    Event (splitAt s p 1) none (splitAt (splitAt s p 1) none 1) :=
  ⟨lawful ..,lawful ..⟩

theorem total (x : inherits v p w) (y : inherits w none u) (s : Stock I K) :
    ∑ i, (family s p u).data i = v p := by
  have b := y.2 (some p) (by simp)
  have a := x.1
  have m := y.1
  simp [family,Fintype.sum_option,place]
  omega

variable [Fintype K]

theorem shape (gone : s p = 0) (u : Values (Option (Option I))) :
    Hub (family s p u).rows Demo.m := by
  constructor
  · simp [family,size,gain,Fintype.sum_option,Demo.m,place,splitAt,divide]
  · rintro (_|(_|⟨⟨⟩⟩)) im <;>
      simp_all [family,size,gain,Fintype.sum_option,Demo.m,place,splitAt,divide]
  · rintro (_|(_|⟨⟨⟩⟩)) im <;>
      simp_all [family,gain,Fintype.sum_option,Demo.m,place,splitAt,divide]
  · rintro (_|(_|⟨⟨⟩⟩)) (_|(_|⟨⟨⟩⟩)) im jm ij <;>
      simp_all [family,gain,Fintype.sum_option,Demo.m,place,splitAt,divide]

/-- None of the three can currently send a nonzero response to
another family merely by virtue of its new internal relations. -/
theorem isolated (gone : s p = 0) (j : I) (ne : j ≠ p) (l : Demo.I) :
    let b := splitAt (splitAt s p 1) none 1
    gain (b (place p l)) (b (some (some j))) = 0 := by
  rcases l with _|(_|⟨⟨⟩⟩) <;> simp [gain,Fintype.sum_option,place,splitAt,divide,ne,gone]

end InTime.SharedDecision
