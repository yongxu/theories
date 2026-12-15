import Indispensable

set_option autoImplicit false

/-!
Characterization of when a choice system `P : Choices S E O` admits a coarsest
sufficient compression (`P.hasLeast`) on occurring raw readings `o : O`, where
each live offer may emit a nondeterministic set of readings and unreachable
readings are ignored in the refinement comparison.

Scope note: "coarsest" here ranges only over mathematically arbitrary readings
`obs : O → V` under the same authorization rule `P.enough`. It does not assume
that such readings are implementable or learnable.
-/

namespace Intrinsic.Repair.Choices

universe u

variable {S E O : Type u} (P : Choices S E O)

private theorem ne_imp_apart {V : Type u} {obs : O → V}
    (hLeast : P.least obs) {o p : O}
    (ho : P.occurs o) (hp : P.occurs p) (hne : obs o ≠ obs p) :
    P.apart o p := by
  intro W read hRead heq
  exact hne (hLeast.2 W read hRead o p ho hp heq)

private theorem eq_of_not_required {V : Type u} {obs : O → V}
    (hf : P.serves P.clean) (hLeast : P.least obs) {o p : O}
    (ho : P.occurs o) (hco : P.clean o) (hnr : ¬P.required o) (hp : P.occurs p) :
    obs o = obs p := by
  apply Classical.byContradiction
  intro hne
  have hap : P.apart o p := ne_imp_apart P hLeast ho hp hne
  cases (P.apart_iff hf o p).mp hap with
  | inl h => exact hnr h.1
  | inr h => exact h.2 hco

/-- Under total emission (`total`), a coarsest sufficient compression of raw
readings exists iff `P` is served by `P.clean` and either no state is due,
every occurring reading is clean, or every occurring clean reading is required. -/
theorem least_iff (total : ∀ x d, ∃ o, P.emit x d o) :
    P.hasLeast ↔ P.serves P.clean ∧
      ((∀ x, ¬P.due x) ∨ (∀ o, P.occurs o → P.clean o) ∨
        ∀ o, P.occurs o → P.clean o → P.required o) := by
  constructor
  · intro h
    have ⟨V, obs, hLeast⟩ := h
    have hf : P.serves P.clean := P.enough_serves hLeast.1
    refine ⟨hf, ?_⟩
    cases Classical.em (∀ x, ¬P.due x) with
    | inl hNoDue => exact Or.inl hNoDue
    | inr hNoDue =>
      right
      cases Classical.em (∀ o, P.occurs o → P.clean o) with
      | inl hAllClean => exact Or.inl hAllClean
      | inr hAllClean =>
        right
        intro o ho hco
        apply Classical.byContradiction
        intro hnr
        apply hNoDue
        intro x hx
        have ⟨b, hbValid⟩ := hLeast.1
        have ⟨d, hxd, hEmit⟩ := hbValid.2 x hx
        have ⟨t, hxt⟩ := total x d
        have htOcc : P.occurs t := ⟨x, d, hxd, hxt⟩
        have hbt : b (obs t) := hEmit t hxt
        apply hAllClean
        intro p hp
        have h1 : obs o = obs t := eq_of_not_required P hf hLeast ho hco hnr htOcc
        have h2 : obs o = obs p := eq_of_not_required P hf hLeast ho hco hnr hp
        have hbp : b (obs p) := by
          rw [← h2, h1]
          exact hbt
        exact hbValid.1 p hbp
  · intro ⟨hf, hCase⟩
    cases hCase with
    | inl hNoDue =>
      refine ⟨ULift.{u} Bool, fun _ => flag.{u} False, ?_, ?_⟩
      · exact ⟨fun _ => False, fun _ h => False.elim h,
          fun x hx => False.elim (hNoDue x hx)⟩
      · intro _ _ _ _ _ _ _ _
        rfl
    | inr hRest =>
      refine ⟨ULift.{u} Bool, fun o => flag.{u} (P.clean o),
        P.valid_enough (P.valid_clean hf), ?_⟩
      intro W read hRead o p ho hp heq
      apply (flag_eq.{u} (P.clean o) (P.clean p)).mpr
      cases hRest with
      | inl hAllClean =>
        exact ⟨fun _ => hAllClean p hp, fun _ => hAllClean o ho⟩
      | inr hAllReq =>
        constructor
        · intro hco
          apply Classical.byContradiction
          intro hncp
          have hap : P.apart o p :=
            (P.apart_iff hf o p).mpr (Or.inl ⟨hAllReq o ho hco, hncp⟩)
          exact hap W read hRead heq
        · intro hcp
          apply Classical.byContradiction
          intro hnco
          have hap : P.apart o p :=
            (P.apart_iff hf o p).mpr (Or.inr ⟨hAllReq p hp hcp, hnco⟩)
          exact hap W read hRead heq

end Intrinsic.Repair.Choices
