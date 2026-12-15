import UncertainRead

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- Every physically possible step from `Z` that can emit reading `o` under `R` is `Valid`. -/
def ValidReading (H : Presentation D E) (K : Mandate S E) (R : S → E → O → Prop)
    (Z : S → Prop) (lt : S → S → Prop) (o : O) : Prop :=
  ∀ x, Z x → ∀ e y, AddsOne H e x y → R x e o → Valid K Z lt x e y

/-- Robust viability certificate `(Z, lt)` for mandate `K` under uncertain reading relation `R`:
`Z` contains the root, `lt` is well-founded, all free arrivals from `Z` are `Valid`, and every
state in `Z` needing service has an active step that is either free or guaranteed to emit only
`ValidReading`s. -/
structure RobustViable (H : Presentation D E) (K : Mandate S E) (R : S → E → O → Prop)
    (Z : S → Prop) (lt : S → S → Prop) : Prop where
  start : Z D.root
  desc : WellFounded lt
  given : ∀ x, Z x → ∀ e y, AddsOne H e x y → K.free e → Valid K Z lt x e y
  service : ∀ x, Z x → K.need x → ∃ e y, AddsOne H e x y ∧ ¬K.optional e ∧
    (K.free e ∨ ∀ o, R x e o → ValidReading H K R Z lt o)

/-- Any robust viability certificate `(Z, lt)` is realized by the uniform reading rule
`ValidReading H K R Z lt` across all reading realizations `p` sampling `R`. -/
theorem RobustViable.realizes {H : Presentation D E} {K : Mandate S E} {R : S → E → O → Prop}
    {Z : S → Prop} {lt : S → S → Prop} (h : RobustViable H K R Z lt) :
    Robust H K R (ValidReading H K R Z lt) := by
  intro p hp
  refine reacts_of_valid h.start h.desc ?_ ?_
  · intro x hx e y hadd hb
    rcases hb with hfree | hvr
    · exact h.given x hx e y hadd hfree
    · exact hvr x hx e y hadd (hp x e)
  · intro x hx hn
    rcases h.service x hx hn with ⟨e, y, hadd, hno, hsrv⟩
    refine ⟨e, y, hadd, hno, ?_⟩
    rcases hsrv with hfree | hall
    · exact Or.inl hfree
    · exact Or.inr (hall (p x e) (hp x e))

/-- Exact feasibility criterion for robust reactive control under a total uncertain reading
relation `R`, eliminating the existential quantifier over reading rules. -/
theorem robust_iff (H : Presentation D E) (K : Mandate S E) (R : S → E → O → Prop)
    (total : ∀ x e, ∃ o, R x e o) :
    (∃ rule, Robust H K R rule) ↔ ∃ Z lt, RobustViable H K R Z lt := by
  constructor
  · rintro ⟨rule, hr⟩
    have hup : Reacts H K (mayOpen K R rule) := hr.upper total
    refine ⟨(gated H (mayOpen K R rule)).Reach D.root, reactLt H K (mayOpen K R rule), ?_⟩
    refine
      { start := Reach.refl D.root
        desc := wf_of_reacts hup
        given := ?_
        service := ?_ }
    · intro x hx e y hadd hfree
      exact valid_of_reacts hup hx hadd (Or.inl hfree)
    · intro x hx hn
      rcases hr.move total hx hn with ⟨e, y, hadd, hno, hmust⟩
      refine ⟨e, y, hadd, hno, ?_⟩
      rcases hmust with hfree | hall
      · exact Or.inl hfree
      · refine Or.inr fun o ho x' hx' e' y' hadd' hro' => ?_
        exact valid_of_reacts hup hx' hadd' (Or.inr ⟨o, hro', hall o ho⟩)
  · rintro ⟨Z, lt, hv⟩
    exact ⟨ValidReading H K R Z lt, hv.realizes⟩

/-- When the reading relation is exact (`obs x e = o`), `RobustViable` reduces to `Viable`. -/
theorem exact_viable_iff (H : Presentation D E) (K : Mandate S E) (obs : S → E → O)
    (Z : S → Prop) (lt : S → S → Prop) :
    RobustViable H K (fun x e o => obs x e = o) Z lt ↔ Viable H K obs Z lt := by
  constructor
  · intro hv
    refine
      { start := hv.start
        desc := hv.desc
        given := hv.given
        service := ?_ }
    intro x hx hn
    rcases hv.service x hx hn with ⟨e, y, hadd, hno, hsrv⟩
    refine ⟨e, y, hadd, hno, ?_⟩
    rcases hsrv with hfree | hall
    · exact Or.inl hfree
    · exact Or.inr (hall (obs x e) rfl)
  · intro hv
    refine
      { start := hv.start
        desc := hv.desc
        given := hv.given
        service := ?_ }
    intro x hx hn
    rcases hv.service x hx hn with ⟨e, y, hadd, hno, hsrv⟩
    refine ⟨e, y, hadd, hno, ?_⟩
    rcases hsrv with hfree | hcons
    · exact Or.inl hfree
    · refine Or.inr ?_
      rintro _ rfl
      exact hcons

end Intrinsic.Repair
