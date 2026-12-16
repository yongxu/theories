import ReactiveControl

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}

/-- A realization `p` selecting one admissible reading `p x e` from `R x e` at every `(x, e)`. -/
def Samples (R : S → E → O → Prop) (p : S → E → O) : Prop :=
  ∀ x e, R x e (p x e)

/-- Admission gate induced by a fixed rule `rule` under a particular reading realization `p`. -/
def decideOn (K : Mandate S E) (rule : O → Prop) (p : S → E → O) (x : S) (e : E) : Prop :=
  K.free e ∨ rule (p x e)

/-- A single rule `rule` is robust under uncertain readings `R` iff it yields a reactive controller
under every pointwise realization `p` of `R` (not merely choosing a favorable reading per case). -/
def Robust (H : Presentation D E) (K : Mandate S E) (R : S → E → O → Prop) (rule : O → Prop) : Prop :=
  ∀ p, Samples R p → Reacts H K (decideOn K rule p)

/-- Upper-envelope gate: admits `(x, e)` if `e` is free or some admissible reading at `(x, e)` is accepted. -/
def mayOpen (K : Mandate S E) (R : S → E → O → Prop) (rule : O → Prop) (x : S) (e : E) : Prop :=
  K.free e ∨ ∃ o, R x e o ∧ rule o

/-- Lower-envelope gate: admits `(x, e)` if `e` is free or every admissible reading at `(x, e)` is accepted. -/
def mustOpen (K : Mandate S E) (R : S → E → O → Prop) (rule : O → Prop) (x : S) (e : E) : Prop :=
  K.free e ∨ ∀ o, R x e o → rule o

variable {H : Presentation D E} {K : Mandate S E} {R : S → E → O → Prop}

private theorem exists_may_read (rule : O → Prop) (total : ∀ x e, ∃ o, R x e o) (x : S) (e : E) :
    ∃ o, R x e o ∧ (rule o ↔ ∃ o', R x e o' ∧ rule o') := by
  by_cases h : ∃ o, R x e o ∧ rule o
  · rcases h with ⟨o, hR, hrule⟩
    exact ⟨o, hR, ⟨fun _ => ⟨o, hR, hrule⟩, fun _ => hrule⟩⟩
  · rcases total x e with ⟨o, hR⟩
    exact ⟨o, hR, ⟨fun hrule => False.elim (h ⟨o, hR, hrule⟩), fun hex => False.elim (h hex)⟩⟩

private theorem exists_must_read (rule : O → Prop) (total : ∀ x e, ∃ o, R x e o) (x : S) (e : E) :
    ∃ o, R x e o ∧ (rule o ↔ ∀ o', R x e o' → rule o') := by
  by_cases h : ∀ o, R x e o → rule o
  · rcases total x e with ⟨o, hR⟩
    exact ⟨o, hR, ⟨fun _ => h, fun _ => h o hR⟩⟩
  · have hex : ∃ o, R x e o ∧ ¬rule o :=
      Classical.byContradiction fun hno =>
        h fun o hR => Classical.byContradiction fun hnr => hno ⟨o, hR, hnr⟩
    rcases hex with ⟨o, hR, hnr⟩
    exact ⟨o, hR, ⟨fun hrule => False.elim (hnr hrule), fun hall => False.elim (hnr (hall o hR))⟩⟩

private theorem reach_transfer {b₁ b₂ : S → E → Prop} {x : S}
    (hagree : ∀ y e, y ≠ x → b₁ y e → b₂ y e) :
    ∀ {y : S}, (gated H b₁).Reach D.root y → D.Reach y x →
      (gated H b₂).Reach D.root y := by
  intro y hreach
  induction hreach with
  | refl =>
    intro _
    exact Reach.refl D.root
  | @tail u v _ hstep ih =>
    intro hvx
    rcases hstep with ⟨e, hadd, hb₁⟩
    have hux : D.Reach u x := (Reach.ofStep hadd.1).trans hvx
    have hne : u ≠ x := by
      intro heq
      subst heq
      exact H.laws.no_return hadd.1 hvx
    exact Reach.tail (ih hux) ⟨e, hadd, hagree u e hne hb₁⟩

variable {rule : O → Prop}

/-- Under independent pointwise choice of readings, a robust rule remains reactive even under
its most permissive envelope `mayOpen`. -/
theorem Robust.upper (h : Robust H K R rule) (total : ∀ x e, ∃ o, R x e o) :
    Reacts H K (mayOpen K R rule) := by
  let p : S → E → O := fun x e => Classical.choose (exists_may_read rule total x e)
  have hp : Samples R p := fun x e => (Classical.choose_spec (exists_may_read rule total x e)).1
  have heq : decideOn K rule p = mayOpen K R rule := by
    funext x e
    apply propext
    have hspec := (Classical.choose_spec (exists_may_read rule total x e)).2
    constructor
    · rintro (hfree | hrule)
      · exact Or.inl hfree
      · exact Or.inr (hspec.mp hrule)
    · rintro (hfree | hex)
      · exact Or.inl hfree
      · exact Or.inr (hspec.mpr hex)
  exact heq ▸ h p hp

/-- At any state `x` reachable under the permissive envelope `mayOpen` that still needs service,
a robust rule must admit an active step unconditionally across all readings (`mustOpen`).

Scope note: this argument relies on independent per-`(x, e)` choice of readings and acyclicity
(`H.laws.no_return`); it does not require exclusivity, and makes no claim for correlated
fixed-total-delay readings or wait-capable controllers. -/
theorem Robust.move (h : Robust H K R rule) (total : ∀ x e, ∃ o, R x e o) {x : S}
    (hx : (gated H (mayOpen K R rule)).Reach D.root x) (hn : K.need x) :
    ∃ e y, AddsOne H e x y ∧ ¬K.optional e ∧ mustOpen K R rule x e := by
  have hchoice : ∀ y e, ∃ o, R y e o ∧
      (y = x → (rule o ↔ ∀ o', R y e o' → rule o')) ∧
      (y ≠ x → (rule o ↔ ∃ o', R y e o' ∧ rule o')) := by
    intro y e
    by_cases hyx : y = x
    · rcases exists_must_read rule total y e with ⟨o, hR, hiff⟩
      exact ⟨o, hR, fun _ => hiff, fun hne => False.elim (hne hyx)⟩
    · rcases exists_may_read rule total y e with ⟨o, hR, hiff⟩
      exact ⟨o, hR, fun heq => False.elim (hyx heq), fun _ => hiff⟩
  let p : S → E → O := fun y e => Classical.choose (hchoice y e)
  have hp : Samples R p := fun y e => (Classical.choose_spec (hchoice y e)).1
  have hmay_ne : ∀ y e, y ≠ x → mayOpen K R rule y e → decideOn K rule p y e := by
    intro y e hne hmay
    rcases hmay with hfree | hex
    · exact Or.inl hfree
    · exact Or.inr (((Classical.choose_spec (hchoice y e)).2.2 hne).mpr hex)
  have hxp : (gated H (decideOn K rule p)).Reach D.root x :=
    reach_transfer hmay_ne hx (Reach.refl x)
  rcases (h p hp).move hxp hn with ⟨e, y, hadd, hno, hdec⟩
  refine ⟨e, y, hadd, hno, ?_⟩
  rcases hdec with hfree | hrule
  · exact Or.inl hfree
  · exact Or.inr (((Classical.choose_spec (hchoice x e)).2.1 rfl).mp hrule)

/-- From any state `x` reachable under the permissive envelope `mayOpen`, a robust rule
guarantees finite-step inevitability to `¬K.need` even when restricted to unconditionally
admitted (`mustOpen`) active steps.

Scope note: inherits the pointwise independent reading and acyclicity assumptions of
`Robust.upper` and `Robust.move`, and uses `active` progress semantics (no further optional
arrivals). -/
theorem Robust.sure (h : Robust H K R rule) (total : ∀ x e, ∃ o, R x e o) {x : S}
    (hx : (gated H (mayOpen K R rule)).Reach D.root x) :
    Sure (active H K (mustOpen K R rule)) (fun z => ¬ K.need z) x := by
  have hs : Sure (active H K (mayOpen K R rule)) (fun z => ¬ K.need z) x :=
    (h.upper total).progress x hx
  revert hx
  induction hs with
  | hit hnot =>
    intro _
    exact Sure.hit hnot
  | @more s _ _ ih =>
    intro hsreach
    by_cases hn : K.need s
    · rcases h.move total hsreach hn with ⟨e, y, hadd, hno, hmust⟩
      refine Sure.more ⟨y, e, hadd, hmust, hno⟩ fun t ht => ?_
      rcases ht with ⟨e', hadd', hmust', hno'⟩
      have hmay' : mayOpen K R rule s e' := by
        rcases hmust' with hfree | hall
        · exact Or.inl hfree
        · rcases total s e' with ⟨o, hR⟩
          exact Or.inr ⟨o, hR, hall o hR⟩
      exact ih t ⟨e', hadd', hmay', hno'⟩ (Reach.tail hsreach ⟨e', hadd', hmay'⟩)
    · exact Sure.hit hn

end Intrinsic.Repair
