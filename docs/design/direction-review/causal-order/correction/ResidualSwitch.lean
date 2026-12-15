import ReleaseCriterion

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M U : Type u} {D : System S}

/-!
# Residual Switching After What Has Already Happened

Preserving the state `L.root` already reached, this module characterizes when a downstream system
`L` can be switched onward to a replacement transition relation `replace` in the coupled system
`linked`:

- `p : U` is the actual local state (not an external name or label).
- `permit : V → U → Prop` inspects only the routed-message memory `v` and the current local state
  `p`; it toggles all outgoing local transitions from `p` together and cannot choose a next state.
- Stopping states (where `¬ Productive L p`) may have all outgoing local transitions disabled, so
  `replace` is unconstrained there.
- Only non-stuttering transitions (`p ≠ q`, non-self-loops) are compared.
- The existential quantifiers in `CanResume` assert the existence of a valid switching rule, not
  automatic learning or discovery of one.
-/

/-- A local state `p` of `L` is productive if it admits at least one non-stuttering (`p ≠ q`)
outgoing transition. -/
def Productive (L : System U) (p : U) : Prop :=
  ∃ q, L.step p q ∧ p ≠ q

/-- `replace` preserves `L` onward from `L.root` if it agrees with `L.step` on all non-stuttering
transitions (`p ≠ q`) from `L`-reachable productive states; stopping states (which may be shut off
entirely) and self-loops are unconstrained. -/
def Preserves (L : System U) (replace : U → U → Prop) : Prop :=
  ∀ p, L.Reach L.root p → Productive L p → ∀ q, p ≠ q → (replace p q ↔ L.step p q)

/-- Resuming `L` onward through `replace` under duplicate replay is possible for `want` if there
exist a routed-message memory `(V, step, initial)` and a state-based enable/disable rule `permit`
(asserting rule existence, not automatic learning) such that at every reachable coupled state
`(x, v, p)`, non-stuttering local transitions (`p ≠ q`) occur iff `want x ∧ L.step p q`. -/
def CanResume (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (L : System U) (replace : U → U → Prop) (want : S → Prop) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (initial : V) (permit : V → U → Prop),
    let J := linked H gate route True ({ L with step := replace }) step initial permit
    ∀ x v p q, J.Reach J.root (x, v, p) → p ≠ q →
      (J.step (x, v, p) (x, v, q) ↔ want x ∧ L.step p q)

/-- A non-stuttering (`p ≠ q`) local move in `linked` occurs iff the downstream relation steps from
`p` to `q` and `permit` enables local moves at memory `v` and state `p`. -/
theorem linked_move {V : Type u} {H : Presentation D E} {gate : S → E → Prop}
    {route : E → Option M} {dup : Prop} {L : System U} {step : M → V → V}
    {initial : V} {permit : V → U → Prop} {x : S} {v : V} {p q : U} (hne : p ≠ q) :
    (linked H gate route dup L step initial permit).step (x, v, p) (x, v, q) ↔
      L.step p q ∧ permit v p := by
  constructor
  · intro hjs
    rcases hjs with ⟨_, _, _, _, hEq⟩ | ⟨_, _, _, _, _, hEq⟩ | ⟨_, _, hstep, hperm⟩
    · exact False.elim (hne hEq.symm)
    · exact False.elim (hne hEq.symm)
    · exact ⟨hstep, hperm⟩
  · rintro ⟨hstep, hperm⟩
    exact Or.inr (Or.inr ⟨rfl, rfl, hstep, hperm⟩)

/-- Under a productive `L.root` and a reachable upstream state satisfying `want`, residual switching
to `replace` is possible iff `want` is resolved from first-receipt histories and `replace`
preserves non-stuttering transitions from `L`-reachable productive states. Interface equality is
neither sufficient (upstream resolvability is also required) nor globally necessary (stopping
states and self-loops need not match). -/
theorem resume_criterion {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {L : System U} {replace : U → U → Prop} {want : S → Prop}
    (prod : Productive L L.root)
    (happens : ∃ x, (gated H gate).Reach D.root x ∧ want x) :
    CanResume H gate route L replace want ↔ Resolved H gate route want ∧ Preserves L replace := by
  constructor
  · rintro ⟨V, step, initial, permit, hcan⟩
    dsimp only at hcan
    let J := linked H gate route True ({ L with step := replace }) step initial permit
    let fits : S → V → Prop := fun x v => J.Reach J.root (x, v, L.root)
    have hobs : Observer H gate route step fits := by
      refine ⟨⟨initial, Reach.refl J.root⟩, ?_⟩
      intro x v hx d y hadd hgate
      exact Reach.tail hx (Or.inl ⟨d, hadd, hgate, rfl, rfl⟩)
    have hrep : Repeats H (pushAt route step) fits := by
      intro x v hx d hseen
      exact Reach.tail hx (Or.inr (Or.inl ⟨d, trivial, hseen, rfl, rfl, rfl⟩))
    constructor
    · apply (release_iff prod).mp
      apply (operable_iff H gate route True L want prod).mpr
      rcases prod with ⟨q0, hq0, hne0⟩
      refine ⟨V, step, fits, fun v => replace L.root q0 ∧ permit v L.root,
        hobs, fun _ => hrep, ?_⟩
      intro x v hx
      have hstep : want x ∧ L.step L.root q0 ↔ replace L.root q0 ∧ permit v L.root :=
        Iff.trans (hcan x v L.root q0 hx hne0).symm (linked_move hne0)
      exact hstep.symm.trans ⟨fun h => h.1, fun h => ⟨h, hq0⟩⟩
    · rcases happens with ⟨x0, hx0, hwant0⟩
      rcases hobs.at_reach hx0 with ⟨v0, hv0⟩
      have hlift : ∀ {p q : U}, J.Reach J.root (x0, v0, p) → L.step p q →
          J.Reach J.root (x0, v0, q) := by
        intro p q hr hstep
        rcases Classical.em (p = q) with rfl | hne
        · exact hr
        · exact Reach.tail hr ((hcan x0 v0 p q hr hne).mpr ⟨hwant0, hstep⟩)
      have hreach : ∀ p, L.Reach L.root p → J.Reach J.root (x0, v0, p) := by
        intro p hp
        induction hp with
        | refl => exact hv0
        | tail _ hstep ih => exact hlift ih hstep
      intro p hp hprod q hne
      have hr : J.Reach J.root (x0, v0, p) := hreach p hp
      rcases hprod with ⟨q', hstep', hne'⟩
      have hmove' : want x0 ∧ L.step p q' ↔ replace p q' ∧ permit v0 p :=
        Iff.trans (hcan x0 v0 p q' hr hne').symm (linked_move hne')
      have hperm : permit v0 p := (hmove'.mp ⟨hwant0, hstep'⟩).2
      have hmove : want x0 ∧ L.step p q ↔ replace p q ∧ permit v0 p :=
        Iff.trans (hcan x0 v0 p q hr hne).symm (linked_move hne)
      exact ⟨fun hrepq => (hmove.mpr ⟨hrepq, hperm⟩).2,
        fun hstepq => (hmove.mp ⟨hwant0, hstepq⟩).1⟩
  · rintro ⟨hres, hpres⟩
    rcases (operable_iff H gate route True L want prod).mp ((release_iff prod).mpr hres) with
      ⟨V, step, fits, ready, hobs, hrep, hready⟩
    rcases hobs.start with ⟨initial, hinit⟩
    refine ⟨V, step, initial, fun v p => ready v ∧ Productive L p, ?_⟩
    intro J
    have hstepL : ∀ {p q : U}, L.Reach L.root p → Productive L p → replace p q →
        L.Reach L.root q := by
      intro p q hp hprod hrepq
      rcases Classical.em (p = q) with rfl | hne
      · exact hp
      · exact Reach.tail hp ((hpres p hp hprod q hne).mp hrepq)
    have hinv : ∀ {z : S × V × U}, J.Reach J.root z →
        fits z.1 z.2.1 ∧ L.Reach L.root z.2.2 := by
      intro z hr
      induction hr with
      | refl => exact ⟨hinit, Reach.refl L.root⟩
      | tail _ hstep ih =>
        rcases hstep with
          ⟨d, hadd, hgate, hpush, hp⟩ |
          ⟨d, hdup, hseen, hx, hpush, hp⟩ |
          ⟨hx, hv, hrepStep, ⟨_, hprod⟩⟩
        · rw [hpush, hp]
          exact ⟨hobs.next _ _ ih.1 d _ hadd hgate, ih.2⟩
        · rw [hx, hpush, hp]
          exact ⟨hrep hdup _ _ ih.1 d hseen, ih.2⟩
        · rw [hx, hv]
          exact ⟨ih.1, hstepL ih.2 hprod hrepStep⟩
    intro x v p q hr hne
    rcases hinv hr with ⟨hfit, hp⟩
    refine Iff.trans (linked_move hne) ?_
    constructor
    · rintro ⟨hrepq, hrdy, hprod⟩
      exact ⟨(hready x v hfit).mp hrdy, (hpres p hp hprod q hne).mp hrepq⟩
    · rintro ⟨hwant, hstepq⟩
      have hprod : Productive L p := ⟨q, hstepq, hne⟩
      exact ⟨(hpres p hp hprod q hne).mpr hstepq, (hready x v hfit).mpr hwant, hprod⟩

end Intrinsic.Repair.Receipt
