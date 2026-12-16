import ServiceWindow

/-!
# ServiceNecessity: Coverage Necessity for Robust Aftercare Rules

Derives `Coverage` as a necessary condition for any robust rule governing `aftercare`:
- `Robust.coverage` handles any selection predicate `pick` bracketed by `mayOpen` at offered
  `act` events before `repair`.
- `Robust.coverage_all` specializes `Robust.coverage` to `pick = fun _ _ => True` when `good`
  is unique at each state, using `aftercare_at_offer`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E O : Type u} {D : System S}
variable {H : Presentation D E} {act repair : E → Prop} {good fixed pick : S → E → Prop}
  {R : S → E → O → Prop} {rule : O → Prop}

/-- Any robust rule for `aftercare` whose `mayOpen` envelope brackets `pick` at offered `act`
events before `repair` is a valid reading rule for `assignments`. -/
theorem Robust.valid_assignments
    (run : Robust H (aftercare H act repair good fixed) R rule)
    (total : ∀ x e, ∃ o, R x e o) (ex : Exclusive H act) (once : Exclusive H repair)
    (up : ∀ z c, Unspent H repair z → Offer H act z c → good z c → pick z c →
      mayOpen (aftercare H act repair good fixed) R rule z c)
    (down : ∀ z c, Unspent H repair z → Offer H act z c →
      mayOpen (aftercare H act repair good fixed) R rule z c → pick z c) :
    (assignments H act repair good fixed pick R).valid rule := by
  let K := aftercare H act repair good fixed
  have hup : Reacts H K (mayOpen K R rule) := run.upper total
  have hfree : ∀ y d, ¬(act d ∨ repair d) → mayOpen K R rule y d := fun _ _ h => Or.inl h
  have hreach : ∀ {y}, Prior H act repair good pick y →
      (gated H (mayOpen K R rule)).Reach D.root y :=
    fun pr => Prior.reachable pr ex hfree up
  constructor
  · intro o ho y f hpy _ hav hRyfo
    have hmay : mayOpen K R rule y f := Or.inr ⟨o, hRyfo, ho⟩
    have hyreach : (gated H (mayOpen K R rule)).Reach D.root y := hreach hpy
    rcases hav with ⟨v, hadd_f⟩
    have hallow := hup.safe y hyreach f v hadd_f hmay
    constructor
    · intro hact
      exact ⟨hallow.1 hact, down y f hpy.1 ⟨hact, ⟨v, hadd_f⟩⟩ hmay⟩
    · intro hrep
      have hns : ¬Settled H act good fixed y := hallow.2 hrep
      refine ⟨hns, fun t hadd_t z htz => ?_⟩
      rcases has_commitment hns with ⟨c, hc, hyc⟩
      have htc : H.seen t c := (hadd_t.seen c).mpr (Or.inl hyc)
      have htreach : (gated H (mayOpen K R rule)).Reach D.root t :=
        Reach.tail hyreach ⟨f, hadd_t, hmay⟩
      have hzreach : (gated H (mayOpen K R rule)).Reach D.root z :=
        after_reachable ex once hfree ⟨c, hc, htc⟩ ⟨f, hrep, hadd_t.2.2⟩ htreach htz
      exact Classical.byContradiction fun hnz => by
        rcases hup.move hzreach (Or.inr hnz) with ⟨_, u, hadd_e, hnoe, _⟩
        have hzc : H.seen z c := (H.reach_iff t z).mp htz c htc
        have hzf : H.seen z f := (H.reach_iff t z).mp htz f hadd_t.2.2
        exact hnoe (no_more_choices ex once ⟨c, hc, hzc⟩ ⟨f, hrep, hzf⟩ ⟨u, hadd_e⟩)
  · rintro x ⟨hpx, hnx⟩
    rcases run.move total (hreach hpx) hnx with ⟨d, w, hadd, hno, hmust⟩
    have hd : act d ∨ repair d := Classical.byContradiction hno
    have hall : ∀ o, R x d o → rule o := hmust.resolve_left hno
    exact ⟨d, ⟨hpx, hd, w, hadd⟩, hall⟩

/-- Any robust rule for `aftercare` whose `mayOpen` envelope brackets `pick` at offered `act`
events before `repair` induces `Coverage` for `pick`. -/
theorem Robust.coverage
    (run : Robust H (aftercare H act repair good fixed) R rule)
    (total : ∀ x e, ∃ o, R x e o) (ex : Exclusive H act) (once : Exclusive H repair)
    (up : ∀ z c, Unspent H repair z → Offer H act z c → good z c → pick z c →
      mayOpen (aftercare H act repair good fixed) R rule z c)
    (down : ∀ z c, Unspent H repair z → Offer H act z c →
      mayOpen (aftercare H act repair good fixed) R rule z c → pick z c) :
    Coverage H act repair good fixed pick R := by
  have hv := run.valid_assignments total ex once up down
  intro x hpx hnx
  rcases hv.2 x ⟨hpx, hnx⟩ with ⟨d, ⟨_, hd, hav⟩, hall⟩
  exact ⟨d, hd, hav, fun o hRxdo => hv.1 o (hall o hRxdo)⟩

/-- When `good` is unique at each state, any robust rule for `aftercare` induces `Coverage`
for all `good` choices (`pick = fun _ _ => True`). -/
theorem Robust.coverage_all
    (run : Robust H (aftercare H act repair good fixed) R rule)
    (total : ∀ x e, ∃ o, R x e o) (ex : Exclusive H act) (once : Exclusive H repair)
    (unique : ∀ z d e, good z d → good z e → d = e) :
    Coverage H act repair good fixed (fun _ _ => True) R :=
  run.coverage total ex once
    (fun _ _ hnr ho hg _ =>
      (aftercare_at_offer (run.upper total) (fun _ _ h => Or.inl h) ex unique ho hnr).mpr hg)
    (fun _ _ _ _ _ => trivial)

end Intrinsic.Repair
