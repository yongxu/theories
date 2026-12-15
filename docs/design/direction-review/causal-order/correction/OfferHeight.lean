import HeightBudget
import FinitePolicy
import ExclusiveChoice

/-!
# OfferHeight: Tight Height Bounds for Single-Shot Exclusive Choice

For a presentation `H : Presentation D E` with mutually exclusive actions `act : E → Prop`
(`Exclusive H act`), consider the unbounded family of height-capped menus `ceilingMenu H act n`:
every non-`act` event is freely admitted, while `act` events are admitted up to causal height `n`.
The single-shot task `takeOne H act` requires taking any available `act` event whenever one is
offered, without fixing a pre-installed gate in advance.

- `count_offers`: routing every event to a single constant message `m` and counting receipts
  (even under arbitrary duplicate replays) suffices to serve `takeOne H act`.
- `finite_offers_iff`: over any route, a finite-state live serving controller exists iff
  `CoveredOffers H act` holds — every state offering an `act` event offers at least one of causal
  height at most some uniform bound `n` (without requiring all `act` events to be uniformly
  bounded).
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {act : E → Prop}

/-- Height-capped choice menu: all non-`act` events are freely admitted, and `act` events are
admitted up to causal height `n`. -/
def ceilingMenu (H : Presentation D E) (act : E → Prop) (n : Nat) (e : E) : Prop :=
  ¬act e ∨ height H e ≤ n

/-- Every state offering an `act` event offers at least one `act` event of causal height at most
some uniform bound `n` (without requiring all `act` events to be uniformly bounded). -/
def CoveredOffers (H : Presentation D E) (act : E → Prop) : Prop :=
  ∃ n, ∀ x, (∃ d, Offer H act x d) → ∃ d, Offer H act x d ∧ height H d ≤ n

/-- Single-shot mutually exclusive choice task: whenever any `act` event is offered, admit at least
one offered `act` event. -/
abbrev takeOne (H : Presentation D E) (act : E → Prop) := choiceTask H act (fun _ _ => True)

/-- Counting receipts of a single constant message `m` serves `takeOne H act` under the unbounded
`ceilingMenu H act` family, even under arbitrary duplicate replays. -/
theorem count_offers (ex : Exclusive H act) (m : M) :
    Serves H (takeOne H act) (fixedMenus (ceilingMenu H act)) (fun _ => some m)
      (fun (_ : M) (v : ULift.{u} Nat) => ⟨v.down + 1⟩) ⟨0⟩ (fun v => v.down) := by
  rcases executes_iff.mp (counting H m) with ⟨fits, h0, ho, hrep, hmatch⟩
  have hok : Executes H permitAll (fixedMenus (ceilingMenu H act)) (fun _ => some m)
      (fun (_ : M) (v : ULift.{u} Nat) => ⟨v.down + 1⟩) ⟨0⟩ (fun v => v.down) := by
    refine executes_iff.mpr ⟨fits, h0, ho, hrep, ?_⟩
    intro x v hv d hav
    exact ⟨fun _ => trivial, fun _ => Or.inr ((hmatch x v hv d hav).mpr trivial)⟩
  have hreact : Reacts H (takeOne H act) permitAll := by
    refine (choice_iff ex (fun _ _ _ => trivial)).mpr ⟨?_, ?_⟩
    · intro _ _ _ _
      trivial
    · rintro x ⟨d, hdo, _⟩
      exact ⟨d, hdo, trivial⟩
  exact hok.serves hreact (fun _ _ _ => trivial)

/-- Over any route, a finite-state live controller serves `takeOne H act` under
`fixedMenus (ceilingMenu H act)` iff `CoveredOffers H act` holds. -/
theorem finite_offers_iff (ex : Exclusive H act) (route : E → Option M) :
    FiniteService H (takeOne H act) (fixedMenus (ceilingMenu H act)) route ↔
      CoveredOffers H act := by
  constructor
  · rintro ⟨W, step, init, pick, fin, ok⟩
    rcases bounded_witness fin (fun v n => pick v ≤ n)
      (fun _ _ _ hij h => Nat.le_trans h hij)
      (fun v _ => ⟨pick v, Nat.le_refl (pick v)⟩) with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rintro x ⟨d₀, ho₀⟩
    have hreach : (gated H (fun _ d => ¬act d)).Reach D.root x :=
      Offer.reachable ex ho₀ (fun _ _ h => h)
    have hdrv : ∃ v, (driven H (fixedMenus (ceilingMenu H act)) route step init pick).Reach
        (D.root, init) (x, v) := by
      clear ho₀
      induction hreach with
      | refl =>
        exact ⟨init, Reach.refl (D.root, init)⟩
      | tail _ hstep ih =>
        rcases ih with ⟨v, hv⟩
        rcases hstep with ⟨e, hadd, hfree⟩
        have hsup := ok.free (_, v) hv e ⟨_, hadd⟩ hfree
        exact ⟨pushAt route step e v, Reach.tail hv (Or.inl ⟨e, hadd, hsup, rfl⟩)⟩
    rcases hdrv with ⟨v, hv⟩
    cases ok.progress (x, v) hv with
    | hit hnot =>
      exact False.elim (hnot ⟨d₀, ho₀, trivial⟩)
    | more hstep _ =>
      rcases hstep with ⟨w, d, hadd, hsup, hno, _⟩
      have hd : act d := Classical.byContradiction hno
      rcases hsup with hna | hle
      · exact False.elim (hna hd)
      · exact ⟨d, ⟨hd, w.1, hadd⟩, Nat.le_trans hle (hN v trivial)⟩
  · rintro ⟨b, hb⟩
    let gate : S → E → Prop := fun _ d => ceilingMenu H act b d
    have hok : Executes H gate (fixedMenus (ceilingMenu H act)) route
        (fun (_ : M) (_ : PUnit.{u + 1}) => PUnit.unit) PUnit.unit (fun _ => b) :=
      fun _ _ _ _ => Iff.rfl
    have hreact : Reacts H (takeOne H act) gate := by
      refine (choice_iff ex (fun _ _ hna => Or.inl hna)).mpr ⟨?_, ?_⟩
      · intro _ _ _ _
        trivial
      · rintro x ⟨d, ho, _⟩
        rcases hb x ⟨d, ho⟩ with ⟨e, hoe, hle⟩
        exact ⟨e, hoe, Or.inr hle⟩
    refine ⟨PUnit.{u + 1}, fun _ _ => PUnit.unit, PUnit.unit, fun _ => b, ?_,
      hok.serves hreact (fun _ _ hna => Or.inl hna)⟩
    refine ⟨[PUnit.unit], ?_⟩
    intro v _
    cases v
    exact List.Mem.head []

end Intrinsic.Repair.Receipt
