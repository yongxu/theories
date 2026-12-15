import TreeHeight
import OfferHeight

/-!
# UnboundedOffers: Structural Counterexample for Unbounded Menus on the Settlement Tree

On the same reconstructed settlement tree presentation `H := Settlement.laws.presentation`
(without introducing any new physical model), we change only the mandate and the admissible
menu family:
- `finalAction` selects terminal settlement events (`Site.closed n k`), which are mutually
  exclusive (`final_exclusive`).
- Unlike the original binary repair task, all non-terminal work steps are now freely optional
  under `takeOne H finalAction`, and `ceilingMenu H finalAction` statically wires unboundedly
  many height-capped menus across the event domain over a single-symbol alphabet (`Unit`).
- `no_uniform_offer` shows that no uniform height bound covers all states offering `finalAction`.
- `infinite_menu_gap` combines `count_offers` and `finite_offers_iff` to show that
  `takeOne H finalAction` is servable by an unbounded-state counter yet admits no finite-state
  live controller, confirming that the finite-menu condition cannot be dropped.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt.Settlement

open Intrinsic.System
open Site

/-- Terminal settlement events located at `Site.closed n k`. -/
def finalAction (e : Settlement.Event) : Prop :=
  ∃ n k, e.val = Site.closed n k

private theorem no_step {n k : Nat} {y : Site} (h : Move (Site.closed n k) y) : False := by
  cases h

private theorem reach_closed {n k : Nat} {x : Site}
    (h : process.Reach (Site.closed n k) x) : x = Site.closed n k := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact False.elim (no_step hstep)

/-- At most one terminal settlement event can occur in any reachable history of `H`. -/
theorem final_exclusive : Exclusive H finalAction := by
  intro x e f he hf hxe hxf
  rcases he with ⟨n₁, k₁, hev⟩
  rcases hf with ⟨n₂, k₂, hfv⟩
  have hxe' : process.Reach e.val x := hxe
  have hxf' : process.Reach f.val x := hxf
  rw [hev] at hxe'
  rw [hfv] at hxf'
  have hx₁ : x = Site.closed n₁ k₁ := reach_closed hxe'
  have hx₂ : x = Site.closed n₂ k₂ := reach_closed hxf'
  exact Subtype.ext (hev.trans (hx₁.symm.trans (hx₂.trans hfv.symm)))

/-- No uniform causal-height bound covers all states offering a `finalAction` event. -/
theorem no_uniform_offer : ¬CoveredOffers H finalAction := by
  rintro ⟨N, hN⟩
  rcases available (Move.close 0 N) with ⟨d₀, hd₀⟩
  rcases hN (Site.active 0 N) ⟨d₀, ⟨0, N, dest hd₀⟩, Site.closed 0 N, hd₀⟩ with
    ⟨d, ⟨_, y, hadd⟩, hle⟩
  have hh : height H d = rank (Site.active 0 N) := intrinsic_height hadd
  change height H d = 0 + N + 2 at hh
  omega

/-- Over the single-symbol constant route `fun _ => some ()`, `takeOne H finalAction` is servable
under the unbounded `ceilingMenu H finalAction` family, but admits no finite-state live service. -/
theorem infinite_menu_gap :
    CanServe H (takeOne H finalAction) (ceilingMenu H finalAction) (fun _ => some ()) ∧
      ¬FiniteService H (takeOne H finalAction) (fixedMenus (ceilingMenu H finalAction)) (fun _ => some ()) := by
  refine ⟨⟨_, _, _, _, count_offers final_exclusive ()⟩, ?_⟩
  intro hfin
  exact no_uniform_offer ((finite_offers_iff final_exclusive (fun _ => some ())).mp hfin)

end Intrinsic.Repair.Receipt.Settlement
