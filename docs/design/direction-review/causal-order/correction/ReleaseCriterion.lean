import CoupledAction
import VisibleChange
import AlignReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M U : Type u} {D : System S}

/-- Under duplicate replay and a productive downstream root, operability of `L` for `want` is
equivalent to global resolvability of `want` from first-receipt lists. -/
theorem release_iff {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {L : System U} {want : S → Prop}
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q) :
    Operable H gate route True L want ↔ Resolved H gate route want := by
  rw [operable_iff H gate route True L want prod]
  constructor
  · rintro ⟨V, step, fits, ready, hobs, hrep, hready⟩ x y ls hx hy
    rcases Firsts.align hx hy hobs (hrep trivial) with ⟨v, hvx, hvy⟩
    exact (hready x v hvx).symm.trans (hready y v hvy)
  · intro hres
    rcases learned H gate route with ⟨hobs, hrep⟩
    refine ⟨List M, learn, Firsts H gate route, fun ls => ∃ y, Firsts H gate route y ls ∧ want y,
      hobs, fun _ => hrep, ?_⟩
    intro x ls hx
    constructor
    · rintro ⟨y, hy, hwy⟩
      exact (hres x y ls hx hy).mpr hwy
    · intro hwx
      exact ⟨x, hx, hwx⟩

/-- Under duplicate replay and a productive downstream root, operability is equivalent to stepwise
visibility of `want` along first-receipt histories. -/
theorem local_release_iff {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {L : System U} {want : S → Prop}
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q) :
    Operable H gate route True L want ↔ Visible H gate route want :=
  (release_iff prod).trans visible_iff.symm

/-- If `want` is operable under duplicate replay, any reachable gated step that flips `want` must
emit a fresh message not routed by any event already seen at `x`. -/
theorem Operable.fresh {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {L : System U} {want : S → Prop}
    (hop : Operable H gate route True L want)
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q)
    {x : S} {d : E} {y : S}
    (hx : (gated H gate).Reach D.root x) (a : AddsOne H d x y) (hg : gate x d)
    (diff : ¬ (want x ↔ want y)) :
    ∃ m, route d = some m ∧ ∀ e, H.seen x e → route e ≠ some m :=
  ((release_iff prod).mp hop).change hx a hg diff

/-- A dedicated marker message `m` uniquely routed from event `k` makes `H.seen · k` operable
under duplicate replay. -/
theorem release_marker {H : Presentation D E} {gate : S → E → Prop} {route : E → Option M}
    {L : System U} {k : E} {m : M}
    (prod : ∃ q, L.step L.root q ∧ L.root ≠ q)
    (single : ∀ e, route e = some m ↔ e = k) :
    Operable H gate route True L (fun x => H.seen x k) := by
  refine (release_iff prod).mpr ?_
  intro x y ls hx hy
  have hmem : ∀ z, Firsts H gate route z ls → (m ∈ ls ↔ H.seen z k) := by
    intro z hz
    rw [hz.mem m]
    constructor
    · rintro ⟨e, he, hre⟩
      rw [(single e).mp hre] at he
      exact he
    · intro hk
      exact ⟨k, hk, (single k).mpr rfl⟩
  exact (hmem x hx).symm.trans (hmem y hy)

end Intrinsic.Repair.Receipt
