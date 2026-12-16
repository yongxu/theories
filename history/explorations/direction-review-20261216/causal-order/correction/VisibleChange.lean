import FirstReceipts

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S}

/-- Global resolvability of a (not necessarily monotone) predicate `want` from first-receipt lists. -/
def Resolved (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (want : S → Prop) : Prop :=
  ∀ x y ls, Firsts H gate route x ls → Firsts H gate route y ls → (want x ↔ want y)

/-- Stepwise visibility: old/silent events preserve `want`, and the same fresh message after the
same first-receipt history induces the same change in `want`. -/
structure Visible (H : Presentation D E) (gate : S → E → Prop) (route : E → Option M)
    (want : S → Prop) : Prop where
  silent : ∀ x ls d y, Firsts H gate route x ls → AddsOne H d x y → gate x d →
    Old ls (route d) → (want x ↔ want y)
  fresh : ∀ x x' ls d e y y' m, Firsts H gate route x ls → Firsts H gate route x' ls →
    (want x ↔ want x') → AddsOne H d x y → gate x d → route d = some m →
    AddsOne H e x' y' → gate x' e → route e = some m → m ∉ ls → (want y ↔ want y')

private theorem decompose {H : Presentation D E} {gate : S → E → Prop}
    {route : E → Option M} {want : S → Prop}
    (hsilent : ∀ x ls d y, Firsts H gate route x ls → AddsOne H d x y → gate x d →
      Old ls (route d) → (want x ↔ want y))
    {x : S} {ls : List M} (h : Firsts H gate route x ls) :
    (ls = [] → (want x ↔ want D.root)) ∧
    ∀ m ts, ls = m :: ts →
      ∃ p d y, Firsts H gate route p ts ∧ AddsOne H d p y ∧ gate p d ∧
        route d = some m ∧ m ∉ ts ∧ (want x ↔ want y) := by
  induction h with
  | start =>
    constructor
    · intro _
      exact Iff.rfl
    · intro _ _ hEq
      cases hEq
  | quiet hprev hadd hgate hold ih =>
    have hxy := hsilent _ _ _ _ hprev hadd hgate hold
    constructor
    · intro hnil
      exact hxy.symm.trans (ih.1 hnil)
    · intro m ts hcons
      rcases ih.2 m ts hcons with ⟨p, d', y', hp, ha, hg, hr, hnot, hiff⟩
      exact ⟨p, d', y', hp, ha, hg, hr, hnot, hxy.symm.trans hiff⟩
  | fresh hprev hadd hgate hrd hnot _ =>
    constructor
    · intro hnil
      cases hnil
    · intro _ _ hcons
      cases hcons
      exact ⟨_, _, _, hprev, hadd, hgate, hrd, hnot, Iff.rfl⟩

/-- Global resolvability from first receipts is equivalent to stepwise visibility. -/
theorem visible_iff {H : Presentation D E} {gate : S → E → Prop}
    {route : E → Option M} {want : S → Prop} :
    Visible H gate route want ↔ Resolved H gate route want := by
  constructor
  · intro hv x y ls hx hy
    induction ls generalizing x y with
    | nil =>
      have hxr := (decompose hv.silent hx).1 rfl
      have hyr := (decompose hv.silent hy).1 rfl
      exact hxr.trans hyr.symm
    | cons m ts ih =>
      rcases (decompose hv.silent hx).2 m ts rfl with
        ⟨px, dx, yx, hpx, hax, hgx, hrx, hnot, hiffx⟩
      rcases (decompose hv.silent hy).2 m ts rfl with
        ⟨py, dy, yy, hpy, hay, hgy, hry, _, hiffy⟩
      have hp : want px ↔ want py := ih px py hpx hpy
      have hyy : want yx ↔ want yy :=
        hv.fresh px py ts dx dy yx yy m hpx hpy hp hax hgx hrx hay hgy hry hnot
      exact hiffx.trans (hyy.trans hiffy.symm)
  · intro hr
    refine ⟨?_, ?_⟩
    · intro x ls d y hx hadd hgate hold
      exact hr x y ls hx (Firsts.quiet hx hadd hgate hold)
    · intro x x' ls d e y y' m hx hx' _ haddx hgx hrx haddy hgy hry hnot
      exact hr y y' (m :: ls)
        (Firsts.fresh hx haddx hgx hrx hnot)
        (Firsts.fresh hx' haddy hgy hry hnot)

/-- Under a resolved predicate, any reachable gated step that flips `want` emits a fresh message
not routed by any event already seen at `x`. -/
theorem Resolved.change {H : Presentation D E} {gate : S → E → Prop}
    {route : E → Option M} {want : S → Prop}
    (r : Resolved H gate route want) {x : S} {d : E} {y : S}
    (hx : (gated H gate).Reach D.root x) (a : AddsOne H d x y) (hg : gate x d)
    (diff : ¬ (want x ↔ want y)) :
    ∃ m, route d = some m ∧ ∀ e, H.seen x e → route e ≠ some m := by
  rcases (learned H gate route).1.at_reach hx with ⟨ls, hls⟩
  have hsilent := (visible_iff.mpr r).silent x ls d y hls a hg
  cases hrd : route d with
  | none =>
    exfalso
    apply diff
    apply hsilent
    intro _ hm
    rw [hrd] at hm
    cases hm
  | some m =>
    refine ⟨m, rfl, ?_⟩
    intro e he hre
    apply diff
    apply hsilent
    intro _ hm'
    rw [hrd] at hm'
    cases hm'
    exact (hls.mem m).mpr ⟨e, he, hre⟩

end Intrinsic.Repair.Receipt
