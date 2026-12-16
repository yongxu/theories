import Opportunity
import WithdrawAndRestore
import FirstResponse

/-!
# OpportunityTurn: Withdrawal and Restoration Cannot Be One Convex Opportunity

Along a `Turn`, pending permission for `a` is granted at `x`, withdrawn after `q` at `y`, and
restored after `s` at `z`, while `a` remains physically available at `x`, `y`, and `z`.
- `Turn.not_one` rules out explaining `gate h a` by any single order-convex post-`a` predicate `P`
  (in particular any `Span D L U` via `span_convex`, or `Available H k` for a single event `k`
  via `available_convex`).
- `Turn.substitute` shows that if `gate h a` is explained by the availability after `a` of some
  event in a class `K`, then withdrawal and restoration force a genuine substitution `k ≠ f`:
  an initial `K`-event `k` available after `a` at `x` is lost after `q` at `y` (either consumed as
  `k = q` or permanently excluded from all futures of `Y`), and a distinct `K`-event `f` is newly
  unlocked by `s` as an immediate causal successor (`(immediate H).input s f`).

Both theorems evaluate the post-`a` states only at hypothetical physical `a`-successors of
reachable pre-choice states, without assuming that `a` is permitted at `y`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System

universe u

variable {S E : Type u} {D : System S} {H : Presentation D E}
  {gate : S → E → Prop} {a b q s : E} {x y v z : S}

private theorem Turn.after_a (turn : Turn H gate a b q s x y v z) :
    (gated H gate).Reach D.root y ∧ (gated H gate).Reach D.root z ∧
    ∃ X Y Z, AddsOne H a x X ∧ AddsOne H a y Y ∧ AddsOne H a z Z ∧
      AddsOne H q X Y ∧ AddsOne H s Y Z := by
  have hy : (gated H gate).Reach D.root y :=
    Reach.tail turn.initial ⟨q, turn.forward.first, turn.path.1⟩
  have hz : (gated H gate).Reach D.root z :=
    Reach.tail hy ⟨s, turn.forward.second, turn.path.2.1⟩
  rcases turn.forward.start.1 with ⟨X, hX⟩
  rcases turn.forward.middle.1 with ⟨Y, hY⟩
  rcases turn.forward.finish.1 with ⟨Z, hZ⟩
  have hX' : AddsOne H a x X := hX
  have hY' : AddsOne H a y Y := hY
  have hZ' : AddsOne H a z Z := hZ
  exact ⟨hy, hz, X, Y, Z, hX', hY', hZ',
    replay_step hX' hY' turn.forward.first,
    replay_step hY' hZ' turn.forward.second⟩

/-- Along a `Turn`, permission for `a` cannot agree on reachable states with any single
order-convex post-`a` predicate `P` (applying in particular to `span_convex` and
`available_convex`). Only hypothetical physical `a`-successors are used; `gate y a` is not
assumed. -/
theorem Turn.not_one (turn : Turn H gate a b q s x y v z)
    (P : S → Prop) (hconv : ConvexOn D (fun _ => True) P) :
    ¬ (∀ h j, (gated H gate).Reach D.root h → AddsOne H a h j → (gate h a ↔ P j)) := by
  intro hP
  rcases turn.after_a with ⟨hy, hz, X, Y, Z, hX, hY, hZ, hXY, hYZ⟩
  have hPX : P X := (hP x X turn.initial hX).mp turn.original.1
  have hPZ : P Z := (hP z Z hz hZ).mp turn.restored.1
  have hPY : P Y := hconv True.intro True.intro True.intro
    (Reach.ofStep hXY.1) (Reach.ofStep hYZ.1) hPX hPZ
  exact turn.changed.1 ((hP y Y hy hY).mpr hPY)

/-- If permission for `a` on reachable states coincides with some `K`-event being available at the
hypothetical physical `a`-successor (without assuming `a` is permitted at `y`), then a `Turn`
forces a substitution `k ≠ f` in `K`: `k` is available after `a` at `x` and lost after `q`
(either `k = q` or permanently unreachable from `Y`), while `f` is unavailable at `Y` and newly
unlocked at `Z` as an immediate causal successor of `s`. -/
theorem Turn.substitute (turn : Turn H gate a b q s x y v z)
    (K : E → Prop)
    (explains : ∀ h j, (gated H gate).Reach D.root h → AddsOne H a h j →
      (gate h a ↔ ∃ k, K k ∧ Available H k j)) :
    ∃ X Y Z k f, AddsOne H a x X ∧ AddsOne H a y Y ∧ AddsOne H a z Z ∧
      AddsOne H q X Y ∧ AddsOne H s Y Z ∧
      K k ∧ K f ∧ k ≠ f ∧ Available H k X ∧ ¬Available H k Y ∧
      (k = q ∨ ∀ t, D.Reach Y t → ¬H.seen t k) ∧
      ¬Available H f Y ∧ Available H f Z ∧ (immediate H).input s f := by
  rcases turn.after_a with ⟨hy, hz, X, Y, Z, hX, hY, hZ, hXY, hYZ⟩
  rcases (explains x X turn.initial hX).mp turn.original.1 with ⟨k, hKk, hkX⟩
  rcases (explains z Z hz hZ).mp turn.restored.1 with ⟨f, hKf, hfZ⟩
  have hnoY : ∀ e, K e → ¬Available H e Y := fun e hKe heY =>
    turn.changed.1 ((explains y Y hy hY).mpr ⟨e, hKe, heY⟩)
  have hnkY : ¬Available H k Y := hnoY k hKk
  have hnfY : ¬Available H f Y := hnoY f hKf
  have hne : k ≠ f := by
    intro hEq
    subst hEq
    exact hnkY (available_convex H k True.intro True.intro True.intro
      (Reach.ofStep hXY.1) (Reach.ofStep hYZ.1) hkX hfZ)
  have hk_lost : k = q ∨ ∀ t, D.Reach Y t → ¬H.seen t k := by
    by_cases hkq : k = q
    · exact Or.inl hkq
    · refine Or.inr fun t hYt => ?_
      rcases hkX with ⟨Xk, hXk⟩
      have hXk' : AddsOne H k X Xk := hXk
      have hrY : Ready H.net (H.seen Y) k :=
        ⟨fun hYk => ((hXY.seen k).mp hYk).elim hXk'.2.1 hkq,
         fun e hek => (hXY.seen e).mpr (Or.inl (hXk'.ready.2 e hek))⟩
      exact no_later hrY hnkY hYt
  exact ⟨X, Y, Z, k, f, hX, hY, hZ, hXY, hYZ,
    hKk, hKf, hne, hkX, hnkY, hk_lost,
    hnfY, hfZ, (new_offer_iff hYZ hfZ).mp hnfY⟩

end Intrinsic.Repair
