import MeasuredOpening
import AuditWindow

/-!
# AfterEither: Actionable Follow-Up Job Reachable After Either Choice Branch

Shows that under any `Backup` controller on `B.grow.model`, post-hoc repair opens an actionable,
admitted `job T` step along reachable gated histories after *both* initial commitment branches
(`first` and `second`), not only along the `second` branch:
- `BeforeJob B gate c` asserts that from `B.grow.world.root` a gated history reaches a state `x`
  where `c` has occurred and `job T` is both physically addable (`AddsOne`) and admitted by `gate`.
- `Background.before_both` proves `BeforeJob B gate (.inr first) ∧ BeforeJob B gate (.inr second)`:
  the `first` branch uses `Joint.full_window` (`x →(first) j →(report) k →(fixup T) m →(job T) l`),
  while the `second` branch follows directly from `Background.delivery`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T : Type u}

/-- From `B.grow.world.root`, a gated history reaches a state `x` where `c` has occurred and the
follow-up `job T` is both physically addable and admitted by `gate`. -/
def BeforeJob (B : Background T) (gate : Cut B.grow → Node (Plus T) → Prop)
    (c : Node (Plus T)) : Prop :=
  ∃ x y, (gated B.grow.model gate).Reach B.grow.world.root x ∧
    B.grow.model.seen x c ∧ AddsOne B.grow.model (job T) x y ∧ gate x (job T)

/-- Under any `Backup` controller, an actionable, admitted `job T` step is reachable along actual
gated histories after `first` as well as after `second`. -/
theorem Background.before_both (B : Background T) {I : Feed B.grow.model}
    {C : Node (Plus T) → Node (Plus T) → Prop} {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B I C gate) :
    BeforeJob B gate (.inr first) ∧ BeforeJob B gate (.inr second) := by
  let H := B.grow.model
  constructor
  · rcases Joint.full_window run B.grow.exclusive B.reserve.distinct B.grow.openPair
        (fun e he => (B.reserve.outside e he).2.2) B.clear B.reserve.readyR
        (fun _ _ h => B.reserve.requires h) with
      ⟨_, _, _, _, k, _, _, _, _, win⟩
    have hk_reach : (gated H gate).Reach B.grow.world.root k :=
      Reach.tail (Reach.tail win.turn.initial ⟨.inr first, win.base.onlyA, win.turn.original.1⟩)
        ⟨.inr report, win.base.afterA, win.moves.1⟩
    rcases win.offers.2.2.2.2.1 with ⟨m, hkm⟩
    have hkm : AddsOne H (fixup T) k m := hkm
    have hm_reach : (gated H gate).Reach B.grow.world.root m :=
      Reach.tail hk_reach ⟨fixup T, hkm, win.base.on.1⟩
    have hka : H.seen k (.inr first) :=
      (win.base.afterA.seen (.inr first)).mpr (Or.inl win.base.onlyA.2.2)
    have hma : H.seen m (.inr first) :=
      (hkm.seen (.inr first)).mpr (Or.inl hka)
    have hmq : H.seen m (.inr report) :=
      (hkm.seen (.inr report)).mpr (Or.inl win.base.afterA.2.2)
    have hnmj : ¬H.seen m (job T) := by
      intro hmj
      rcases (hkm.seen (job T)).mp hmj with hkj | hEq
      · exact hkm.2.1 (H.down k B.reserve.cost hkj)
      · cases hEq
    have hready : Ready H.net (H.seen m) (job T) := by
      refine ⟨hnmj, fun p hp => ?_⟩
      rcases B.reserve.other p hp with rfl | ⟨_, hpq⟩
      · exact hkm.2.2
      · exact H.down m hpq hmq
    rcases B.reserve.readyK m hready with ⟨l, hml⟩
    have hgm : gate m (job T) :=
      run.free m (job T) (by rintro (h | h) <;> cases h) (by intro h; cases h)
    exact ⟨m, l, hm_reach, hma, hml, hgm⟩
  · rcases B.delivery run with ⟨_, _, _, _, _, _, _, j, l, d⟩
    exact ⟨j, l, Reach.tail d.race.firstOutcome ⟨fixup T, d.repair, d.enabled⟩,
      (d.repair.seen (.inr second)).mpr (Or.inl d.race.possible.2.2), d.perform, d.permitted⟩

end Intrinsic.Repair.Expansion
