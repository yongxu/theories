import EffectiveRepair
import DecisionCost

/-!
# ForgetChoice: Immediate Exclusive Choice Survives Projection While Backup Fails

On the same grown history `B.grow.model`, the same control set `{first, second, fixup T}`, and the
same recipient-independent sink bus `outputs B.grow.model`, projecting the five-signal assignment
`v` (under `update5`) through `forget` collapses `second` and `report` to `.marked`. The projected
four-signal assignment `w := fun d => forget (v d)` still satisfies `Signals (immediate H) encode w`
and its `readFour` gate decides every offered immediate choice in `{first, second}` while never
admitting `fixup T`, yet no static wiring `C` or local readout `read` can make `w` realize `Backup`.

Scope limit: this contrasts immediate exclusive choice against simultaneous post-hoc repair on the
same `B.grow.model`; it does not claim that the compressed `gate` performs repair or establish a
universal lower bound beyond this model family.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint

universe u

variable {T : Type u}

private theorem forget_values (B : Background T) {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    forget (v (.inr first)) = .low ∧ forget (v (.inr second)) = .marked ∧
      forget (v (.inr report)) = .marked ∧ forget (v (.inr review)) = .plain ∧
      forget (v (fixup T)) = .root ∧ forget (v (job T)) = .low := by
  rcases B.grow.five hv with ⟨h1, h2, hq, hs⟩
  rcases B.codes hv with ⟨hr, hj, _⟩
  exact ⟨congrArg forget h1, congrArg forget h2, congrArg forget hq,
    congrArg forget hs, congrArg forget hr, congrArg forget hj⟩

private theorem notice_marked_iff (B : Background T) (trim : Anchored B)
    {w : Node (Plus T) → Mark.{u}}
    (hwq : w (.inr report) = .marked) (hws : w (.inr review) = .plain) (hwj : w (job T) = .low)
    {x} {d : Node (Plus T)}
    (ox : Offer B.grow.model (EitherAct (.inr first) (.inr second)) x d) :
    notice (outputs B.grow.model) (record B.grow.model w x) d .marked ↔
      B.grow.model.seen x (.inr report) := by
  constructor
  · rintro ⟨c, hcd, hxc, hcm⟩
    rcases (B.sinks trim c d).mp hcd with rfl | ⟨t, rfl⟩
    · rw [hwj] at hcm
      cases hcm
    · cases t with
      | first =>
        exact False.elim (Offer.empty B.grow.exclusive ox (.inr first) hxc (Or.inl rfl))
      | second =>
        exact False.elim (Offer.empty B.grow.exclusive ox (.inr second) hxc (Or.inr rfl))
      | report => exact hxc
      | review =>
        rw [hws] at hcm
        cases hcm
  · intro hxq
    exact ⟨.inr report, (B.sinks trim (.inr report) d).mpr (Or.inr ⟨report, rfl⟩), hxq, hwq⟩

private theorem notice_plain_iff (B : Background T) (trim : Anchored B)
    {w : Node (Plus T) → Mark.{u}}
    (hwq : w (.inr report) = .marked) (hws : w (.inr review) = .plain) (hwj : w (job T) = .low)
    {x} {d : Node (Plus T)}
    (ox : Offer B.grow.model (EitherAct (.inr first) (.inr second)) x d) :
    notice (outputs B.grow.model) (record B.grow.model w x) d .plain ↔
      B.grow.model.seen x (.inr review) := by
  constructor
  · rintro ⟨c, hcd, hxc, hcp⟩
    rcases (B.sinks trim c d).mp hcd with rfl | ⟨t, rfl⟩
    · rw [hwj] at hcp
      cases hcp
    · cases t with
      | first =>
        exact False.elim (Offer.empty B.grow.exclusive ox (.inr first) hxc (Or.inl rfl))
      | second =>
        exact False.elim (Offer.empty B.grow.exclusive ox (.inr second) hxc (Or.inr rfl))
      | report =>
        rw [hwq] at hcp
        cases hcp
      | review => exact hxc
  · intro hxs
    exact ⟨.inr review, (B.sinks trim (.inr review) d).mpr (Or.inr ⟨review, rfl⟩), hxs, hws⟩

/-- On the same `B.grow.model`, projecting `v` by `forget` yields a valid `encode` assignment whose
`readFour` gate over `outputs H` matches `wanted` on every offered immediate choice and never admits
`fixup T`, while no static channel `C` or local readout `read` can realize `Backup` from `w`. -/
theorem Background.forget_choice (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}}
    (hv : Signals (immediate B.grow.model) update5 v) :
    let H := B.grow.model
    let w := fun d => forget (v d)
    let gate := runOn H (outputs H) (.inr first) (.inr second) (fixup T) w readFour
    Signals (immediate H) encode w ∧
    (∀ x d, Offer H (EitherAct (.inr first) (.inr second)) x d →
      (gate x d ↔ wanted (.inr first) (.inr second) (disputed H (.inr report) (.inr review)) x d)) ∧
    (∀ x, ¬gate x (fixup T)) ∧
    (∀ C read, ¬ Backup B (immediate H) C (runOn H C (.inr first) (.inr second) (fixup T) w read)) := by
  intro H w gate
  have ⟨hw1, hw2, hwq, hws, hwr, hwj⟩ :
      w (.inr first) = .low ∧ w (.inr second) = .marked ∧
        w (.inr report) = .marked ∧ w (.inr review) = .plain ∧
        w (fixup T) = .root ∧ w (job T) = .low :=
    forget_values B hv
  change w (.inr first) = .low at hw1
  change w (.inr second) = .marked at hw2
  change w (fixup T) = .root at hwr
  refine ⟨forget_signals hv, ?_, ?_, ?_⟩
  · intro x d ox
    have hmarked := notice_marked_iff B trim (w := w) hwq hws hwj ox
    have hplain := notice_plain_iff B trim (w := w) hwq hws hwj ox
    have hdisp :
        (notice (outputs H) (record H w x) d .marked ∧
          ¬notice (outputs H) (record H w x) d .plain) ↔
        disputed H (.inr report) (.inr review) x :=
      ⟨fun h => ⟨hmarked.mp h.1, fun hxs => h.2 (hplain.mpr hxs)⟩,
       fun h => ⟨hmarked.mpr h.1, fun hns => h.2 (hplain.mp hns)⟩⟩
    rcases ox.1 with rfl | rfl
    · simp [gate, runOn, readFour, chooseBy, wanted, EitherAct, hw1, hdisp]
    · simp [gate, runOn, readFour, chooseBy, wanted, EitherAct, hw2, hdisp]
  · intro x hg
    rcases hg with hfree | hread
    · exact hfree (Or.inr rfl)
    · unfold readFour chooseBy at hread
      rw [hwr] at hread
      rcases hread with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  · intro C read run
    exact (B.four_values run).2.2.2.1 (hw2.trans hwq.symm)

/-- On the very same controlled sites and output channel, four signals suffice for timely
choice alone, with one update and one readout for every anchored background. -/
theorem four_decide : Decides encode.{u} := by
  intro _ B trim
  rcases signals_exist (immediate B.grow.model) update5.{u} with ⟨v, hv⟩
  rcases B.forget_choice trim hv with ⟨hw, correct, _, _⟩
  exact ⟨fun d => forget (v d), readFour, hw, fun x d _ offer => correct x d offer⟩

end Intrinsic.Repair.Expansion
