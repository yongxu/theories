import AfterDelivery
import OpportunityTurn
import BeforeChoice

/-!
# MechanismLimits: Removal Limits and Counter-Interpretation on the Parametric Family

On the same parametric family `B : Background T` (ruling out any "single-graph trick" reading),
verifies three structural limits obtained by removing parts of the mechanism together with one
counter-interpretation of the permission swing:
- `Background.no_earlier`: replacing the local cover feed by `allEarlier B.grow.model` eliminates
  every `Backup` controller (for any visibility relation `C`), because `report` and `review` have
  equal causal height and therefore identical `allEarlier` views.
- `Background.no_shared`: restricting visibility to `Intrinsic.Repair.shared B.grow.model`
  eliminates every `Backup` controller (for any feed `I`), because `fixup T` is a causal source
  with no strict predecessors and hence shares no immediate predecessor with `review`.
- `Background.no_stale`: under one-step lagged reception `lagged I C`, no `Robust` rule can
  satisfy `aftercare` when choosing on the spot is required, since `report` flips `wanted` across
  a single step where `first` remains offered and `fixup T` remains unspent. This relies on
  immediate on-the-spot choice under potentially one-step-stale readings and does not generalize
  to settings where waiting is allowed.
- `Delivery.not_from_availability`: along any `Delivery`, the full permission swing for `first`
  cannot be explained as "if `first` were actually taken now, some follow-up physical step in a
  class `K` would immediately become available", because restoration would require `review` to
  have an immediate causal successor. This rules out that immediate-availability reading without
  excluding value-based or other effects.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- Over `allEarlier B.grow.model`, no `Backup` controller exists for any visibility relation `C`:
`report` and `review` have equal causal height, so `allEarlier` assigns them the same view,
contradicting `B.response_needs`. -/
theorem Background.no_earlier (B : Background T) (C : Node (Plus T) → Node (Plus T) → Prop) :
    ¬∃ gate, Backup B (allEarlier B.grow.model) C gate := by
  rintro ⟨_, run⟩
  exact (B.response_needs run).1
    ((allEarlier_view_iff B.grow.model (.inr report) (.inr review)).mpr B.grow.equal_height)

/-- With visibility restricted to `Intrinsic.Repair.shared B.grow.model` (existence of a common
immediate predecessor), no `Backup` controller exists for any feed `I`, because `fixup T` has no
strict causal predecessors (`B.fixup_source`). -/
theorem Background.no_shared (B : Background T) (I : Feed B.grow.model) :
    ¬∃ gate, Backup B I (Intrinsic.Repair.shared B.grow.model) gate := by
  rintro ⟨_, run⟩
  rcases (B.response_needs run).2 with ⟨p, _, hpf⟩
  exact B.fixup_source p hpf.1

/-- Under one-step lagged reception `lagged I C`, no `Robust` rule satisfies `aftercare` on
`B.grow.model` for any feed `I` and visibility relation `C`. Here reception may read one step
stale while the mandate requires choosing correctly on the spot; this does not generalize to
settings where waiting is permitted. -/
theorem Background.no_stale (B : Background T) (I : Feed B.grow.model)
    (C : Node (Plus T) → Node (Plus T) → Prop) :
    ¬∃ rule, Robust B.grow.model
      (aftercare B.grow.model (EitherAct (.inr first) (.inr second)) (fun d => d = fixup T)
        (wanted (.inr first) (.inr second) (disputed B.grow.model (.inr report) (.inr review)))
        (access B.grow.model (job T))) (lagged I C) rule := by
  rintro ⟨_, run⟩
  rcases B.clear with ⟨l, hbl, hlq, hls, hnoFixL⟩
  rcases B.grow.openPair.below l hbl hlq hls with ⟨x, y, _, z, hfwd, _, hzl⟩
  have hnoFixZ : Unspent B.grow.model (fun d => d = fixup T) z :=
    fun d hzd => hnoFixL d ((B.grow.model.reach_iff z l).mp hzl d hzd)
  have hnoFixY : Unspent B.grow.model (fun d => d = fixup T) y :=
    fun d hyd => hnoFixZ d ((B.grow.model.reach_iff y z).mp (Reach.ofStep hfwd.second.1) d hyd)
  have hnoFixX : Unspent B.grow.model (fun d => d = fixup T) x :=
    fun d hxd => hnoFixY d ((B.grow.model.reach_iff x y).mp (Reach.ofStep hfwd.first.1) d hxd)
  have hiff :=
    run.no_lagged_change B.grow.exclusive (fun _ _ _ => wanted_unique)
      hfwd.first.1 ⟨Or.inl rfl, hfwd.start.1⟩ ⟨Or.inl rfl, hfwd.middle.1⟩ hnoFixX hnoFixY
  have hwx :
      wanted (.inr first : Node (Plus T)) (.inr second)
        (disputed B.grow.model (.inr report) (.inr review)) x (.inr first) :=
    Or.inl ⟨rfl, fun h => hfwd.first.2.1 h.1⟩
  rcases hiff.mp hwx with ⟨_, hny⟩ | ⟨hEq, _⟩
  · exact hny ⟨hfwd.first.2.2, hfwd.second.2.1⟩
  · cases hEq

/-- Along any `Delivery`, the permission swing for `first` cannot be read as "if `first` were
actually taken now, some follow-up physical step in a class `K` would immediately become
available", since restoration would force `review` to have an immediate causal successor,
contradicting `B.grow.no_output`. This does not exclude value-based or other effects. -/
theorem Delivery.not_from_availability {B : Background T}
    {gate : Cut B.grow → Node (Plus T) → Prop} {x y h z i w u' j l : Cut B.grow}
    (t : Delivery B gate x y h z i w u' j l) (K : Node (Plus T) → Prop) :
    ¬ (∀ r f, (gated B.grow.model gate).Reach B.grow.world.root r →
      AddsOne B.grow.model (.inr first) r f →
      (gate r (.inr first) ↔ ∃ k, K k ∧ Available B.grow.model k f)) := by
  intro explains
  rcases t.turn.substitute K explains with
    ⟨_, _, _, _, f, _, _, _, _, _, _, _, _, _, _, _, _, _, hsf⟩
  exact B.grow.no_output review f hsf

end Intrinsic.Repair.Expansion
