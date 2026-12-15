import ExtraOpening
import CorrectionPath

/-!
# ActualAccess: End-to-End Post-Hoc Reopening of Downstream Access in `B.grow.model`

Specializes `Joint.corrected` to the grown background presentation `B.grow.model`, where post-hoc
recovery is evaluated by actually reopening downstream access `access B.grow.model (job T)` via
the isolated repair source `fixup T`:
- `Backup` abbreviates a single anonymous local-feedback `Joint` controller governing
  `{first, second}` and `{fixup T}` for `disputed B.grow.model (.inr report) (.inr review)` and
  `access B.grow.model (job T)`.
- `Background.clear` constructs a `fixup T`-unspent state where both `first` and `second` are
  available and both `report` and `review` have occurred, by excising `fixup T` and its strict
  successors from `B.grow.openPair.together`.
- `Background.corrected` derives an end-to-end `Corrected` path for any `Backup` controller.
- `Background.response_needs` concludes that any `Backup` controller must separate `report` and
  `review` by anonymous feed view (`I.view (.inr report) ≠ I.view (.inr review)`) and must have a
  visibility link `C (.inr review) (fixup T)`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Expansion

open Intrinsic.System
open EndPoint

universe u

variable {T : Type u}

/-- A single anonymous local-feedback `Joint` controller governing `{first, second}` and `{fixup T}`
against `disputed B.grow.model (.inr report) (.inr review)` with recovery criterion
`access B.grow.model (job T)`. -/
abbrev Backup (B : Background T) (I : Feed B.grow.model)
    (C : Node (Plus T) → Node (Plus T) → Prop) (gate : Cut B.grow → Node (Plus T) → Prop) : Prop :=
  Joint I C (EitherAct (.inr first) (.inr second)) (fun d => d = fixup T)
    (wanted (.inr first) (.inr second) (disputed B.grow.model (.inr report) (.inr review)))
    (access B.grow.model (job T)) gate

private theorem fixup_not_prec_end (B : Background T) (t : EndPoint) :
    ¬B.grow.model.net.prec (fixup T) (.inr t) := by
  rintro ⟨j, hj, h⟩
  have hnl : ∀ k : T, ¬(.inr .repair = (Sum.inl k : Plus T) ∨
      B.grow.net.prec (.inr .repair) (.inl k)) := by
    intro k hk
    rcases hk with hk | hk
    · cases hk
    · exact hk
  rcases hj with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hnl B.p h
  · exact hnl B.d h
  · exact hnl B.u h

/-- Without assuming cleanliness, `B.grow.model` admits a `fixup T`-unspent state where both
`first` and `second` remain available and both `report` and `review` have occurred. -/
theorem Background.clear (B : Background T) :
    ∃ l, Both B.grow.model (.inr first) (.inr second) l ∧
      B.grow.model.seen l (.inr report) ∧ B.grow.model.seen l (.inr review) ∧
      Unspent B.grow.model (fun d => d = fixup T) l := by
  rcases B.grow.openPair.together with ⟨w, ⟨haw, hbw⟩, hwq, hws⟩
  let U : Node (Plus T) → Prop := fun d =>
    B.grow.model.seen w d ∧ d ≠ fixup T ∧ ¬B.grow.model.net.prec (fixup T) d
  have hsub : ∀ d, U d → B.grow.model.seen w d := fun _ hd => hd.1
  have hdown : Down B.grow.model.net U := by
    intro p q hpq hq
    refine ⟨B.grow.model.down w hpq hq.1, ?_, ?_⟩
    · intro hp
      subst hp
      exact hq.2.2 hpq
    · intro hfp
      exact hq.2.2 (B.grow.model.net.precTrans hfp hpq)
  rcases B.grow.model.realize w U hsub hdown with ⟨l, hl⟩
  have hlw : B.grow.world.Reach l w :=
    (B.grow.model.reach_iff l w).mpr fun d hd => ((hl d).mp hd).1
  have hav : ∀ t : EndPoint,
      Available B.grow.model (.inr t) w → Available B.grow.model (.inr t) l := by
    intro t htw
    rcases htw with ⟨wt, hwt⟩
    have hadd : AddsOne B.grow.model (.inr t) w wt := hwt
    have hrt : Ready B.grow.model.net (B.grow.model.seen l) (.inr t) := by
      refine ⟨fun hlt => hadd.2.1 ((hl (.inr t)).mp hlt).1, fun d hdt => (hl d).mpr ?_⟩
      exact ⟨hadd.ready.2 d hdt,
        fun hEq => fixup_not_prec_end B t (hEq ▸ hdt),
        fun hfd => fixup_not_prec_end B t (B.grow.model.net.precTrans hfd hdt)⟩
    exact (available_iff hrt).mpr
      ⟨wt, hlw.trans (Reach.ofStep hadd.1),
        (B.grow.model.seen_iff_reach_origin wt (.inr t)).mp hadd.2.2⟩
  exact ⟨l, ⟨hav first haw, hav second hbw⟩,
    (hl (.inr report)).mpr ⟨hwq, (by intro h; cases h), fixup_not_prec_end B report⟩,
    (hl (.inr review)).mpr ⟨hws, (by intro h; cases h), fixup_not_prec_end B review⟩,
    fun d hld => ((hl d).mp hld).2.1⟩

/-- Every `Backup` controller over `B.grow.model` exhibits a complete end-to-end `Corrected` path. -/
theorem Background.corrected (B : Background T) {I : Feed B.grow.model}
    {C : Node (Plus T) → Node (Plus T) → Prop} {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B I C gate) :
    Corrected I C (.inr first) (.inr second) (.inr report) (.inr review)
      (fun d => d = fixup T) (access B.grow.model (job T)) gate :=
  Joint.corrected run B.grow.exclusive B.reserve.distinct B.grow.openPair
    (fun e he => (B.reserve.outside e he).2.2) B.clear
    (fun _ hun _ _ hacc => hun (fixup T) (B.reserve.requires hacc) rfl)

/-- Every `Backup` controller must separate `report` and `review` by anonymous feed view and
route a visibility edge from `review` to `fixup T`. -/
theorem Background.response_needs (B : Background T) {I : Feed B.grow.model}
    {C : Node (Plus T) → Node (Plus T) → Prop} {gate : Cut B.grow → Node (Plus T) → Prop}
    (run : Backup B I C gate) :
    I.view (.inr report) ≠ I.view (.inr review) ∧ C (.inr review) (fixup T) := by
  rcases B.corrected run with
    ⟨_, _, _, _, _, _, _, d, _, _, turn, _, _, hd, _, _, _, _, _, _, _, _, _, hcause⟩
  subst hd
  refine ⟨turn.distinct run.1, ?_⟩
  rcases hcause with himm | ⟨_, _, hfresh⟩
  · exact False.elim (B.fixup_source (.inr review) himm.1)
  · exact hfresh.1

end Intrinsic.Repair.Expansion
