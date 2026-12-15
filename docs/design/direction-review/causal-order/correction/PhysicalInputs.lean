import FirstDecision
import OnlineControl

/-!
# PhysicalInputs: Limits of Unmasked Bus Routing and Uniform Signal-Only Gating

Tests two relaxations of the sink-only, watched-event wiring used in `PanelState` / `OnlineControl`:
- `FullWindow.new_first`: in any `FullWindow` with free uncontrolled events and controlled `r`, any
  repeat-tolerant routed live executor (`Implements`) must assign `a` a message `some m` that has
  not been emitted by any event already seen at `x`.
- `Expansion.Background.mixed_bus`: on `B.grow.model`, routing every event (internal background and
  endpoints alike) onto a single anonymous immediate-cover signal bus `fun e => some (send (v e))`
  cannot `Implements` any `Backup` gate on `watched T`, because the height-1 background anchor
  `.inl B.grow.d` is already seen at `x` and shares `v` with `first`. This rules out that uniform
  unmasked bus, not selective wirings such as sink-only routing.
- `Expansion.Background.authority`: at `B.grow.world.root`, gate admission across all available
  events cannot factor through `v e` alone, because the uncontrolled height-0 source `.inl B.grow.p`
  must pass while the height-0 repair event `fixup T` must be rejected at the settled root.
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System Receipt

universe u

/-- In any `FullWindow` with free uncontrolled events and controlled `r`, a repeat-tolerant routed
live executor (`Implements`) must route `a` to a message `some m` not yet emitted by any event seen
at `x`. -/
theorem FullWindow.new_first {S E M O : Type u} {D : System S} {H : Presentation D E}
    {gate : S → E → Prop} {ctrl : E → Prop} {route : E → Option M} {own : E → O}
    {a b q s r : E} {x y z j k i u' v t : S}
    (w : FullWindow H gate a b q s r x y z j k i u' v t)
    (free : ∀ p d, ¬ctrl d → gate p d) (hr : ctrl r)
    (impl : Implements H gate ctrl route own) :
    ∃ m, route a = some m ∧ ∀ e, H.seen x e → route e ≠ some m := by
  rcases (learned H gate route).1.at_reach w.turn.initial with ⟨ls, hls⟩
  have hnot : ¬Old ls (route a) := by
    intro hold
    have hj : Firsts H gate route j ls :=
      Firsts.quiet hls w.base.onlyA w.turn.original.1 hold
    have hy : Firsts H gate route y (pushAt route learn q ls) :=
      (learned H gate route).1.next x ls hls q y w.base.report w.turn.path.1
    have hk : Firsts H gate route k (pushAt route learn q ls) :=
      (learned H gate route).1.next j ls hj q k w.base.afterA w.moves.1
    rcases w.offers with ⟨_, hry, _, _, hrk, _, _, _, _⟩
    have heq : gate y r ↔ gate k r :=
      (implements_iff free).mp impl y k (pushAt route learn q ls) r r hy hk hr hr hry hrk rfl
    exact w.base.off.1 (heq.mpr w.base.on.1)
  cases hra : route a with
  | none =>
    exact False.elim (hnot fun m hm => by rw [hra] at hm; cases hm)
  | some m =>
    refine ⟨m, rfl, fun e hxe hre => hnot fun m' hm' => ?_⟩
    rw [hra] at hm'
    cases hm'
    exact (hls.mem m).mpr ⟨e, hxe, hre⟩

namespace Expansion

open EndPoint

variable {T : Type u}

/-- Routing every event of `B.grow.model` onto a single anonymous immediate-cover signal bus
`fun e => some (send (v e))` cannot `Implements` a `Backup` gate on `watched T`: the height-1
background anchor `.inl B.grow.d` is already seen before `report` and emits the same signal as
`first`. (This does not rule out selective wirings that suppress internal background events.) -/
theorem Background.mixed_bus (B : Background T)
    {I : Feed B.grow.model} {C : Node (Plus T) → Node (Plus T) → Prop}
    {gate : Cut B.grow → Node (Plus T) → Prop} (run : Backup B I C gate)
    {M W O : Type u} {up} {v : Node (Plus T) → M}
    (hv : Signals (immediate B.grow.model) up v)
    (send : M → W) (own : Node (Plus T) → O) :
    ¬Implements B.grow.model gate (watched T) (fun e => some (send (v e))) own := by
  intro impl
  rcases Joint.full_window run B.grow.exclusive B.reserve.distinct B.grow.openPair
      (fun e he => (B.reserve.outside e he).2.2) B.clear B.reserve.readyR
      (fun _ _ h => B.reserve.requires h) with
    ⟨x, y, z, j, k, i, u', v', t, win⟩
  have free : ∀ p d, ¬watched T d → gate p d :=
    fun p d h => run.free p d (fun ha => h (Or.inl ha)) (fun hr => h (Or.inr hr))
  rcases win.new_first free (Or.inr rfl) impl with ⟨m, hm, hfresh⟩
  have hd_in : (immediate B.grow.model).input (.inl B.grow.d) (.inr report) :=
    (B.grow.parent_iff B.grow.d report).mpr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩))
  have hdy : B.grow.model.seen y (.inl B.grow.d) :=
    B.grow.model.down y ((immediate B.grow.model).earlier hd_in) win.base.report.2.2
  have hdx : B.grow.model.seen x (.inl B.grow.d) :=
    ((win.base.report.seen (.inl B.grow.d)).mp hdy).elim id (fun h => by cases h)
  have hvd : v (.inl B.grow.d) = v (.inr first) :=
    (at_one hv B.grow.levels.2.1).trans (at_one hv B.endpoint_heights.1).symm
  exact hfresh (.inl B.grow.d) hdx (by rw [hvd]; exact hm)

/-- At `B.grow.world.root`, admission across all available events cannot depend solely on the
immediate-cover signal `v e`: the uncontrolled height-0 source `.inl B.grow.p` must be admitted
while the height-0 repair event `fixup T` must be rejected at the settled root. -/
theorem Background.authority (B : Background T)
    {I : Feed B.grow.model} {C : Node (Plus T) → Node (Plus T) → Prop}
    {gate : Cut B.grow → Node (Plus T) → Prop} (run : Backup B I C gate)
    {M : Type u} {up} {v : Node (Plus T) → M}
    (hv : Signals (immediate B.grow.model) up v) :
    ¬∃ f : M → Prop, ∀ e, Available B.grow.model e B.grow.world.root →
      (gate B.grow.world.root e ↔ f (v e)) := by
  rintro ⟨f, hf⟩
  have hp_av : Available B.grow.model (.inl B.grow.p) B.grow.world.root :=
    B.grow.background_available B.grow.world.root B.grow.p
      ⟨B.grow.model.empty (.inl B.grow.p), fun e he => by
        cases e with
        | inl i => exact False.elim (B.grow.source i he)
        | inr _ => exact False.elim he⟩
  have hr_av : Available B.grow.model (fixup T) B.grow.world.root :=
    B.reserve.readyR B.grow.world.root (B.grow.model.empty (fixup T))
  have hgp : gate B.grow.world.root (.inl B.grow.p) :=
    run.free B.grow.world.root (.inl B.grow.p)
      (by rintro (h | h) <;> cases h)
      (by intro h; injection h with h'; cases h')
  have hngr : ¬gate B.grow.world.root (fixup T) := by
    intro hgr
    rcases hr_av with ⟨t, hadd⟩
    exact (run.2.safe B.grow.world.root (Reach.refl B.grow.world.root) (fixup T) t hadd hgr).2 rfl
      (fun d _ hhd => False.elim (B.grow.model.empty d hhd))
  have hfix0 : height B.grow.model (fixup T) = 0 := by
    rcases height_cases B.grow.model (fixup T) with h0 | ⟨d, hd, _⟩
    · exact h0
    · exact False.elim (B.fixup_source d hd)
  have hvrp : v (fixup T) = v (.inl B.grow.p) :=
    (at_zero hv hfix0).trans (at_zero hv B.grow.levels.1).symm
  have hfp : f (v (.inl B.grow.p)) := (hf (.inl B.grow.p) hp_av).mp hgp
  rw [← hvrp] at hfp
  exact hngr ((hf (fixup T) hr_av).mpr hfp)

end Expansion

end Intrinsic.Repair
