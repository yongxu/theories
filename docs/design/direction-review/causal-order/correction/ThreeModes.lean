import LiveSources
import OnlineControl
import PublicRelease

/-!
# ThreeModes: Sharp Three-Menu Bounds for Live Execution with Duplicate Replay

Establishes matching lower and upper bounds of three fixed action menus under `Executes`
(actual action steps together with duplicate replay of already-seen events):
- `FullWindow.three_menus`: any `Executes` controller selecting from fixed menus `menu : U → E → Prop`
  on a `FullWindow` must distinguish at least three pairwise distinct menu indices (witnessed at
  `x`, `y`, and `k`).
- `Expansion.tuned`: refactors `replay.ask` through a three-valued `Mode` (`allowA`, `allowB`,
  `remedy`) via `select : Register.{u} → Mode` and `admits : Mode → Letter.{u} → Bool`, keeping
  `replay`'s 7-state transition table and `Retries` property unchanged.
- `Expansion.Background.three_modes`: shows that `replay.push` driven by the sink channel
  `publish v` from `.none` with `select` realizes `Executes` for `operate B v` over the three
  fixed menus `menu v`.

Scope note (计数口径):
- 这里的「3」计数的是控制器在不同阶段切换的固定动作菜单数（`U` / `Mode`），并非物理参与者人数，
  也非控制器内部寄存状态数（重送容忍下内部状态仍为 7 个 `Register` 状态）。
-/

set_option autoImplicit false

namespace Intrinsic.Repair

open Intrinsic.System Receipt

universe u

/-- In any `FullWindow`, any repeat-tolerant live executor selecting from fixed action menus
`menu : U → E → Prop` must reach at least three pairwise distinct menu indices. -/
theorem FullWindow.three_menus {S E V M : Type u} {D : System S} {H : Presentation D E}
    {gate : S → E → Prop} {a b q s r : E} {x y z j k i w' v' t : S}
    (w : FullWindow H gate a b q s r x y z j k i w' v' t)
    {U : Type} {menu : U → E → Prop} {route : E → Option M} {step : M → V → V}
    {init : V} {pick : V → U}
    (ok : Executes H gate (fun b _ d => menu b d) route step init pick) :
    ∃ f g h : U, f ≠ g ∧ f ≠ h ∧ g ≠ h := by
  have hy : (gated H gate).Reach D.root y :=
    Reach.tail w.turn.initial ⟨q, w.base.report, w.turn.path.1⟩
  have hj : (gated H gate).Reach D.root j :=
    Reach.tail w.turn.initial ⟨a, w.base.onlyA, w.turn.original.1⟩
  have hk : (gated H gate).Reach D.root k :=
    Reach.tail hj ⟨q, w.base.afterA, w.moves.1⟩
  rcases (ok.reach_iff x).mp w.turn.initial with ⟨vx, hvx⟩
  rcases (ok.reach_iff y).mp hy with ⟨vy, hvy⟩
  rcases (ok.reach_iff k).mp hk with ⟨vk, hvk⟩
  rcases w.offers with ⟨hrx, hry, _, _, hrk, _, _, _, _⟩
  have hxa : menu (pick vx) a := (ok (x, vx) hvx a ⟨j, w.base.onlyA⟩).mpr w.turn.original.1
  have hxr : ¬menu (pick vx) r := fun h => w.still.1 ((ok (x, vx) hvx r hrx).mp h)
  have hya : ¬menu (pick vy) a := fun h => w.turn.changed.1 ((ok (y, vy) hvy a ⟨k, w.base.withA⟩).mp h)
  have hyr : ¬menu (pick vy) r := fun h => w.base.off.1 ((ok (y, vy) hvy r hry).mp h)
  have hkr : menu (pick vk) r := (ok (k, vk) hvk r hrk).mpr w.base.on.1
  refine ⟨pick vx, pick vy, pick vk, ?_, ?_, ?_⟩
  · intro h
    rw [h] at hxa
    exact hya hxa
  · intro h
    rw [h] at hxr
    exact hxr hkr
  · intro h
    rw [h] at hyr
    exact hyr hkr

namespace Expansion

open EndPoint

/-- Three fixed readout modes (action menus, not internal register states or physical actors). -/
inductive Mode : Type where
  | allowA
  | allowB
  | remedy

/-- Map the 7-state duplicate-tolerant register to its active action menu. -/
def select : Register.{u} → Mode
  | .q => .allowB
  | .aq => .remedy
  | .bs => .remedy
  | _ => .allowA

/-- Per-mode letter admission predicate. -/
def admits : Mode → Letter.{u} → Bool
  | .allowA, .low => true
  | .allowB, .two => true
  | .remedy, .root => true
  | _, _ => false

/-- Panel reusing `replay`'s 7-state transitions while factoring `ask` through `select` and `admits`.
On `.a` and `.b`, querying `.low` changes from `false` to `true`, which has no effect on available
events because a first or second commitment makes both commitments unavailable. This refactoring
only agrees on actual watched proposals, as certified below. -/
def tuned : Panel Register.{u} where
  pack := replay.{u}.pack
  push := replay.{u}.push
  ask l m := admits (select m) l
  first := replay.{u}.first
  second := replay.{u}.second
  report := replay.{u}.report
  review := replay.{u}.review
  takeA := by
    intro q s
    cases q <;> cases s <;> decide
  takeB := by
    intro q s
    cases q <;> cases s <;> decide
  pay := by
    intro a b q s
    cases a <;> cases b <;> cases q <;> cases s <;> decide

/-- `tuned` inherits idempotent signal replay directly from `replay`. -/
theorem tuned_retries : Retries tuned.{u} :=
  replay_retries.{u}

/-- Fixed action menu indexed by `Mode`: uncontrolled events always pass, and watched events pass
when `admits b (v e) = true`. -/
def menu {T : Type u} (v : Node (Plus T) → Letter.{u}) (b : Mode) (e : Node (Plus T)) : Prop :=
  ¬watched T e ∨ admits b (v e) = true

/-- The 7-state `replay.push` driver routed through `publish v` from `.none` and selecting among
the three fixed menus `menu v` via `select` executes `operate B v` on `B.grow.model`, including
duplicate replay of already-seen events. -/
theorem Background.three_modes {T : Type u} (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}} (hv : Signals (immediate B.grow.model) update5 v) :
    Executes B.grow.model (operate B v) (fun b _ d => menu v b d)
      (publish v) replay.push .none select := by
  have heq : pushAt (publish v) replay.push = forward tuned.{u} v := by
    funext d m
    by_cases h : sent d = true
    · have hp : publish v d = some (v d) := if_pos h
      have hf : forward tuned.{u} v d m = replay.push (v d) m := if_pos h
      unfold pushAt
      rw [hp, hf]
    · have hp : publish v d = none := if_neg h
      have hf : forward tuned.{u} v d m = m := if_neg h
      unfold pushAt
      rw [hp, hf]
  have ctl := B.reader trim hv tuned.{u}
  refine executes_iff.mpr ⟨Fits B tuned.{u} v, fits_root B tuned.{u} v, ?_, ?_, ?_⟩
  · exact
      { start := ctl.start
        next := fun x m hf d y hadd hgate => by
          rw [heq]
          exact ctl.next x m hf d y hadd hgate }
  · rw [heq]
    exact B.repeats hv tuned_retries.{u}
  · exact fun _ _ hf _ ha => (ctl.permitted (fun _ _ h => Or.inl h) hf ha).symm

end Expansion

end Intrinsic.Repair
