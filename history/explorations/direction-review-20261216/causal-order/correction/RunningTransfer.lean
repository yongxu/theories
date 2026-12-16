import Redirection
import FromCorrection

/-!
# RunningTransfer: Coupling Live Fixed-Menu Redirection and Downstream Release

Connects the same live fixed-menu service (`Serves`, with no pre-supplied gate and preserving the
actual permissions and wiring parameters without replacing the upstream controller) to both
upstream `Redirection` and downstream residual switching (`Switches`):
- `Serves.visits_iff`: identifies `visits` (under `repeatRun` with arbitrary duplicate resends) and
  `Running` (under `driven`) as the exact same joint reachability relation on `(state, memory)`
  pairs, acting on available proposals.
- `Background.serves_meets`: lowers any `Serves` machine for `obligations B` directly to `Meets`
  on the same reachable pairs.
- `Background.serving`: certifies that the 7-state, 3-mode `replay.push` / `publish v` / `select`
  controller satisfies `Serves` for `obligations B`.
- `Background.correct_and_release`: pairs the full upstream `Redirection` witness with the exact
  downstream `Switches` characterization over `publish out` for the same live controller.

Scope / boundaries:
- 同一可达关系（`visits ↔ Running`），作用在可用提议上，保留实际权限与接线参数，不在上游更换控制器。
- 即便如此，也不意味着 `job T`（`k`）在每条轨迹上必被执行，也不意味着下游能凭内部消息学习规则；
  外发通道 `out` 另行计费与判定，只有满足外发分离门限与 `Receipt.Preserves L replace` 才有转交。
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

/-- For any live fixed-menu service `Serves` whose non-`ctl` events are `K.free`, joint reachability
under `repeatRun` with arbitrary duplicate resends (`visits`) coincides with `driven` reachability
(`Running`), acting on available proposals without replacing the controller or pre-supplying a gate. -/
theorem Serves.visits_iff {S E M V : Type u} {D : System S} {H : Presentation D E}
    {K : Mandate S E} {B : Type} {menu : B → E → Prop} {route : E → Option M}
    {step : M → V → V} {init : V} {pick : V → B} {ctl : E → Prop}
    (ok : Serves H K (fixedMenus menu) route step init pick)
    (free : ∀ d, ¬ctl d → K.free d) (x : S) (v : V) :
    visits H ctl (fun _ => True) (pushAt route step) (fun d u => menu (pick u) d) init x v ↔
      Running H menu route step init pick x v := by
  have toRun : ∀ z : S × V,
      (repeatRun H ctl (fun _ => True) (pushAt route step)
        (fun d u => menu (pick u) d) init).Reach (D.root, init) z →
      (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z := by
    intro z hz
    induction hz with
    | refl => exact Reach.refl (D.root, init)
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hadd, hperm, hpush⟩ | ⟨d, _, hseen, hx, hpush⟩
      · rcases hperm with hnctl | hm
        · exact Reach.tail ih (Or.inl ⟨d, hadd, ok.free _ ih d ⟨_, hadd⟩ (free d hnctl), hpush⟩)
        · exact Reach.tail ih (Or.inl ⟨d, hadd, hm, hpush⟩)
      · exact Reach.tail ih (Or.inr ⟨d, hseen, hx, hpush⟩)
  have fromRun : ∀ z : S × V,
      (driven H (fixedMenus menu) route step init pick).Reach (D.root, init) z →
      (repeatRun H ctl (fun _ => True) (pushAt route step)
        (fun d u => menu (pick u) d) init).Reach (D.root, init) z := by
    intro z hz
    induction hz with
    | refl => exact Reach.refl (D.root, init)
    | tail _ hstep ih =>
      rcases hstep with ⟨d, hadd, hm, hpush⟩ | ⟨d, hseen, hx, hpush⟩
      · exact Reach.tail ih (Or.inl ⟨d, hadd, Or.inr hm, hpush⟩)
      · exact Reach.tail ih (Or.inr ⟨d, True.intro, hseen, hx, hpush⟩)
  exact ⟨toRun (x, v), fromRun (x, v)⟩

end Intrinsic.Repair.Receipt

namespace Intrinsic.Repair.Expansion

open Intrinsic.System EndPoint Receipt

universe u

variable {T V M U : Type u} {A : Type}

/-- Any live fixed-menu service `Serves` for `obligations B` satisfies the gate-free streaming
specification `Meets` on the same reachable `(state, memory)` pairs. -/
theorem Background.serves_meets (B : Background T)
    {shelf : A → Node (Plus T) → Prop} {route : Node (Plus T) → Option M}
    {step : M → V → V} {init : V} {pick : V → A}
    (ok : Serves B.grow.model (obligations B) (fixedMenus shelf) route step init pick) :
    Meets B (fun _ => True) (pushAt route step) (fun d u => shelf (pick u) d) init := by
  intro x m hvis
  have hrun : Running B.grow.model shelf route step init pick x m :=
    (ok.visits_iff (ctl := watched T) (fun _ h => h) x m).mp hvis
  refine ⟨fun d y hadd hperm => ?_, fun hneed => ?_⟩
  · have hmenu : shelf (pick m) d := by
      rcases hperm with hnw | hm
      · exact ok.free (x, m) hrun d ⟨y, hadd⟩ hnw
      · exact hm
    exact ok.safe (x, m) hrun d y hadd hmenu
  · cases ok.progress (x, m) hrun with
    | hit hnot => exact False.elim (hnot hneed)
    | more hstep _ =>
      rcases hstep with ⟨⟨y, _⟩, d, hadd, hmenu, hno, _⟩
      exact ⟨d, y, hadd, hno, Or.inr hmenu⟩

/-- The concrete 7-state, 3-mode `replay.push` driver routed through `publish v` from `.none` with
`select` realizes `Serves` for `obligations B` over the fixed menus `menu v`. -/
theorem Background.serving (B : Background T) (trim : Anchored B)
    {v : Node (Plus T) → Letter.{u}} (hv : Signals (immediate B.grow.model) update5 v) :
    Serves B.grow.model (obligations B) (fixedMenus (menu v)) (publish v) replay.push .none select :=
  (B.three_modes trim hv).serves (B.implements trim hv).2 (fun _ _ h => Or.inl h)

/-- On an anchored background, the same live fixed-menu service `Serves` simultaneously witnesses a
full upstream `Redirection` (reversal, premature commitment, repair, and reopened executable
`job T`) and pins down downstream residual switching (`Switches`) over `publish out` to separating
`out (job T)` from the four receipt outputs together with `Receipt.Preserves L replace`.
This does not force `job T` to execute on every run or let downstream learn the rule from internal
messages: the outgoing readout `out` is accounted for separately, and handoff holds only when the
threshold conditions are met. -/
theorem Background.correct_and_release (B : Background T) (trim : Anchored B)
    {shelf : A → Node (Plus T) → Prop} {route : Node (Plus T) → Option M}
    {step : M → V → V} {init : V} {pick : V → A}
    (ok : Serves B.grow.model (obligations B) (fixedMenus shelf) route step init pick)
    {L : System U} (prod : Receipt.Productive L L.root) (replace : U → U → Prop)
    {W : Type u} (out : Node (Plus T) → W) :
    (∃ x y z i w j l, Redirection B.grow.model shelf route step init pick (.inr first)
      (.inr second) (.inr report) (.inr review) (fixup T) (job T) x y z i w j l) ∧
    (Switches B.grow.model (watched T) (fun _ => True) (pushAt route step)
      (fun d u => shelf (pick u) d) init (publish out) L replace
      (fun x => B.grow.model.seen x (job T)) ↔
      (out (job T) ≠ out (.inr first) ∧ out (job T) ≠ out (.inr second) ∧
        out (job T) ≠ out (.inr report) ∧ out (job T) ≠ out (.inr review)) ∧
      Receipt.Preserves L replace) :=
  ⟨Serves.redirects ok B.reserve B.grow.openPair B.before_repair,
    B.installed_iff trim (B.serves_meets ok) prod replace out⟩

end Intrinsic.Repair.Expansion
