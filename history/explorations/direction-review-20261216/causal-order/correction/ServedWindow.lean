import ForcedMenus
import UnspentWindow
import ReopenAccess
import ThreeModes
import StorageBound

/-!
# ServedWindow: Structural Window and Cost Bounds from Live Service Alone

Removes `Joint`, hand-written gates, and pre-given controller assumptions: any live fixed-menu
service `Serves` for the `aftercare` mandate `dueFor H a b q s r k` under `Reserve`, `OpenPair`,
and `BeforeRepair` canonically induces a reactive gate (`requiredGate`), realizes a `FullWindow`
together with `Race` and an `r`-unspent witness at `w`, and forces structural lower bounds:
- `Serves.window`: extracts the canonically forced gate, exact `Executes` realization, pass-through
  of non-`{a, b, r}` events, `FullWindow`, `Race`, and `Unspent H (fun e => e = r) w`.
- `Serves.cost`: derives at least 3 pairwise distinct fixed menu indices in `B` (action menus, not
  physical actors) and at least 7 pairwise distinct internal state values in `V` under duplicate
  replay.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {a b q s r k : E}

/-- Post-hoc `aftercare` mandate for `{a, b}` against `disputed H q s` with single repair `r`
and external recovery criterion `access H k`. -/
abbrev dueFor (H : Presentation D E) (a b q s r k : E) :=
  aftercare H (EitherAct a b) (fun e => e = r)
    (wanted a b (disputed H q s)) (access H k)

/-- Any live fixed-menu service for `dueFor H a b q s r k` under `Reserve`, `OpenPair`, and
`BeforeRepair` realizes a `FullWindow`, `Race`, and `r`-unspent witness at `w` for the canonically
forced gate, without assuming `Joint`, a hand-written gate, or a pre-given controller. -/
theorem Serves.window
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (res : Reserve H a b q s r k) (o : OpenPair H a b q s)
    (before : BeforeRepair H a b q s r) :
    ∃ gate x y z j h i w v t,
      Executes H gate (fixedMenus menu) route step init pick ∧
      (∀ p d, ¬(EitherAct a b d ∨ d = r) → gate p d) ∧
      FullWindow H gate a b q s r x y z j h i w v t ∧ Race H gate a b s y z i w t ∧
      Unspent H (fun e => e = r) w := by
  have sole : ForcedService H (dueFor H a b q s r k) :=
    aftercare_forced (r := r) (good := wanted a b (disputed H q s)) (fixed := access H k)
      res.exclusive (fun _ _ _ => wanted_unique)
  rcases (serves_forced_iff sole).mp ok with ⟨hr, exec⟩
  let gate : S → E → Prop := requiredGate H (dueFor H a b q s r k)
  have free : ∀ p d, ¬(EitherAct a b d ∨ d = r) → gate p d := fun _ _ hd => Or.inl hd
  rcases hr.full_window free res.exclusive res.distinct o
      (fun e he => (res.outside e he).2.2) ((o.unspent_iff r).mpr before)
      res.readyR (fun _ _ h => res.requires h) with
    ⟨x, y, z, j, h, i, w, v, t, win, race, unspent⟩
  exact ⟨gate, x, y, z, j, h, i, w, v, t, exec, free, win, race, unspent⟩

/-- Structural cost lower bounds for any live fixed-menu service of `dueFor H a b q s r k`:
at least 3 pairwise distinct fixed action menus in `B` (not physical actors) and at least 7
pairwise distinct internal state values in `V`. -/
theorem Serves.cost
    (ok : Serves H (dueFor H a b q s r k) (fixedMenus menu) route step init pick)
    (res : Reserve H a b q s r k) (o : OpenPair H a b q s)
    (before : BeforeRepair H a b q s r) :
    (∃ f g h : B, f ≠ g ∧ f ≠ h ∧ g ≠ h) ∧ (∃ vs : List V, vs.length = 7 ∧ vs.Nodup) := by
  rcases ok.window res o before with ⟨gate, _, _, _, _, _, _, _, _, _, hexec, _, win, _, _⟩
  rcases executes_iff.mp hexec with ⟨fits, _, ho, hr, hmatches⟩
  let ctl : Reader H gate (fun _ => True) (pushAt route step) (fun d v => menu (pick v) d) fits :=
    { start := ho.start
      next := ho.next
      answers := fun x v hv d _ av => (hmatches x v hv d av).symm }
  rcases win.storage ctl True.intro True.intro with ⟨X, _, _, h7⟩
  let push := pushAt route step
  exact ⟨win.three_menus hexec,
    ⟨[X, push q X, push s (push q X), push a X, push b (push q X), push q (push a X),
      push s (push b (push q X))],
     rfl, h7 (fun x v hv d _ hs => hr x v hv d hs)⟩⟩

end Intrinsic.Repair.Receipt
