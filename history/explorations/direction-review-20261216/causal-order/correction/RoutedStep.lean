import ReceiptResponse

/-!
# RoutedStep: General Bridge for Routed Fixed-Menu Steps under Arbitrary Replay

Relates per-cut permission/denial (`Permitted`, `Denied`) and actual routed steps (`Passes`) to
joint `driven` reachability (`Running`) under fixed menus without assuming replay-freeness:
- `Passes.next` advances any reachable memory at `x` to `y` via `pushAt route step d v`.
- `Passes.after` preserves reachability at `y` across any subsequent finite replay burst.
- `Executes.permitted`, `Executes.denied`, and `Executes.passes` lift exact gate execution to
  every reachable memory at `x`.
- `Passes.opens` requires an actual witness `hx : Running ... x v` (since `Permitted` and `Denied`
  quantify over reachable memories without asserting reachability) and shows that if a passed step
  `q` from `x` to `y` flips an available choice `d` from `Denied` at `x` to `Permitted` at `y`,
  then `q` carries a `Novel` receipt relative to `x` and no reachable memory at `x` and `y` can
  select the same menu.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {menu : B → E → Prop} {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}
  {x y z : S} {v w : V} {q d : E} {gate : S → E → Prop}

/-- Reachability of `(x, v)` under fixed-menu `driven` execution with arbitrary replay. -/
abbrev Running (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (x : S) (v : V) : Prop :=
  AtCut H (fixedMenus menu) route step init pick x v

/-- Event `d` is physically available at `x` and permitted by every memory reachable at `x`. -/
def Permitted (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (x : S) (d : E) : Prop :=
  Available H d x ∧ ∀ v, Running H menu route step init pick x v → menu (pick v) d

/-- Event `d` is physically available at `x` and denied by every memory reachable at `x`. -/
def Denied (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (x : S) (d : E) : Prop :=
  Available H d x ∧ ∀ v, Running H menu route step init pick x v → ¬menu (pick v) d

/-- Event `d` advances `x` to `y` and is permitted at every memory reachable at `x`. -/
def Passes (H : Presentation D E) (menu : B → E → Prop) (route : E → Option M)
    (step : M → V → V) (init : V) (pick : V → B) (x : S) (d : E) (y : S) : Prop :=
  AddsOne H d x y ∧ Permitted H menu route step init pick x d

/-- Taking a passing step `d` from a reachable `(x, v)` reaches `(y, pushAt route step d v)`. -/
theorem Passes.next (ok : Passes H menu route step init pick x d y)
    (hx : Running H menu route step init pick x v) :
    Running H menu route step init pick y (pushAt route step d v) :=
  Reach.tail hx (Or.inl ⟨d, ok.1, ok.2.2 v hx, rfl⟩)

/-- Any finite replay burst after a passing step `d` stays reachable at `y`. -/
theorem Passes.after (ok : Passes H menu route step init pick x d y)
    (hx : Running H menu route step init pick x v)
    (b : Burst H route step y (pushAt route step d v) w) :
    Running H menu route step init pick y w :=
  b.reach (ok.next hx)

/-- Under exact gate execution, an available gated-on event is `Permitted`. -/
theorem Executes.permitted (ok : Executes H gate (fixedMenus menu) route step init pick)
    (av : Available H d x) (h : gate x d) : Permitted H menu route step init pick x d :=
  ⟨av, fun v hv => (ok (x, v) hv d av).mpr h⟩

/-- Under exact gate execution, an available gated-off event is `Denied`. -/
theorem Executes.denied (ok : Executes H gate (fixedMenus menu) route step init pick)
    (av : Available H d x) (h : ¬gate x d) : Denied H menu route step init pick x d :=
  ⟨av, fun v hv hm => h ((ok (x, v) hv d av).mp hm)⟩

/-- Under exact gate execution, a gated-on causal step `Passes`. -/
theorem Executes.passes (ok : Executes H gate (fixedMenus menu) route step init pick)
    (a : AddsOne H d x y) (h : gate x d) : Passes H menu route step init pick x d y :=
  ⟨a, ok.permitted ⟨y, a⟩ h⟩

/-- From an actually reached `(x, v)`, if a passing step `q` flips `d` from `Denied` at `x` to
`Permitted` at `y`, then `q` emits a `Novel` receipt relative to `x`, and the menus chosen at
reachable memories of `x` and `y` are disjoint. -/
theorem Passes.opens (p : Passes H menu route step init pick x q y)
    (hx : Running H menu route step init pick x v)
    (closed : Denied H menu route step init pick x d)
    (opened : Permitted H menu route step init pick y d) :
    Novel H route x q ∧
    ∀ v₁ v₂, Running H menu route step init pick x v₁ → Running H menu route step init pick y v₂ → pick v₁ ≠ pick v₂ := by
  have hnov : Novel H route x q := by
    apply Classical.byContradiction
    intro hnn
    have hxv' : Running H menu route step init pick x (pushAt route step q v) :=
      (known_of_not_novel hnn).push hx
    exact closed.2 (pushAt route step q v) hxv' (opened.2 (pushAt route step q v) (p.next hx))
  have hdiff : ∀ v₁ v₂, Running H menu route step init pick x v₁ →
      Running H menu route step init pick y v₂ → pick v₁ ≠ pick v₂ := by
    intro v₁ v₂ hv₁ hv₂ heq
    apply closed.2 v₁ hv₁
    rw [heq]
    exact opened.2 v₂ hv₂
  exact ⟨hnov, hdiff⟩

end Intrinsic.Repair.Receipt
