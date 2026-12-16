import CofinalPolicy
import FinitePolicy

set_option autoImplicit false

/-!
# Finite-Answer Live Service Reduction

Reduces live reactive service `Serves` by an arbitrary (possibly infinite-state) controller over a
finite receipt alphabet `M` with a finite full output image (range of `pick` over all states `V`)
to a first-receipt policy `(learn, [])`, and hence to a finite-state controller. The key extension
`Serves.used_first` in `ReachableAnswers.lean` handles just outputs at actually reachable pairs.

These results are non-algorithmic existence equivalences:
- `Serves` allows non-unique gating/actions and does not presuppose a pre-installed finite
  controller;
- the reduction preserves `Serves` only, without claiming identical step-by-step choices, minimal
  memory state count, or a synthesis algorithm;
- `finite_menu_iff` and `finite_viable_iff` apply specifically to `fixedMenus menu` (where menu
  selection depends only on receipt memory, not the hidden state `S`).
-/

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M V : Type u} {D : System S} {H : Presentation D E} {B : Type}
  {K : Mandate S E} {supply : B → S → E → Prop} {menu : B → E → Prop}
  {route : E → Option M} {step : M → V → V} {init : V} {pick : V → B}

open Classical in
/-- Any live serving controller over a finite receipt alphabet `M` whose output image `pick` is
finite can be replaced by a first-receipt policy `f : List M → B` on `(learn, [])`. This is a
non-algorithmic existence result: gating is non-unique, no finite controller is assumed a priori,
and no state minimality or synthesis algorithm is claimed. -/
theorem Serves.finite_answers
    (ok : Serves H K supply route step init pick)
    (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun b => ∃ v, pick v = b)) :
    ∃ f : List M → B, Serves H K supply route learn [] f := by
  let B' := {b : B // ∃ v, pick v = b}
  let pick' : V → B' := fun v => ⟨pick v, v, rfl⟩
  have fin' : FinitePred (fun _ : B' => True) := by
    rcases fb with ⟨xs, hxs⟩
    refine ⟨xs.map (fun b => if h : ∃ v, pick v = b then (⟨b, h⟩ : B') else pick' init), ?_⟩
    rintro ⟨b, hb⟩ _
    exact List.mem_map.mpr ⟨b, hxs b hb, dif_pos hb⟩
  rcases finite_simulation step init pick' fm fin' with ⟨f, R, sim⟩
  have sim' : Simulates step init pick (Subtype.val ∘ f) R :=
    { start := sim.start
      agrees := fun ls v hrel => congrArg Subtype.val (sim.agrees ls v hrel)
      more := sim.more }
  exact ⟨Subtype.val ∘ f, sim'.transfer ok⟩

/-- Over a finite receipt alphabet `M`, finite-state live service is equivalent to live service by
some (possibly infinite-state) controller with finitely many outputs. This is a non-algorithmic
existence equivalence with non-unique gating and no claim of minimal state count or synthesis. -/
theorem finite_output_iff (fm : FinitePred (fun _ : M => True)) :
    FiniteService H K supply route ↔
    ∃ (V : Type u) (step : M → V → V) (init : V) (pick : V → B),
      FinitePred (fun b => ∃ v, pick v = b) ∧ Serves H K supply route step init pick := by
  constructor
  · rintro ⟨V, step, init, pick, hfinV, ok⟩
    rcases hfinV with ⟨vs, hvs⟩
    refine ⟨V, step, init, pick, ⟨vs.map pick, ?_⟩, ok⟩
    rintro _ ⟨v, rfl⟩
    exact List.mem_map.mpr ⟨v, hvs v trivial, rfl⟩
  · rintro ⟨_, _, _, _, fb, ok⟩
    exact (finite_alphabet_iff fm).mpr (ok.finite_answers fm fb)

/-- For fixed-menu service `fixedMenus menu` over a finite receipt alphabet `M` and finite menu
index type `B`, arbitrary-memory service `CanServe` is equivalent to finite-state service
`FiniteService`. Gating is non-unique, no finite controller is assumed upfront, and no minimal
state count or synthesis procedure is claimed. -/
theorem finite_menu_iff (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun _ : B => True)) :
    CanServe H K menu route ↔ FiniteService H K (fixedMenus menu) route := by
  constructor
  · rintro ⟨_, _, _, _, ok⟩
    rcases fb with ⟨bs, hbs⟩
    exact (finite_alphabet_iff fm).mpr
      (ok.finite_answers fm ⟨bs, fun b _ => hbs b trivial⟩)
  · rintro ⟨V, step, init, pick, _, ok⟩
    exact ⟨V, step, init, pick, ok⟩

/-- For fixed-menu service `fixedMenus menu` over finite `M` and `B`, arbitrary-memory service
`CanServe` is equivalent to the existence of a `ViableMenus` certificate directly on first-receipt
memory `(learn, [])`. This is a non-algorithmic existence criterion with non-unique gating and no
claim of state minimality or synthesis. -/
theorem finite_viable_iff (fm : FinitePred (fun _ : M => True)) (fb : FinitePred (fun _ : B => True)) :
    CanServe H K menu route ↔ ∃ Z lt, ViableMenus H K menu route learn [] Z lt :=
  ((finite_menu_iff (H := H) (K := K) (menu := menu) (route := route) fm fb).trans
    (finite_alphabet_iff (H := H) (K := K) (supply := fixedMenus menu) (route := route) fm)).trans
    (viable_menus_iff (H := H) (K := K) (menu := menu) (route := route)
      (step := @learn M) (init := []))

end Intrinsic.Repair.Receipt
