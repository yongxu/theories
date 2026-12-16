import PadReceipts
import OfferedProfiles
import LiveSources

/-!
# ChoiceByReceipts: Routed Live Selection via Counted and First-Receipt Fibers

- `CanSelect` asks for a repeat-tolerant routed live executor selecting among an arbitrary source
  family `B`, without assuming a finite graph or claiming computability.
- `can_select_iff` characterizes `CanSelect` exactly by uniform matching on every counted-receipt
  fiber `(ls, n)`.
- `Executes.uniform` upgrades any executor whose used sources form a `FinitePred` to a uniform
  source on every first-receipt fiber `Firsts H goal route · ls`.
- `finite_select_iff` specializes `can_select_iff` to a finite source family `B`, eliminating the
  count bound `n`.
-/

set_option autoImplicit false

namespace Intrinsic.Repair.Receipt

open Intrinsic.System

universe u

variable {S E M : Type u} {D : System S} {B : Type}

/-- Existence of a repeat-tolerant routed live executor selecting among the given source family
`supply : B → S → E → Prop` to realize `goal` on all physically available events. Existence only;
no finite-graph assumption or computability claim is made. -/
def CanSelect (H : Presentation D E) (goal : S → E → Prop) (supply : B → S → E → Prop)
    (route : E → Option M) : Prop :=
  ∃ (V : Type u) (step : M → V → V) (init : V) (choose : V → B),
    Executes H goal supply route step init choose

/-- Any repeat-tolerant routed live executor selects a single used source that matches `goal` at
every state in the counted-receipt fiber `(ls, n)`. -/
theorem Executes.bounded {V : Type u} {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M} {step : M → V → V}
    {init : V} {choose : V → B}
    (ok : Executes H goal supply route step init choose) (ls : List M) (n : Nat) :
    ∃ b, (∃ v, choose v = b) ∧
      ∀ x, Counted H goal route x ls n → Matches H goal supply x b := by
  rcases executes_iff.mp ok with ⟨fits, h0, ho, hrep, hmatch⟩
  refine ⟨choose (pad step init n ls), ⟨pad step init n ls, rfl⟩, ?_⟩
  intro x hx
  exact hmatch x (pad step init n ls) (hx.pad_fits ho hrep h0)

/-- Exact criterion for routed live selection over an arbitrary source family `B`: an executor
exists iff every counted-receipt fiber `(ls, n)` admits a common matching source. Existence only;
no finite-graph assumption or computability claim is made. -/
theorem can_select_iff {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M} :
    CanSelect H goal supply route ↔
      ∀ (ls : List M) (n : Nat),
        ∃ b, ∀ x, Counted H goal route x ls n → Matches H goal supply x b := by
  constructor
  · rintro ⟨V, step, init, choose, ok⟩ ls n
    rcases ok.bounded ls n with ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  · intro h
    rcases measuring H goal route with ⟨ho, hrep⟩
    let choose : List M × Nat → B := fun p => Classical.choose (h p.1 p.2)
    refine ⟨List M × Nat, record, ([], 0), choose, ?_⟩
    refine executes_iff.mpr ⟨measured H goal route, Counted.start, ho, hrep, ?_⟩
    intro x p hxp
    exact Classical.choose_spec (h p.1 p.2) x hxp

/-- If a repeat-tolerant routed live executor only uses finitely many sources, then every
first-receipt fiber `Firsts H goal route · ls` is already served uniformly by a single used source,
without any finite-graph assumption. -/
theorem Executes.uniform {V : Type u} {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M} {step : M → V → V}
    {init : V} {choose : V → B}
    (ok : Executes H goal supply route step init choose)
    (fin : FinitePred (fun b => ∃ v, choose v = b)) (ls : List M) :
    ∃ b, (∃ v, choose v = b) ∧
      ∀ x, Firsts H goal route x ls → Matches H goal supply x b := by
  apply Classical.byContradiction
  intro hno
  let Q : B → Nat → Prop := fun b n =>
    ∃ x, Counted H goal route x ls n ∧ ¬Matches H goal supply x b
  have hgrow : ∀ b i j, i ≤ j → Q b i → Q b j := by
    rintro b i j hij ⟨x, hx, hnm⟩
    exact ⟨x, hx.mono hij, hnm⟩
  have heach : ∀ b, (∃ v, choose v = b) → ∃ n, Q b n := by
    intro b hused
    apply Classical.byContradiction
    intro hnone
    apply hno
    refine ⟨b, hused, ?_⟩
    intro x hxls
    apply Classical.byContradiction
    intro hnm
    rcases hxls.counted with ⟨n, hxn⟩
    exact hnone ⟨n, x, hxn, hnm⟩
  rcases Intrinsic.Repair.bounded_witness fin Q hgrow heach with ⟨n, hn⟩
  rcases ok.bounded ls n with ⟨b, hused, hb⟩
  rcases hn b hused with ⟨x, hxn, hnm⟩
  exact hnm (hb x hxn)

/-- When the source family `B` is finite, routed live selectability holds iff every first-receipt
fiber `Firsts H goal route · ls` admits a uniform matching source. No finite-graph assumption or
computability claim is made. -/
theorem finite_select_iff {H : Presentation D E} {goal : S → E → Prop}
    {supply : B → S → E → Prop} {route : E → Option M}
    (fin : FinitePred (fun _ : B => True)) :
    CanSelect H goal supply route ↔
      ∀ ls, ∃ b, ∀ x, Firsts H goal route x ls → Matches H goal supply x b := by
  constructor
  · rintro ⟨V, step, init, choose, ok⟩ ls
    have hfin : FinitePred (fun b => ∃ v, choose v = b) := by
      rcases fin with ⟨xs, hxs⟩
      exact ⟨xs, fun b _ => hxs b trivial⟩
    rcases ok.uniform hfin ls with ⟨b, _, hb⟩
    exact ⟨b, hb⟩
  · intro h
    refine can_select_iff.mpr ?_
    intro ls _
    rcases h ls with ⟨b, hb⟩
    exact ⟨b, fun x hx => hb x hx.forget⟩

end Intrinsic.Repair.Receipt
